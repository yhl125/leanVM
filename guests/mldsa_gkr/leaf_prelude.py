def inner_decode_query_windows(squeezed_word, queries, tabs, depth: Const, cap_depth: Const):
    per_word = FIELD_BITS // depth
    path = depth - cap_depth
    n_win = path // QW + 1
    wins = StackBuf(mldsa_QUERY_WINDOWS_CAP)
    wins_ptr = addr(wins)
    reconstructed = 0
    for j in unroll(0, per_word):
        base = j * depth
        at0 = j * n_win
        cut = 64 - base % 64
        p_lo = 0
        p_hi = 0
        for i in unroll(0, n_win):
            if const(i + 1 == n_win):
                off = path
                width = cap_depth
            else:
                off = QW * i
                width = QW
            if const((off + width) // (cut + 1) == 0):
                p_lo += query_window(squeezed_word, wins, tabs, at0 + i, base + off, width) * COORD_BASIS[off]
            elif const(off // cut == 0):
                parts = StackBuf(4)
                query_window_split(squeezed_word, wins, tabs, parts, at0 + i, base + off, width, cut - off)
                p_lo += parts[0] * COORD_BASIS[off]
                p_hi += parts[1]
            else:
                p_hi += query_window(squeezed_word, wins, tabs, at0 + i, base + off, width) * COORD_BASIS[off - cut]
        if const(cut // depth == 0):
            queries[GEN ** j] = p_lo + COORD_BASIS[cut] * p_hi
            reconstructed += COORD_BASIS[base] * p_lo + COORD_BASIS[base + cut] * p_hi
        else:
            queries[GEN ** j] = p_lo
            reconstructed += COORD_BASIS[base] * p_lo
        queries[GEN ** (mldsa_Q_WINS + j)] = wins_ptr * GEN ** at0
    rest = StackBuf(4)
    for i in unroll(0, (FIELD_BITS - per_word * depth + 6) // 7):
        start = per_word * depth + 7 * i
        if const((start + 7) // (FIELD_BITS + 1) == 0):
            width = 7
        else:
            width = FIELD_BITS - start
        reconstructed += query_window(squeezed_word, rest, tabs, i, start, width) * COORD_BASIS[start]
    assert reconstructed == squeezed_word
    return

def inner_fold_final_msg(msg, point, log_len: Const):
    weights = StackBuf(2 * mldsa_YR_LOG_CAP)
    for j in unroll(0, log_len):
        weights[2 * j] = 1 + point[GEN ** j]
        weights[2 * j + 1] = point[GEN ** j]
    l0 = StackBuf(2 ** mldsa_YR_LOG_CAP)
    for t in unroll(0, 2 ** log_len // 2):
        l0[t] = weights[0] * msg[GEN ** (2 * t)] + weights[1] * msg[GEN ** (2 * t + 1)]
    cursor = l0
    n = 2 ** log_len // 2
    for j in unroll(1, log_len):
        nxt = StackBuf(2 ** mldsa_YR_LOG_CAP)
        for t in unroll(0, n // 2):
            nxt[t] = weights[2 * j] * cursor[2 * t] + weights[2 * j + 1] * cursor[2 * t + 1]
        cursor = nxt
        n = n // 2
    return cursor[0]

@inline
def inner_walk_run(path_depth: Const):
    if const(path_depth == QW):
        walk = StackBuf(4 * QW + 5)
    elif const(path_depth == 2 * QW):
        walk = StackBuf(8 * QW + 6)
    elif const(path_depth == 3 * QW):
        walk = StackBuf(12 * QW + 7)
    elif const(path_depth == 4 * QW):
        walk = StackBuf(16 * QW + 8)
    else:
        walk = StackBuf(20 * QW + 9)
    return walk

@inline
def inner_walk_path(walk, run, wins, fold, prev, tie, tabs, cap, flags, path_depth: Const):
    win = 4 * path_depth + 2
    for i in unroll(0, path_depth // QW + 1):
        walk[win + i] = wins[GEN ** i]
    walk[win + path_depth // QW + 1] = fold
    for lvl in unroll(0, path_depth):
        hint_witness(walk[4 * lvl + 2:4 * lvl + 4], "inner_merkle_children")
    if const(path_depth == QW):
        assert log(tie) < 9
        for once in unroll(0, 1):
            top = match(log(walk[win]), range(0, 64), lambda k: walk_window(walk, 0, k))
            tied = match(log(tie), range(0, 9), lambda c: walk_link(walk, run, prev, tabs, cap, flags, path_depth, c))
    elif const(path_depth == 2 * QW):
        assert log(tie) < 15
        for once in unroll(0, 1):
            top = match(log(walk[win]), range(0, 64), lambda k: walk_window(walk, 0, k))
            top = match(log(walk[win + 1]), range(0, 64), lambda k: walk_window(walk, 1, k))
            tied = match(log(tie), range(0, 15), lambda c: walk_link(walk, run, prev, tabs, cap, flags, path_depth, c))
    elif const(path_depth == 3 * QW):
        assert log(tie) < 21
        for once in unroll(0, 1):
            top = match(log(walk[win]), range(0, 64), lambda k: walk_window(walk, 0, k))
            top = match(log(walk[win + 1]), range(0, 64), lambda k: walk_window(walk, 1, k))
            top = match(log(walk[win + 2]), range(0, 64), lambda k: walk_window(walk, 2, k))
            tied = match(log(tie), range(0, 21), lambda c: walk_link(walk, run, prev, tabs, cap, flags, path_depth, c))
    elif const(path_depth == 4 * QW):
        assert log(tie) < 27
        for once in unroll(0, 1):
            top = match(log(walk[win]), range(0, 64), lambda k: walk_window(walk, 0, k))
            top = match(log(walk[win + 1]), range(0, 64), lambda k: walk_window(walk, 1, k))
            top = match(log(walk[win + 2]), range(0, 64), lambda k: walk_window(walk, 2, k))
            top = match(log(walk[win + 3]), range(0, 64), lambda k: walk_window(walk, 3, k))
            tied = match(log(tie), range(0, 27), lambda c: walk_link(walk, run, prev, tabs, cap, flags, path_depth, c))
    else:
        assert log(tie) < 33
        for once in unroll(0, 1):
            top = match(log(walk[win]), range(0, 64), lambda k: walk_window(walk, 0, k))
            top = match(log(walk[win + 1]), range(0, 64), lambda k: walk_window(walk, 1, k))
            top = match(log(walk[win + 2]), range(0, 64), lambda k: walk_window(walk, 2, k))
            top = match(log(walk[win + 3]), range(0, 64), lambda k: walk_window(walk, 3, k))
            top = match(log(walk[win + 4]), range(0, 64), lambda k: walk_window(walk, 4, k))
            tied = match(log(tie), range(0, 33), lambda c: walk_link(walk, run, prev, tabs, cap, flags, path_depth, c))
    return

@inline
def inner_level0_leaf(row, digest, interleave: Const, z: Const):
    hint_witness(row[z:interleave], "inner_merkle_leaf_rows")
    packed = StackBuf(LANES_0 // 2)
    for jb in unroll(0, interleave // 2):
        if const((2 * jb + 2) // (z + 1) == 0):  # both words below z: zero
            packed[jb] = 0
        elif const((2 * jb + 1) // (z + 1) == 0):  # the first below z
            assert_in_k(row[2 * jb + 1], row[2 * jb + 1])
            packed[jb] = Y_TOWER * row[2 * jb + 1]
        else:
            packed[jb] = pack64x2(row[2 * jb], row[2 * jb + 1])
    keccak_cells(packed[0:interleave // 2], digest)
    return

def inner_level0_row(eqw, query, folds: Const, z: Const):
    interleave = const(2 ** folds)
    row = StackBuf(LANES_0)
    digest = StackBuf(2)
    inner_level0_leaf(row, digest, interleave, z)
    query[GEN ** mldsa_Q_FOLD] = level0_fold(row, eqw, interleave, z)
    return digest[0], digest[1]

def inner_level0_rows(eqw, query0, query1, folds: Const, z: Const):
    interleave = const(2 ** folds)
    row0 = StackBuf(LANES_0)
    row1 = StackBuf(LANES_0)
    digest0 = StackBuf(2)
    digest1 = StackBuf(2)
    inner_level0_leaf(row0, digest0, interleave, z)
    inner_level0_leaf(row1, digest1, interleave, z)
    query0[GEN ** mldsa_Q_FOLD] = level0_fold(row0, eqw, interleave, z)
    query1[GEN ** mldsa_Q_FOLD] = level0_fold(row1, eqw, interleave, z)
    return digest0[0], digest0[1], digest1[0], digest1[1]

@inline
def inner_open_query(queries, n_last, mark):
    slot = StackBuf(2)
    hint_witness(slot, "inner_merkle_slots")
    assert log(slot[0]) < log(n_last * GEN)
    query = queries * slot[0]
    query[GEN ** mldsa_Q_MARK] = mark
    return query, slot[1]

@inline
def inner_opening_query(cap, flags, eqw, queries, link, mark, tabs, n_last, zeros, base: Const, folds: Const, leaf_cells: Const, path_depth: Const):
    query, tie = inner_open_query(queries, n_last, mark)
    walk = inner_walk_run(path_depth)
    if const(base == 1):
        walk[0], walk[1] = match(log(zeros), range(0, ZERO_LANES_CAP), lambda z: inner_level0_row(eqw, query, folds, z))
    else:
        interleave = const(2 ** folds)
        cells = StackBuf(3 * mldsa_LIG_ROW_CAP // 2)
        hint_witness(cells[0:leaf_cells], "inner_merkle_leaf_rows")
        keccak_cells(cells[0:leaf_cells], walk[0:2])
        row = StackBuf(mldsa_LIG_ROW_CAP)
        for p in unroll(0, interleave // 2):
            lo, hi = split_limbs(cells[3 * p + 1])
            row[2 * p] = cells[3 * p] + Y_SQ * lo
            row[2 * p + 1] = hi + Y_TOWER * cells[3 * p + 2]
        acc = StackBuf(mldsa_LIG_ROW_CAP)
        acc[0] = eqw[GEN ** 0] * row[0]
        for l in unroll(1, interleave):
            acc[l] = acc[l - 1] + eqw[GEN ** l] * row[l]
        query[GEN ** mldsa_Q_FOLD] = acc[interleave - 1]
    run = addr(walk)
    link[GEN ** 1] = run
    inner_walk_path(walk, run, query[GEN ** mldsa_Q_WINS], query[GEN ** mldsa_Q_FOLD], link[GEN ** 0], tie, tabs, cap, flags, path_depth)
    return

def inner_opening_first(cap, flags, eqw, queries, links, tabs, n_last, zeros, folds: Const, leaf_cells: Const, path_depth: Const):
    inner_opening_query(cap, flags, eqw, queries, links, 0, tabs, n_last, zeros, 1, folds, leaf_cells, path_depth)
    return

def inner_opening_queries(cap, flags, eqw, queries, tabs, n_iters_g, odd_g, n_last, zeros, base: Const, folds: Const, leaf_cells: Const, path_depth: Const):
    if const(base == 1):
        links = HeapBuf(n_iters_g * n_iters_g * GEN * GEN)
        links[GEN ** 0] = 0
        if odd_g != 1:
            assert odd_g == GEN
            inner_opening_first(cap, flags, eqw, queries, links, tabs, n_last, zeros, folds, leaf_cells, path_depth)
        loop_links = links * odd_g
    else:
        links = HeapBuf(n_iters_g * GEN * GEN)
        links[GEN ** 0] = 0
        loop_links = links
    for xi in mul_range(1, n_iters_g):
        if const(base == 1):
            link = loop_links * xi * xi
            mark = xi * xi
            query_a, tie_a = inner_open_query(queries, n_last, mark)
            query_b, tie_b = inner_open_query(queries, n_last, mark * GEN)
            walk_a = inner_walk_run(path_depth)
            walk_b = inner_walk_run(path_depth)
            walk_a[0], walk_a[1], walk_b[0], walk_b[1] = match(log(zeros), range(0, ZERO_LANES_CAP), lambda z: inner_level0_rows(eqw, query_a, query_b, folds, z))
            run_a = addr(walk_a)
            link[GEN ** 1] = run_a
            inner_walk_path(walk_a, run_a, query_a[GEN ** mldsa_Q_WINS], query_a[GEN ** mldsa_Q_FOLD], link[GEN ** 0], tie_a, tabs, cap, flags, path_depth)
            run_b = addr(walk_b)
            link[GEN ** 2] = run_b
            inner_walk_path(walk_b, run_b, query_b[GEN ** mldsa_Q_WINS], query_b[GEN ** mldsa_Q_FOLD], run_a, tie_b, tabs, cap, flags, path_depth)
        else:
            link = loop_links * xi
            inner_opening_query(cap, flags, eqw, queries, link, xi, tabs, n_last, 0, base, folds, leaf_cells, path_depth)
    return

def inner_final_folds(queries, hs, n_g, mu: Const):
    for xq in mul_range(1, n_g):
        query = queries * xq
        ws = StackBuf(mldsa_YR_LOG_CAP)
        ws[0] = query[GEN ** 0]
        for i in unroll(1, mu):
            ws[i] = ws[i - 1] * (ws[i - 1] + mldsa_VANISH_BY_COLS[mu * (mu + 1) // 2 + i - 1])
        assert query[GEN ** mldsa_Q_FOLD] == novel_eval(hs, ws, const(2 ** mu), mu)
    return

@inline
def inner_residual_query(basis_chain, row_d, n_cols: Const):
    prefix_eq = row_d[GEN ** 0] + basis_chain
    for t in unroll(1, n_cols):
        basis_chain *= basis_chain + mldsa_VANISH_BY_COLS[n_cols * (n_cols + 1) // 2 + t - 1]
        prefix_eq *= row_d[GEN ** t] + basis_chain
    return prefix_eq

def inner_level_residual(queries, row_d, lam_inv, batches_g, rest_g, n_cols: Const):
    chain = HeapBuf((batches_g * rest_g * GEN) ** 2)
    chain[GEN ** 0] = 0
    chain[GEN ** 1] = 0
    for xr in mul_range(1, batches_g):
        batch = queries * xr ** RES_BATCH
        rec = chain * xr * xr
        h = rec[GEN ** 0]
        h_fold = rec[GEN ** 1]
        for k in unroll(0, RES_BATCH):
            h = (h + inner_residual_query(batch[GEN ** k], row_d, n_cols)) * lam_inv
            h_fold = (h_fold + batch[GEN ** (mldsa_Q_FOLD + k)]) * lam_inv
        rec[GEN ** 2] = h
        rec[GEN ** 3] = h_fold
    rest = chain * batches_g ** 2
    tail = queries * batches_g ** RES_BATCH
    for xq in mul_range(1, rest_g):
        rq = rest * xq * xq
        query = tail * xq
        rq[GEN ** 2] = (rq[GEN ** 0] + inner_residual_query(query[GEN ** 0], row_d, n_cols)) * lam_inv
        rq[GEN ** 3] = (rq[GEN ** 1] + query[GEN ** mldsa_Q_FOLD]) * lam_inv
    end = rest * rest_g ** 2
    return end[GEN ** 0], end[GEN ** 1]

def inner_residual_query_slow(x, fold_cs, tail_cs, prefix_len: Const, yr_log: Const, vanish: Const):
    chain = x
    prod = 1
    for t in unroll(0, prefix_len):
        c = fold_cs[GEN ** t]
        prod *= 1 + c + c * mldsa_VANISH_INVS_BY_COLS[vanish + t] * chain
        chain *= chain + mldsa_VANISH_BY_COLS[vanish + t]
    for j in unroll(0, yr_log):
        c = tail_cs[GEN ** j]
        prod *= 1 + c + c * mldsa_VANISH_INVS_BY_COLS[vanish + prefix_len + j] * chain
        chain *= chain + mldsa_VANISH_BY_COLS[vanish + prefix_len + j]
    return prod

def inner_level_residual_slow(queries, fold_cs, tail_cs, lam, zero, batches_g, rest_g, prefix_len: Const, yr_log: Const, vanish: Const):
    out = StackBuf(1)
    if zero == 0:
        out[0] = zero
    else:
        out[0] = inner_level_residual_sum(queries, fold_cs, tail_cs, lam, batches_g, rest_g, prefix_len, yr_log, vanish)
    return out[0]

def inner_level_residual_sum(queries, fold_cs, tail_cs, lam, batches_g, rest_g, prefix_len: Const, yr_log: Const, vanish: Const):
    st = HeapBuf((batches_g * rest_g * GEN) ** 2)
    st[GEN ** 0] = 0
    st[GEN ** 1] = lam * lam
    for xr in mul_range(1, batches_g):
        batch = queries * xr ** RES_BATCH
        rec = st * xr * xr
        acc = rec[GEN ** 0]
        pw = rec[GEN ** 1]
        for k in unroll(0, RES_BATCH):
            acc = acc + pw * inner_residual_query_slow(batch[GEN ** k], fold_cs, tail_cs, prefix_len, yr_log, vanish)
            pw = pw * lam
        rec[GEN ** 2] = acc
        rec[GEN ** 3] = pw
    rest = st * batches_g ** 2
    tail = queries * batches_g ** RES_BATCH
    for xq in mul_range(1, rest_g):
        rq = rest * xq * xq
        w = inner_residual_query_slow(tail[xq], fold_cs, tail_cs, prefix_len, yr_log, vanish)
        rq[GEN ** 2] = rq[GEN ** 0] + rq[GEN ** 1] * w
        rq[GEN ** 3] = rq[GEN ** 1] * lam
    end = rest * rest_g ** 2
    return end[GEN ** 0]

def inner_level_positions(word0, fs0, queries, tabs, squeezes_g, depth: Const, cap_depth: Const):
    sqz = HeapBuf(squeezes_g * GEN)
    sqz[GEN] = fs0
    inner_decode_query_windows(word0, queries, tabs, depth, cap_depth)
    for xs in mul_range(GEN, squeezes_g):
        row = sqz * xs
        row_cap = row[GEN ** 0]
        no_rate = StackBuf(8)
        row_sp, packed_word = squeeze(row_cap, no_rate, 0)
        fs_store(row * GEN, 0, 1, row_sp)
        query_ptr = xs ** (FIELD_BITS // depth)
        inner_decode_query_windows(packed_word, queries * query_ptr, tabs, depth, cap_depth)
    last = sqz * squeezes_g
    return last[GEN ** 0]

def inner_level_queries(lam, alphas, hs, queries, zeros, tabs, n_queries: Const, base: Const, folds: Const, leaf_cells: Const, depth: Const, cap_depth: Const, mu: Const, final: Const):
    eqs = HeapBuf(GEN ** (2 ** (folds + 1) - 2))
    eqtree(alphas, eqs, folds)
    eqw = eqs * GEN ** (2 ** folds - 2)
    cap = HeapBuf(GEN ** (4 * 2 ** cap_depth))
    hint_witness(cap[0:4 * 2 ** cap_depth], "inner_merkle_caps")
    flags = HeapBuf(GEN ** (2 ** (cap_depth + 1)))
    hint_witness(flags[0:2 ** (cap_depth + 1)], "inner_merkle_cap_active")
    root_0, root_1 = verify_merkle_cap(cap, flags, cap_depth)
    if const(base == 1):
        n_iters_g = GEN ** (n_queries // 2)
        odd_g = GEN ** (n_queries % 2)
    else:
        n_iters_g = GEN ** n_queries
        odd_g = 1
    inner_opening_queries(cap * GEN ** (2 ** (cap_depth + 1)), flags * GEN ** (2 ** cap_depth), eqw, queries, tabs, n_iters_g, odd_g, GEN ** (n_queries - 1), zeros, base, folds, leaf_cells, depth - cap_depth)
    if const(final == 1):
        inner_final_folds(queries, hs, GEN ** n_queries, mu)
    return root_0, root_1, lam ** n_queries

@inline
def inner_level_rate(ml: Const, r: Const):
    q = mldsa_LIG_QUERIES[ml + r * mldsa_LIG_RATE_STRIDE]
    return GEN ** mldsa_LIG_POS_OFF[ml + r * mldsa_LIG_RATE_STRIDE], GEN ** mldsa_LIG_SQUEEZES[ml + r * mldsa_LIG_RATE_STRIDE], GEN ** (q // RES_BATCH), GEN ** (q % RES_BATCH)

@inline
def inner_positions_total(m_idx: Const, r: Const):
    return GEN ** mldsa_LIG_POS_TOTAL[m_idx + r * mldsa_LIG_N_LOG_SIZES]

def mldsa_open_stacked(m_idx: Const, fs0, target, commit_root_0, commit_root_1, cursor, tabs):
    n_levels = mldsa_LIG_N_LEVELS[m_idx]
    last = mldsa_LIG_YR_LEVEL[m_idx]  # the final level, n_levels - 1
    lane_folds = mldsa_LIG_FOLDS[m_idx * mldsa_LIG_MAX_LEVELS]
    zeros = GEN ** 21
    rate_sel = 1
    yr_log = mldsa_LIG_YR_LOG_LEN[m_idx]
    yr_len = mldsa_LIG_YR_LEN[m_idx]
    n_folds = mldsa_LIG_TOTAL_FOLDS[m_idx]

    final_msg = HeapBuf(GEN ** yr_len)
    level_roots = HeapBuf(GEN ** (2 * n_levels))
    level_roots[GEN ** 0] = commit_root_0
    level_roots[GEN ** 1] = commit_root_1
    fold_challenges = HeapBuf(GEN ** n_folds)
    level_scales = HeapBuf(GEN ** n_levels)
    level_lam_invs = HeapBuf(GEN ** n_levels)
    out_of_domain_z = HeapBuf(GEN ** (n_levels * mldsa_LIG_LOG_MSG_COLS_CAP))
    out_of_domain_scalars = HeapBuf(GEN ** n_levels)
    pos_totals = HeapBuf(mldsa_LIG_N_RATES)
    for r in unroll(0, mldsa_LIG_N_RATES):
        pos_totals[GEN ** r] = inner_positions_total(m_idx, r)
    pos_total = pos_totals[rate_sel]
    queries = HeapBuf(pos_total * GEN ** mldsa_Q_FOLD)

    claim = target
    rates = StackBuf(4 * mldsa_LIG_MAX_LEVELS)  # each level's `inner_level_rate`
    for lvl in unroll(0, n_levels):
        ml = m_idx * mldsa_LIG_MAX_LEVELS + lvl
        folds = mldsa_LIG_FOLDS[ml]
        mu = mldsa_LIG_LOG_MSG_COLS[ml]
        folds_off = mldsa_LIG_FOLDS_OFF[ml]
        vanish = mu * (mu + 1) // 2
        rates[4 * lvl], rates[4 * lvl + 1], rates[4 * lvl + 2], rates[4 * lvl + 3] = match(log(rate_sel), range(0, mldsa_LIG_N_RATES), lambda r: inner_level_rate(ml, r))
        squeezes_g = rates[4 * lvl + 1]
        lvl_queries = queries * rates[4 * lvl]
        for j in unroll(0, folds):
            fs0, cursor, claim, alpha = plain_round(fs0, cursor, claim)
            fold_challenges[GEN ** (folds_off + j)] = alpha

        if const(lvl == last):
            word0, pow0, fs0, cursor = opening_message(fs0, cursor, final_msg, yr_len, 1)
        else:
            rate = StackBuf(8)
            root_a, cursor = fs_next_cell(rate, 0, cursor)
            root_b, cursor = fs_next_cell(rate, 1, cursor)
            level_roots[GEN ** (2 * lvl + 2)] = root_a
            level_roots[GEN ** (2 * lvl + 3)] = root_b
            sp, z_first = squeeze(fs0, rate, 2)
            out_of_domain_row = out_of_domain_z * GEN ** ((lvl + 1) * mldsa_LIG_LOG_MSG_COLS_CAP)
            sp = squeeze_point_from(fs_ptr(sp), z_first, out_of_domain_row, mu)
            rate = StackBuf(8)
            out_of_domain_y, cursor = fs_next(rate, 0, cursor)
            sp = fs_absorb_nonce(sp, rate, 1, cursor[GEN ** 0])
            cursor = cursor * GEN
            word0, pow0 = challenge_lanes(sp)
            fs0 = fs_ptr(sp)
        grind_check(pow0, tabs, mldsa_QUERY_GRIND_BITS)
        fs0 = match(log(rate_sel), range(0, mldsa_LIG_N_RATES), lambda r: inner_level_positions(word0, fs0, lvl_queries, tabs, squeezes_g, mldsa_LIG_TREE_DEPTH[ml + r * mldsa_LIG_RATE_STRIDE], mldsa_LIG_CAP_DEPTH[ml + r * mldsa_LIG_RATE_STRIDE]))
        if const(lvl != last):
            no_rate = StackBuf(8)
            sp, lam = squeeze(fs0, no_rate, 0)
            lam_inv = 1 / (lam + is_zero(lam))  # any value at lam = 0, which scales every use
            fs0 = fs_ptr(sp)
            hs = 0  # the queries are not checked against a sent polynomial here
        else:
            lam = 0
            lam_inv = 0
            hs = HeapBuf(GEN ** yr_len)
            for c in unroll(0, yr_len):
                sc = 1
                for i in unroll(0, yr_log):
                    if const((c // 2 ** i) % 2 == 1):
                        sc = sc * mldsa_VANISH_INVS_BY_COLS[vanish + i]
                hs[GEN ** c] = final_msg[GEN ** c] * sc

        fin = (lvl + 1) // (last + 1)  # 1 at the final level, whose queries are checks
        root_0, root_1, lam_pow = match(log(rate_sel), range(0, mldsa_LIG_N_RATES), lambda r: inner_level_queries(lam, fold_challenges * GEN ** folds_off, hs, lvl_queries, zeros, tabs, mldsa_LIG_QUERIES[ml + r * mldsa_LIG_RATE_STRIDE], 1 // (lvl + 1), folds, mldsa_LIG_LEAF_CELLS[ml], mldsa_LIG_TREE_DEPTH[ml + r * mldsa_LIG_RATE_STRIDE], mldsa_LIG_CAP_DEPTH[ml + r * mldsa_LIG_RATE_STRIDE], mu * fin, fin))
        level_roots[GEN ** (2 * lvl)] = root_0
        level_roots[GEN ** (2 * lvl + 1)] = root_1

        if const(lvl != last):
            out_of_domain_scalars[GEN ** (lvl + 1)] = lam
            claim = claim + lam * out_of_domain_y
            level_scales[GEN ** lvl] = lam * lam * lam_pow
            level_lam_invs[GEN ** lvl] = lam_inv

    tail_challenges = HeapBuf(GEN ** mldsa_YR_LOG_CAP)
    for j in unroll(0, yr_log):
        fs0, cursor, claim, tail_c = plain_round(fs0, cursor, claim)
        tail_challenges[GEN ** j] = tail_c
    for j in unroll(yr_log, mldsa_YR_LOG_CAP):
        tail_challenges[GEN ** j] = 0

    yr_at_tail = inner_fold_final_msg(final_msg, tail_challenges, yr_log)

    fold_head = n_folds - lane_folds
    point = HeapBuf(SIZE_BITS + QKECCAK_SLOT_LOG)
    point1 = HeapBuf(SIZE_BITS + QKECCAK_SLOT_LOG)
    for j in unroll(0, fold_head):
        point[GEN ** j] = fold_challenges[GEN ** (lane_folds + j)]
        point1[GEN ** j] = 1 + fold_challenges[GEN ** (lane_folds + j)]
    for j in unroll(0, yr_log):
        point[GEN ** (fold_head + j)] = tail_challenges[GEN ** j]
        point1[GEN ** (fold_head + j)] = 1 + tail_challenges[GEN ** j]
    for j in unroll(0, lane_folds):
        point[GEN ** (fold_head + yr_log + j)] = fold_challenges[GEN ** j]
        point1[GEN ** (fold_head + yr_log + j)] = 1 + fold_challenges[GEN ** j]
    for j in unroll(n_folds + yr_log, SIZE_BITS + QKECCAK_SLOT_LOG):
        point[GEN ** j] = 0
        point1[GEN ** j] = 1

    basis_d = HeapBuf(GEN ** (n_levels * mldsa_LIG_LOG_MSG_COLS_CAP))
    level_scale = HeapBuf(GEN ** n_levels)
    level_after = HeapBuf(GEN ** n_levels)  # the product of the challenges after the level
    for lvl in unroll(0, last):
        ml = m_idx * mldsa_LIG_MAX_LEVELS + lvl
        prefix_len = mldsa_LIG_RESIDUAL_PREFIX_LEN[ml]
        vanish = mldsa_LIG_LOG_MSG_COLS[ml] * (mldsa_LIG_LOG_MSG_COLS[ml] + 1) // 2
        scale = level_scales[GEN ** lvl]
        after = GEN ** 0
        for t in unroll(0, prefix_len):
            after *= fold_challenges[GEN ** (mldsa_LIG_RESIDUAL_FOLD_OFF[ml] + t)]
        for j in unroll(0, yr_log):
            after *= tail_challenges[GEN ** j]
        zero = is_zero(after)
        nonzero = 1 + zero
        for t in unroll(0, prefix_len):
            fold_c = fold_challenges[GEN ** (mldsa_LIG_RESIDUAL_FOLD_OFF[ml] + t)]
            coef_b = fold_c * mldsa_VANISH_INVS_BY_COLS[vanish + t]
            basis_d[GEN ** (lvl * mldsa_LIG_LOG_MSG_COLS_CAP + t)] = (1 + fold_c) * (1 / (coef_b * nonzero + zero))
            scale *= coef_b
        for j in unroll(0, yr_log):
            tail_c = tail_challenges[GEN ** j]
            coef_b = tail_c * mldsa_VANISH_INVS_BY_COLS[vanish + prefix_len + j]
            basis_d[GEN ** (lvl * mldsa_LIG_LOG_MSG_COLS_CAP + prefix_len + j)] = (1 + tail_c) * (1 / (coef_b * nonzero + zero))
            scale *= coef_b
        level_scale[GEN ** lvl] = scale
        level_after[GEN ** lvl] = after
    inner_chain = HeapBuf(GEN ** (2 * n_levels))
    inner_chain[GEN ** 0] = 0
    inner_chain[GEN ** 1] = claim
    for lvl in unroll(0, last):
        ml = m_idx * mldsa_LIG_MAX_LEVELS + lvl
        lvl_queries = queries * rates[4 * lvl]
        h, h_fold = inner_level_residual(lvl_queries, basis_d * GEN ** (lvl * mldsa_LIG_LOG_MSG_COLS_CAP), level_lam_invs[GEN ** lvl], rates[4 * lvl + 2], rates[4 * lvl + 3], mldsa_LIG_LOG_MSG_COLS[ml])
        zero = is_zero(level_after[GEN ** lvl])
        slow = inner_level_residual_slow(lvl_queries, fold_challenges * GEN ** mldsa_LIG_RESIDUAL_FOLD_OFF[ml], tail_challenges, out_of_domain_scalars[GEN ** (lvl + 1)], zero, rates[4 * lvl + 2], rates[4 * lvl + 3], mldsa_LIG_RESIDUAL_PREFIX_LEN[ml], yr_log, mldsa_LIG_LOG_MSG_COLS[ml] * (mldsa_LIG_LOG_MSG_COLS[ml] + 1) // 2)
        acc = inner_chain * GEN ** (2 * lvl)
        acc[GEN ** 2] = acc[GEN ** 0] + level_scale[GEN ** lvl] * h + slow
        acc[GEN ** 3] = acc[GEN ** 1] + level_scales[GEN ** lvl] * level_after[GEN ** lvl] * h_fold

    out_of_domain_inner = 0
    for out_of_domain_lvl in unroll(1, n_levels):
        ml = m_idx * mldsa_LIG_MAX_LEVELS + out_of_domain_lvl
        z_folded = mldsa_LIG_LOG_MSG_COLS[ml - 1] - yr_log
        ris_start = mldsa_LIG_FOLDS_OFF[ml]
        oz = out_of_domain_z * GEN ** (out_of_domain_lvl * mldsa_LIG_LOG_MSG_COLS_CAP)
        scalar = out_of_domain_scalars[GEN ** out_of_domain_lvl]
        for t in unroll(0, z_folded):
            scalar *= (1 + oz[GEN ** t] + fold_challenges[GEN ** (ris_start + t)])
        for t in unroll(0, yr_log):
            scalar *= (1 + oz[GEN ** (z_folded + t)] + tail_challenges[GEN ** t])
        out_of_domain_inner += scalar
    total = inner_chain * GEN ** (2 * last)
    return total[GEN ** 1], point, point1, total[GEN ** 0] + out_of_domain_inner, yr_at_tail, cursor


# ============================== inner-proof verification ============================
# The phases of `verify_sub`, in the order it runs them. Each takes and returns the
# Fiat-Shamir state pair and the stream cursor, so the sequence is what binds them.

def mldsa_verify_keccak(sp, cursor, tau_g, rho, output_lanes, z_vals, slices, stream):
    no_rate = StackBuf(8)
    incoming = StackBuf(8)
    fs_pack(incoming, 0, output_lanes[GEN ** 24], DS_OBSERVE)
    a = HeapBuf(KECCAK_LANE_BITS)
    sp, r = squeeze(sp, incoming, 1)
    a[1] = r
    for i in unroll(1, KECCAK_LANE_BITS):
        sp, r = squeeze(sp, no_rate, 0)
        a[GEN ** i] = r
    weights = HeapBuf(KECCAK_OUT_WORDS)
    table = HeapBuf(2 ** (KECCAK_LANE_BITS + 1) - 2)
    eqtree(a, table, KECCAK_LANE_BITS)
    out_value = 0
    for i in unroll(0, KECCAK_LANES):
        w = table[GEN ** (LANE_OFF + i)]
        weights[GEN ** i] = w
        out_value += w * output_lanes[GEN ** i]
    for i in unroll(KECCAK_LANES, KECCAK_OUT_WORDS):
        weights[GEN ** i] = 0
    in_value = 0
    pack_g = tau_g * INV_GEN ** KECCAK_PACK_LOG
    y_g = pack_g * GEN ** KECCAK_SEG_LOG
    y_bits = StackBuf(5)
    hint_decompose_bits_exponent(y_bits, y_g, 5)
    for j in unroll(0, 5):
        bit = y_bits[j]
        y_bits[j] = bit * bit
    step_g = GEN ** 0
    for j in unroll(KR_STEP_LOG, 5):
        step_g *= 1 + y_bits[j] * (1 + GEN ** (2 ** (j - KR_STEP_LOG)))
    rem_g = GEN ** 0
    for j in unroll(0, KR_STEP_LOG):
        rem_g *= 1 + y_bits[j] * (1 + GEN ** (2 ** j))
    assert step_g ** KR_STEP * rem_g == y_g
    rounds = HeapBuf((pack_g * GEN) ** OPEN_SLOTS)  # the opening's, sized before the first call
    point = HeapBuf(y_g)
    src = rho * GEN ** KECCAK_PACK_LOG
    for x in mul_range(1, pack_g):
        point[x] = src[x]
    segment = point * pack_g
    sp, r = squeeze(sp, no_rate, 0)
    segment[GEN ** 0] = r
    for i in unroll(1, KECCAK_SEG_LOG):
        sp, r = squeeze(sp, no_rate, 0)
        segment[GEN ** i] = r
    value_rate = StackBuf(8)
    committed, cursor = fs_next(value_rate, 0, cursor)
    fs0 = fs_ptr(sp)

    claims = HeapBuf((KECCAK_DEPTH + 1) * KC_SIZE)
    claims[GEN ** KC_KAPPA] = 1
    claims[GEN ** KC_POINT] = point
    mu_tree = HeapBuf(2 ** (KECCAK_PACK_LOG + 1) - 2)
    eqtree(rho, mu_tree, KECCAK_PACK_LOG)
    for i in unroll(0, KECCAK_PACK):
        claims[GEN ** (KC_MU + i)] = mu_tree[GEN ** (2 ** KECCAK_PACK_LOG - 2 + i)]
    first_words = weights
    claims[GEN ** KC_LANES] = first_words
    seg_tree = StackBuf(2 ** (KECCAK_SEG_LOG + 1) - 2)
    eqtree_frame(segment, seg_tree, KECCAK_SEG_LOG, 2 ** KECCAK_SEG_LOG)
    claims[GEN ** KC_VALUE] = committed + seg_tree[2 ** KECCAK_SEG_LOG - 2 + KECCAK_SEGMENTS - 1] * out_value

    for step in unroll(0, KECCAK_DEPTH):
        claim = claims * GEN ** (step * KC_SIZE)
        if step == 0:
            segment_tree = seg_tree
        else:
            claim_point = claim[GEN ** KC_POINT]
            segment_tree = StackBuf(2 ** (KECCAK_SEG_LOG + 1) - 2)
            eqtree_frame(claim_point * pack_g, segment_tree, KECCAK_SEG_LOG, 2 ** KECCAK_SEG_LOG)
        flips = StackBuf(KECCAK_IOTA_BITS)
        for i in unroll(0, KECCAK_IOTA_BITS):
            used = 0
            for t in unroll(KECCAK_IOTA_START[KECCAK_SEGMENTS * step], KECCAK_IOTA_START[KECCAK_SEGMENTS * step + KECCAK_SEGMENTS]):
                if const(KECCAK_IOTA_IDX[t] == i):
                    used = 1
            if const(used == 1):
                if step == 0:
                    bit_weight = first_words[GEN ** 0]
                    for k in unroll(0, len(KECCAK_OWIN_WORD)):
                        if const(KECCAK_OWIN_LANE[k] == 0):
                            if const(KECCAK_OWIN_FROM[k] // 2 ** i == 0):
                                if const((2 ** i - 1) // KECCAK_OWIN_END[k] == 0):
                                    bit_weight += first_words[GEN ** KECCAK_OWIN_WORD[k]] * KECCAK_OWIN_SCALE[k]
                    flips[i] = bit_weight * GEN ** (2 ** i - 1)
                else:
                    claim_flips = claim[GEN ** KC_FLIPS]
                    flips[i] = claim_flips[GEN ** i]
        iota = 0
        for m in unroll(0, KECCAK_SEGMENTS):
            flipped = 0
            for t in unroll(KECCAK_IOTA_START[KECCAK_SEGMENTS * step + m], KECCAK_IOTA_START[KECCAK_SEGMENTS * step + m + 1]):
                flipped += flips[KECCAK_IOTA_IDX[t]]
            iota += segment_tree[2 ** KECCAK_SEG_LOG - 2 + m] * flipped
        if step == 0:
            fs0, cursor = keccak_layer(fs0, value_rate[0], value_rate[1], cursor, y_g, step_g, rem_g, claim, claim * GEN ** KC_SIZE, iota, stream, 1)
        else:
            fs0, cursor = keccak_layer(fs0, 0, 0, cursor, y_g, step_g, rem_g, claim, claim * GEN ** KC_SIZE, iota, stream, 0)

    last = claims * GEN ** (KECCAK_DEPTH * KC_SIZE)
    sp, gamma = squeeze(fs0, no_rate, 0)
    value = last[GEN ** KC_VALUE] + gamma * (committed + gamma * in_value)
    fs0, cursor, value = keccak_plain_rounds(fs_ptr(sp), cursor, value, z_vals, KECCAK_PACK_LOG)
    eq_low = 1 + rho[GEN ** 0] + z_vals[GEN ** 0]
    for i in unroll(1, KECCAK_PACK_LOG):
        eq_low *= 1 + rho[GEN ** i] + z_vals[GEN ** i]
    last_point = last[GEN ** KC_POINT]
    z_pack = z_vals * GEN ** KECCAK_PACK_LOG
    rounds[GEN ** ROUND_FS] = fs0
    rounds[GEN ** ROUND_CURSOR] = cursor
    rounds[GEN ** ROUND_CLAIM] = value
    rounds[GEN ** OPEN_EQ_PACK] = 1
    rounds[GEN ** OPEN_EQ_INST] = eq_low
    for xt in mul_range(1, pack_g):
        rd = rounds * xt ** OPEN_SLOTS
        round_sp = rd[GEN ** ROUND_FS]
        cur = rd[GEN ** ROUND_CURSOR]
        rate = StackBuf(8)
        c0, cur = fs_next(rate, 0, cur)
        quadratic_term, cur = fs_next(rate, 1, cur)
        round_sp, challenge = squeeze(round_sp, rate, 2)
        z_pack[xt] = challenge
        challenge1 = 1 + challenge
        rd_next = rd * GEN ** OPEN_SLOTS
        fs_store(rd_next, ROUND_FS, 1, round_sp)
        rd_next[GEN ** ROUND_CURSOR] = cur
        rd_next[GEN ** ROUND_CLAIM] = c0 + challenge * (rd[GEN ** ROUND_CLAIM] + challenge1 * quadratic_term)
        rd_next[GEN ** OPEN_EQ_PACK] = rd[GEN ** OPEN_EQ_PACK] * (challenge1 + last_point[xt])
        rd_next[GEN ** OPEN_EQ_INST] = rd[GEN ** OPEN_EQ_INST] * (challenge1 + point[xt])
    opened = rounds * pack_g ** OPEN_SLOTS
    slot = z_vals * tau_g
    sp, cursor, value = keccak_plain_rounds(opened[GEN ** ROUND_FS], opened[GEN ** ROUND_CURSOR], opened[GEN ** ROUND_CLAIM], slot, QKECCAK_SLOT_LOG)
    rate = StackBuf(8)
    for z in unroll(0, BASE_FIELD_BITS):
        if z % 4 == 0:
            if z != 0:
                sp = fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        w, cursor = fs_next(rate, z % 4, cursor)
        slices[GEN ** z] = w
    slot_tree = StackBuf(2 ** (QKECCAK_SLOT_LOG + 1) - 2)
    eqtree_frame(slot, slot_tree, QKECCAK_SLOT_LOG, KECCAK_SLOTS_USED)
    last_seg = StackBuf(2 ** (KECCAK_SEG_LOG + 1) - 2)
    eqtree_frame(last_point * pack_g, last_seg, KECCAK_SEG_LOG, 2 ** KECCAK_SEG_LOG)
    in_lanes = StackBuf(KECCAK_LANES)
    for lane in unroll(0, KECCAK_LANES):
        lane_acc = 0
        for m in unroll(0, KECCAK_SEGMENTS):
            lane_acc += last_seg[2 ** KECCAK_SEG_LOG - 2 + m] * slot_tree[SLOT_OFF + KECCAK_LANES * m + lane]
        in_lanes[lane] = lane_acc
    last_local = last[GEN ** KC_LOCAL]
    level = StackBuf(64)
    for z in unroll(0, BASE_FIELD_BITS):
        level[z] = slices[GEN ** z]
    for t in unroll(0, KECCAK_Z_BITS):
        folded = StackBuf(64)
        fold_shifts(level, folded, last_local[GEN ** t], t)
        level = folded
    shifts = level
    low_tree = StackBuf(2 ** (KECCAK_PACK_LOG + 1) - 2)
    eqtree_frame(z_vals, low_tree, KECCAK_PACK_LOG, KECCAK_PACK)
    mu_at_low = 0
    for i in unroll(0, KECCAK_PACK):
        mu_at_low += low_tree[2 ** KECCAK_PACK_LOG - 2 + i] * last[GEN ** (KC_MU + i)]
    on_inputs = mu_at_low * opened[GEN ** OPEN_EQ_PACK] * keccak_form(last[GEN ** KC_LANES], shifts, in_lanes, 0)
    prefix = StackBuf(9)
    prefix[0] = 0
    for j in unroll(0, 8):
        byte = slices[GEN ** (8 * j + 7)]
        for u in unroll(1, 8):
            byte = byte * GEN + slices[GEN ** (8 * j + 7 - u)]
        if j == 0:
            prefix[1] = byte
        else:
            prefix[j + 1] = prefix[j] + GEN ** (8 * j) * byte
    out_lanes = StackBuf(KECCAK_LANES)
    lane_words = 0
    for lane in unroll(0, KECCAK_LANES):
        lane_acc = 0
        for m in unroll(0, KECCAK_SEGMENTS - 1):
            lane_acc += seg_tree[2 ** KECCAK_SEG_LOG - 2 + m] * slot_tree[SLOT_OFF + KECCAK_LANES * (1 + m) + lane]
        out_lanes[lane] = lane_acc
        lane_words += lane_acc * first_words[GEN ** lane]
    total = owin_total(lane_words * prefix[8], first_words, out_lanes, 0, prefix, 8)
    assert on_inputs + opened[GEN ** OPEN_EQ_INST] * gamma * total == value
    return fs_ptr(sp), cursor

def mldsa_eqtree(point_ptr, out, n_coords: Const):
    # The eq tensor of the n_coords challenges at point_ptr[0..n_coords), built by
    # doubling into out (size 2^(n_coords+1) - 2); the final 2^n_coords values start
    # at offset 2^n_coords - 2.
    r0 = point_ptr[GEN ** 0]
    out[GEN ** 0] = 1 + r0
    out[GEN ** 1] = r0
    for t in unroll(1, n_coords):
        rt = point_ptr[GEN ** t]
        one_plus_rt = 1 + rt
        prev = out * GEN ** (2 ** t - 2)
        lo = out * GEN ** (2 ** (t + 1) - 2)
        hi = lo * GEN ** (2 ** t)
        if const(t // 3 == 0):
            for j in unroll(0, 2 ** t):
                pw = prev[GEN ** j]
                lo[GEN ** j] = pw * one_plus_rt
                hi[GEN ** j] = pw * rt
        else:
            for x in mul_range(1, GEN ** (2 ** (t - 3))):
                src = prev * x ** 8
                left = lo * x ** 8
                right = hi * x ** 8
                for j in unroll(0, 8):
                    pw = src[GEN ** j]
                    left[GEN ** j] = pw * one_plus_rt
                    right[GEN ** j] = pw * rt
    return

def mldsa_inner_groups(sp, words, end):
    chain = HeapBuf(end * GEN)
    chain[1] = sp
    for x in mul_range(1, end):
        src = words * x ** 4
        rate = StackBuf(8)
        for j in unroll(0, 4):
            fs_pack(rate, j, src[GEN ** j], DS_OBSERVE)
        nxt = fs_perm(chain[x], rate, 4)
        fs_store(chain * x, 1, 1, nxt)
    return chain[end]

def mldsa_inner_draws(sp, words, draws, end, blocks: Const, rem: Const, stride: Const):
    chain = HeapBuf(end * GEN)
    chain[1] = sp
    for x in mul_range(1, end):
        src = words * x ** stride
        if const(blocks == 0):
            cap = chain[x]
        else:
            cap = mldsa_inner_groups(chain[x], src, GEN ** blocks)
        rate = StackBuf(8)
        for j in unroll(0, rem):
            fs_pack(rate, j, src[GEN ** (blocks * 4 + j)], DS_OBSERVE)
        nxt, val = squeeze(cap, rate, rem)
        draws[x] = val
        fs_store(chain * x, 1, 1, nxt)
    return chain[end]

def mldsa_gkr_small_basis(point, n: Const):
    if const(n == 0):
        leaf = HeapBuf(1)
        leaf[1] = 1
    else:
        tree = HeapBuf(GEN ** (2 ** (n + 1) - 2))
        mldsa_eqtree(point, tree, n)
        leaf = tree * GEN ** (2 ** n - 2)
    return leaf

def mldsa_gkr_tensor(out, low, high, end):
    for i in mul_range(1, end):
        dst = out * i ** 16
        h = high[i]
        for j in unroll(0, 16):
            dst[GEN ** j] = h * low[GEN ** j]
    return

def mldsa_gkr_live_basis(point, n: Const, width: Const):
    if const(n // 5 == 0):
        out = mldsa_gkr_small_basis(point, n)
    else:
        out = HeapBuf(GEN ** width)
        low = mldsa_gkr_small_basis(point, 4)
        high = mldsa_gkr_small_basis(point * GEN ** 4, n - 4)
        mldsa_gkr_tensor(out, low, high, GEN ** (width // 16))
        for j in unroll(16 * (width // 16), width):
            out[GEN ** j] = high[GEN ** (width // 16)] * low[GEN ** (j - 16 * (width // 16))]
    return out

def mldsa_gkr_basis(point, n: Const):
    return mldsa_gkr_live_basis(point, n, 2 ** n)

def mldsa_gkr_dot(a, b, end):
    sums = HeapBuf(end * GEN)
    sums[1] = 0
    for i in mul_range(1, end):
        sums[i * GEN] = sums[i] + a[i] * b[i]
    return sums[end]

def mldsa_gkr_inner_blocks(a, b, end):
    sums = HeapBuf(end * GEN)
    sums[1] = 0
    for i in mul_range(1, end):
        left = a * i ** 16
        right = b * i ** 16
        val = sums[i]
        for j in unroll(0, 16):
            val += left[GEN ** j] * right[GEN ** j]
        sums[i * GEN] = val
    return sums[end]

def mldsa_gkr_inner(a, b, width: Const):
    val = mldsa_gkr_inner_blocks(a, b, GEN ** (width // 16))
    for j in unroll(16 * (width // 16), width):
        val += a[GEN ** j] * b[GEN ** j]
    return val

def mldsa_gkr_norm(claim, prev, messages, draws, end):
    state = HeapBuf(end * GEN)
    state[1] = claim
    for i in mul_range(1, end):
        x = draws[i]
        r = prev[i]
        q = messages * i ** 2
        state[i * GEN] = state[i] + (r + x) * q[1] + (r + x * x) * q[GEN]
    return state[end]

def mldsa_gkr_embedding(s):
    s_powers = StackBuf(KECCAK_FAC_DEG)
    s_powers[0] = 1
    s_powers[1] = s
    for b in unroll(2, KECCAK_FAC_DEG):
        s_powers[b] = s_powers[b - 1] * s
    factors = StackBuf(KECCAK_EMB_CELLS)
    for f in unroll(0, KECCAK_FAC_N):
        acc = 0
        for t in unroll(KECCAK_FAC_START[f], KECCAK_FAC_START[f + 1]):
            acc += s_powers[KECCAK_FAC_IDX[t]]
        factors[f] = acc
    for t in unroll(0, len(KECCAK_EMB_A)):
        factors[KECCAK_FAC_N + t] = factors[KECCAK_EMB_A[t]] * factors[KECCAK_EMB_B[t]]
    mu = HeapBuf(16)
    kappa = 0
    for i in unroll(0, 16):
        mu[GEN ** i] = factors[KECCAK_EMB_OUT[i]]
        kappa += factors[KECCAK_EMB_OUT[i]]
    return mu, kappa

def mldsa_gkr_projection(mu, product):
    readers = StackBuf(KECCAK_PROJ_CELLS)
    for i in unroll(0, 16):
        readers[i] = mu[GEN ** i]
    for t in unroll(0, len(KECCAK_PROJ_A)):
        readers[16 + t] = readers[KECCAK_PROJ_A[t]] + readers[KECCAK_PROJ_B[t]]
    value = 0
    for i in unroll(0, 47):
        value += readers[KECCAK_PROJ_OUT[i]] * product[GEN ** i]
    return value

def mldsa_gkr_fixed(claim, mu, pack, scale, msg, ch, kp, b: Const):
    assert mldsa_gkr_projection(mu, msg) == claim
    t = ch[1]
    s = (t * t + t + KECCAK_POINT_OFFSET) * Y_INV
    mu2, kappa = mldsa_gkr_embedding(s)
    value = msg[GEN ** 46]
    for j in unroll(1, 47):
        value = value * s + msg[GEN ** (46 - j)]
    pack2 = ch * GEN
    value = mldsa_gkr_norm(value, pack, msg * GEN ** 47, pack2, kp)
    local = pack2 * kp
    q = msg * GEN ** 47 * kp ** 2
    for j in unroll(0, b):
        x = local[GEN ** j]
        quadratic_term = q[GEN ** (3 * j + 1)]
        c3 = q[GEN ** (3 * j + 2)]
        value = q[GEN ** (3 * j)] + x * (value + quadratic_term + c3 + x * (quadratic_term + x * c3))
    t = q * GEN ** (3 * b)
    assert value == scale * (kappa * t[1] + t[GEN] * t[GEN ** 2])
    beta = local[GEN ** b]
    return t[1] + beta * (t[GEN] + beta * t[GEN ** 2]), mu2, pack2, local, beta

def mldsa_gkr_product_tree(stream, ch, root, pointout, depth, size):
    points = HeapBuf(size)
    rows = HeapBuf((depth * GEN) ** 3)
    rows[1] = root
    rows[GEN] = 1
    rows[GEN ** 2] = ch
    for j in mul_range(1, depth):
        row = rows * j ** 3
        off = row[GEN]
        msg = stream * off ** 2
        draw = ch * off
        value = mldsa_gkr_norm(row[1], row[GEN ** 2], msg, draw, j)
        a = msg[j ** 2]
        b = msg[j ** 2 * GEN]
        assert value == a * b
        y = draw[j]
        pt = points * off
        pt[1] = y
        for i in mul_range(1, j):
            pt[i * GEN] = draw[i]
        row[GEN ** 3] = a + y * (a + b)
        row[GEN ** 4] = off * j * GEN
        row[GEN ** 5] = pt
    last = rows * depth ** 3
    assert last[GEN] == size
    prev = last[GEN ** 2]
    for i in mul_range(1, depth):
        pointout[i] = prev[i]
    return last[1]

def mldsa_position(point, pg, first):
    buf = HeapBuf((pg * GEN) ** 2)
    buf[1] = 0
    buf[GEN] = first
    for j in mul_range(1, pg):
        row = buf * j ** 2
        row[GEN ** 2] = row[1] + point[j] * row[GEN]
        row[GEN ** 3] = row[GEN] * 2
    return buf[pg ** 2]

def mldsa_eq(a, b, end):
    buf = HeapBuf(end * GEN)
    buf[1] = 1
    for j in mul_range(1, end):
        buf[j * GEN] = buf[j] * (1 + a[j] + b[j])
    return buf[end]

def mldsa_zero_basis(a, end):
    buf = HeapBuf(end * GEN)
    buf[1] = 1
    for j in mul_range(1, end):
        buf[j * GEN] = buf[j] * (1 + a[j])
    return buf[end]

def mldsa_pad(tp, bits, pg):
    buf = HeapBuf((pg * GEN) ** 2)
    buf[1] = 0
    buf[GEN] = 1
    for i in mul_range(1, pg):
        j = pg / (GEN * i)
        row = buf * i ** 2
        t = tp[j]
        b = bits[j]
        row[GEN ** 2] = row[1] + row[GEN] * (1 + b) * t
        row[GEN ** 3] = row[GEN] * (1 + t + b)
    return buf[pg ** 2]

def mldsa_replace(pack, u, low, high, size):
    result = HeapBuf(size)
    for j in mul_range(1, low):
        result[j] = pack[j]
    for j in unroll(0, 10):
        result[low * GEN ** j] = u[GEN ** j]
    for j in mul_range(1, high):
        k = low * GEN ** 10 * j
        result[k] = pack[k]
    return result

def mldsa_gkr_map_coeffs(ch):
    cs = HeapBuf(64)
    for b in unroll(0, 8):
        v = ch[GEN ** (8 + b)]
        for j in unroll(0, 8):
            cs[GEN ** (8 * j + b)] = ch[GEN ** j] * v
            if const(j != 7):
                for k in unroll(0, 8):
                    v = v * v
    return cs

