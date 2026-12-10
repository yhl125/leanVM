@inline
def mldsa_fs_absorb_nonce(sp, rate, k: Const, nonce):
    # A grinding nonce as waiting scalar k (k < 4), with its own tag, then the
    # permutation that draws the next challenge, its first cell, and carries the
    # proof of work, the first lane of its second cell (`inner_grind_check`).
    assert_in_k(nonce, 0)
    inner_fs_pack(rate, k, nonce, DS_POW_NONCE)
    nxt = inner_fs_perm(sp, rate, k + 1)
    return nxt

@inline
def mldsa_fs_grind_squeeze(sp, rate, k: Const, cursor, tabs, bits: Const):
    # A challenge after a grind of `bits`, k scalars waiting (k <= 4): the nonce under
    # `cursor` joins them, a fifth permuting the four first, and its permutation draws
    # the challenge. A grind of zero bits is no nonce, a plain inner_squeeze. Returns the new
    # sponge, the challenge and the cursor.
    if const(bits == 0):
        nxt = inner_fs_perm(sp, rate, k)
        cur = cursor
    elif const(k == 4):
        full = inner_fs_perm(sp, rate, 4)
        nonce_rate = StackBuf(8)
        nxt = mldsa_fs_absorb_nonce(full, nonce_rate, 0, cursor[GEN ** 0])
        inner_grind_check(nxt[1], tabs, bits)
        cur = cursor * GEN
    else:
        nxt = mldsa_fs_absorb_nonce(sp, rate, k, cursor[GEN ** 0])
        inner_grind_check(nxt[1], tabs, bits)
        cur = cursor * GEN
    return nxt, nxt[0], cur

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

def mldsa_fold_final_msg(msg, point, log_len: Const):
    weights = StackBuf(2 * mldsa_YR_LOG_CAP)
    for j in unroll(0, log_len):
        weights[2 * j] = 1 + point[GEN ** j]
        weights[2 * j + 1] = point[GEN ** j]
    # Weighted fold of the final_msg multilinear over 2^log_len values (log_len is
    # the candidate's yr_log_n; the frame buffers use the global max size).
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
def mldsa_opening_round(fs0, fs1, fs2, fs3, fs4, cursor, claim, tabs, alphas, coefs):
    # One fold round: the four scalars [u0, w, c0, gkr], grind, then alpha, beta. The
    # row folds read alpha, beta at coefs[0..2]; alpha is also the point's coordinate.
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    msg = StackBuf(8)
    u0, cursor = inner_fs_next(msg, 0, cursor)
    w, cursor = inner_fs_next(msg, 1, cursor)
    c0, cursor = inner_fs_next(msg, 2, cursor)
    gkr, cursor = inner_fs_next(msg, 3, cursor)
    sp, alpha, cursor = mldsa_fs_grind_squeeze(sp, msg, 4, cursor, tabs, mldsa_FOLD_GRIND_BITS)
    rate = StackBuf(8)
    sp, beta = inner_squeeze(sp, rate, 0)
    alphas[GEN ** 0] = alpha
    coefs[GEN ** 0] = alpha
    coefs[GEN ** 1] = beta
    # u0 + alpha (u0 + claim) + alpha^2 w + beta c0 + alpha beta (c0 + gkr)
    out = u0 + beta * c0 + alpha * (u0 + claim + alpha * w + beta * (c0 + gkr))
    return sp[8], sp[9], sp[10], sp[11], sp[12], cursor, out

def mldsa_opening_message(fs0, fs1, fs2, fs3, fs4, cursor, out, n: Const, nonce: Const):
    # n stream words into out, then, with `nonce`, a grinding nonce, then the
    # permutation the next challenge comes from. Returns that output's first cell (the
    # challenge), its second (where the proof of work is), its capacity and the cursor.
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    rate = StackBuf(8)
    for pos in unroll(0, n):
        if pos % 4 == 0:
            if pos != 0:
                sp = inner_fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        value, cursor = inner_fs_next(rate, pos % 4, cursor)
        out[GEN ** pos] = value
    if const(nonce == 1):
        if const(n % 4 == 0):
            if const(n != 0):
                sp = inner_fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        sp = mldsa_fs_absorb_nonce(sp, rate, n % 4, cursor[GEN ** 0])
        cursor = cursor * GEN
    elif const(n == 0):
        sp = inner_fs_perm(sp, rate, 0)
    else:
        sp = inner_fs_perm(sp, rate, (n + 3) % 4 + 1)
    return sp[0], sp[1], sp[8], sp[9], sp[10], sp[11], sp[12], cursor

def mldsa_opening_tail_round(fs0, fs1, fs2, fs3, fs4, cursor, claim, tabs):
    # One round of the closing sumcheck: h(0) + h(1) == claim fixes h's linear
    # coefficient, so c0 and quadratic_term are sent and h(r) = c0 + r (claim + (1 + r) quadratic_term). Then
    # the round's grind.
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    rate = StackBuf(8)
    c0, cursor = inner_fs_next(rate, 0, cursor)
    quadratic_term, cursor = inner_fs_next(rate, 1, cursor)
    sp, r, cursor = mldsa_fs_grind_squeeze(sp, rate, 2, cursor, tabs, mldsa_ROUND2_GRIND_BITS)
    return sp[8], sp[9], sp[10], sp[11], sp[12], cursor, c0 + r * (claim + (1 + r) * quadratic_term), r

@inline
def mldsa_walk_path(n0, n1, wins, cap, flags, path_depth: Const):
    # The path, a window of inner_QW levels a dispatch (`inner_decode_query_windows`): each arm knows its
    # levels' order bits, so it hashes the running node against its hinted sibling.
    # Sized to the depth, a multiple of inner_QW but where the depth caps the cap.
    if const(path_depth == 6):
        path = StackBuf(12)
    elif const(path_depth == 12):
        path = StackBuf(24)
    elif const(path_depth == 18):
        path = StackBuf(36)
    elif const(path_depth == 24):
        path = StackBuf(48)
    else:
        path = StackBuf(mldsa_LIG_PATH_CAP)
    hint_witness(path[0:2 * path_depth], "inner_merkle_children")
    for i in unroll(0, (path_depth + inner_QW - 1) // inner_QW):
        if const(inner_QW * i + inner_QW == inner_QW * ((path_depth + inner_QW - 1) // inner_QW)):
            width = path_depth - inner_QW * i
        else:
            width = inner_QW
        w = wins[GEN ** i]
        bits = StackBuf(6)
        hint_decompose_bits_exponent(bits, w, width)
        rebuilt = 1
        for r in unroll(0, width):
            bit = bits[r]
            assert bit * bit == bit
            rebuilt *= 1 + bit * (1 + GEN ** (2 ** r))
            lvl = inner_QW * i + r
            nxt = StackBuf(2)
            if bit == 0:
                keccak([n0, n1], path[2 * lvl:2 * lvl + 2], nxt)
            else:
                keccak(path[2 * lvl:2 * lvl + 2], [n0, n1], nxt)
            n0 = nxt[0]
            n1 = nxt[1]
        assert rebuilt == w
    # The reached cap leaf is node 2*parent + bit at cells 2*node, 2*node + 1, where
    # parent = 2^(cap_depth-1) + q: the child bit and q are the last two windows, g^bit
    # and g^q, the constant parts folded into `cap` and `flags` by `mldsa_level_queries`, so
    # one copy serves every cap depth. Every cap is at least two levels deep
    # (`inner_decode_query_windows` gives q cap_depth - 1 bits).
    wb = wins[GEN ** ((path_depth + inner_QW - 1) // inner_QW)]
    q = wins[GEN ** ((path_depth + inner_QW - 1) // inner_QW + 1)]
    flags_q = flags * q
    flags_q[GEN ** 0] = 1  # the cap check propagates this obligation to the root
    q2 = q * q
    leaf = cap * q2 * q2 * (wb * wb)
    leaf[GEN ** 0] = n0
    leaf[GEN ** 1] = n1
    return

@inline
def mldsa_opening_query(cap, flags, coefs, hs, x, wins, base: Const, folds: Const, leaf_cells: Const, path_depth: Const, mu: Const, vanish: Const, n_hs: Const, hs_bits: Const, final: Const):
    # One query: hash the hinted row up its Merkle path into the shared cap, then fold
    # it at its point x round by round as the prover folded the lanes. A row is one
    # hinted word a lane: a K lane at level 0, whose leaf image lists the lanes from the
    # top down, an E word deeper, which is already the leaf's cell. At a non-final level
    # the fold is returned (its high part's share is taken out in mldsa_open_stacked's
    # residual pass); at the final level it must be P_final(x).
    interleave = const(2 ** folds)
    if const(folds // 5 == 0):
        row = StackBuf(16)
        acc = StackBuf(16)
    else:
        row = StackBuf(mldsa_LIG_ROW_CAP)
        acc = StackBuf(mldsa_LIG_ROW_CAP)
    wire_index = hint_witness("inner_indices")
    assert wire_index == x
    leaf_hash_state = StackBuf(2)
    if base == 1:
        # The first z words of a level-0 leaf image are the lanes the commitment leaves
        # out, the compile-time zeros the native verifier puts there (`level0_leaf`): z =
        # leaf words - transmitted lanes. Only the rest is hinted, packed, hashed and folded.
        # Packing proves each hinted lane is in K before hashing or folding it.
        z = const(interleave - mldsa_LIG_LEVEL0_LANES)
        hint_witness(row[z:interleave], "inner_merkle_leaf_rows")
        packed_row = StackBuf(mldsa_LIG_PACKED_ROW_CAP)
        for jb in unroll(0, interleave // 2):
            if const((2 * jb + 2) // (z + 1) == 0):  # both words below z: zero
                packed_row[jb] = 0
            elif const((2 * jb + 1) // (z + 1) == 0):  # the first below z
                assert_in_k(row[2 * jb + 1], row[2 * jb + 1])
                packed_row[jb] = inner_Y_TOWER * row[2 * jb + 1]
            else:
                packed_row[jb] = inner_pack64x2(row[2 * jb], row[2 * jb + 1])
        keccak_cells(packed_row[0:leaf_cells], leaf_hash_state)
    else:
        hint_witness(row[0:interleave], "inner_merkle_leaf_rows")
        keccak_cells(row[0:leaf_cells], leaf_hash_state)
    mldsa_walk_path(leaf_hash_state[0], leaf_hash_state[1], wins, cap, flags, path_depth)
    # Round j takes the lane pairs (F, G) to G + t F, t = alpha + beta x.
    for j in unroll(0, folds):
        t = coefs[GEN ** (2 * j)] + coefs[GEN ** (2 * j + 1)] * x
        n_out = const(2 ** (folds - 1 - j))
        if const(base == 1):
            # Of the round's lanes the first ceil(n / 2^j) are live, n = interleave - z the
            # committed ones; the others are zero, and neither computed nor read
            # (`level0_fold_round`).
            live = const((interleave - z + 2 ** j - 1) // 2 ** j)
            for m in unroll(0, const((live + 1) // 2)):
                if const(j == 0):
                    if const((2 * m + 2) // (live + 1) == 0):  # lane 2m + 1 live
                        acc[m] = row[interleave - 2 - 2 * m] + t * row[interleave - 1 - 2 * m]
                    else:
                        acc[m] = t * row[interleave - 1 - 2 * m]
                else:
                    src = const(interleave - 4 * n_out)
                    if const((2 * m + 2) // (live + 1) == 0):  # lane 2m + 1 live
                        acc[interleave - 2 * n_out + m] = acc[src + 2 * m + 1] + t * acc[src + 2 * m]
                    else:
                        acc[interleave - 2 * n_out + m] = t * acc[src + 2 * m]
        else:
            for m in unroll(0, n_out):
                if const(j == 0):
                    acc[m] = row[2 * m + 1] + t * row[2 * m]
                else:
                    src = const(interleave - 4 * n_out)
                    acc[interleave - 2 * n_out + m] = acc[src + 2 * m + 1] + t * acc[src + 2 * m]
    value = acc[interleave - 2]
    if const(final == 1):
        # The unnormalized W_i(x) for i <= mu, W_(i+1) = W_i (W_i + W_i(beta_i)).
        ws = StackBuf(mldsa_YR_LOG_CAP + 1)
        ws[0] = x
        for i in unroll(1, mu + 1):
            ws[i] = ws[i - 1] * (ws[i - 1] + mldsa_VANISH_BY_COLS[vanish + i - 1])
        assert value == novel_eval(hs, ws, n_hs, hs_bits)
        out = 0
    else:
        out = value
    return out

def mldsa_opening_queries(cap, flags, lam_inv, coefs, hs, positions, query_win_ptrs, n_iters_g, odd_g, base: Const, folds: Const, leaf_cells: Const, path_depth: Const, mu: Const, vanish: Const, n_hs: Const, hs_bits: Const, final: Const):
    # Specialize by row and path shape so opening configurations share query code.
    # Base-field rows (level 0) run two queries an iteration, sharing the loop
    # overhead and the challenge reads; an odd count, odd_g = g, runs its first query
    # alone, ahead of the pairs, the parity runtime so both share this code. Extension
    # rows run one query an iteration, odd_g = 1.
    # Query k is weighted lam^k: the chain runs h <- (h + v_k) / lam, ending at
    # sum_k lam^(k - n) v_k, which the caller scales by lam^n. The final level's
    # queries are checks, with nothing to sum.
    chain = HeapBuf(n_iters_g * GEN)
    # The loop's positions and window pointers, past a base row's odd first query: one pair, so
    # an iteration carries no pointer it does not read.
    if const(base == 1):
        if odd_g != 1:
            chain[GEN ** 0] = mldsa_opening_query(cap, flags, coefs, hs, positions[GEN ** 0], query_win_ptrs[GEN ** 0], base, folds, leaf_cells, path_depth, mu, vanish, n_hs, hs_bits, final) * lam_inv
        else:
            chain[GEN ** 0] = 0
        loop_pos = positions * odd_g
        loop_wins = query_win_ptrs * odd_g
    else:
        chain[GEN ** 0] = 0
        loop_pos = positions
        loop_wins = query_win_ptrs
    for xi in mul_range(1, n_iters_g):
        if base == 1:
            sq = xi * xi
            pair_pos = loop_pos * sq
            pair_wins = loop_wins * sq
            d0 = mldsa_opening_query(cap, flags, coefs, hs, pair_pos[GEN ** 0], pair_wins[GEN ** 0], base, folds, leaf_cells, path_depth, mu, vanish, n_hs, hs_bits, final)
            d1 = mldsa_opening_query(cap, flags, coefs, hs, pair_pos[GEN ** 1], pair_wins[GEN ** 1], base, folds, leaf_cells, path_depth, mu, vanish, n_hs, hs_bits, final)
            if final == 0:
                chain[xi * GEN] = ((chain[xi] + d0) * lam_inv + d1) * lam_inv
        else:
            d = mldsa_opening_query(cap, flags, coefs, hs, loop_pos[xi], loop_wins[xi], base, folds, leaf_cells, path_depth, mu, vanish, n_hs, hs_bits, final)
            if final == 0:
                chain[xi * GEN] = (chain[xi] + d) * lam_inv
    if final == 0:
        total = chain[n_iters_g]
    else:
        total = 0
    return total

@inline
def mldsa_residual_query(basis_chain, row_d, hs, n_cols: Const, n_hs: Const, hs_bits: Const):
    # prod_t (d_t + chain_t) over one query's message-column coordinates, chain_t =
    # W_t(x), x the query position; then the high part's share of the query's fold,
    # What_mu(x) sum_j p_(2^mu + j) X_j(x), its normalizers in hs.
    ws = StackBuf(HIGH_BITS_CAP)
    ws[0] = basis_chain
    prefix_eq = row_d[GEN ** 0] + basis_chain
    for t in unroll(1, n_cols + 1):
        # subspace-vanishing recurrence for the novel-basis point, a function of n_cols alone
        if const(t // HIGH_BITS_CAP == 0):
            ws[t] = basis_chain * (basis_chain + mldsa_VANISH_BY_COLS[n_cols * (n_cols + 1) // 2 + t - 1])
            basis_chain = ws[t]
        else:
            basis_chain *= basis_chain + mldsa_VANISH_BY_COLS[n_cols * (n_cols + 1) // 2 + t - 1]
        if const(t != n_cols):
            prefix_eq *= row_d[GEN ** t] + basis_chain
    return prefix_eq, basis_chain * novel_eval(hs, ws, n_hs, hs_bits)

def mldsa_level_residual(positions, row_d, hs, lam_inv, batches_g, rest_g, n_cols: Const, n_hs: Const, hs_bits: Const):
    # A non-final level's residual chains at the terminal point, over n = RES_BATCH b + r
    # queries, batches_g = g^b and rest_g = g^r: RES_BATCH queries an iteration sharing the
    # row's reads and constants, then the r left one at a time. The counts are runtime, so
    # levels of one column shape share this code. Query q is weighted lam^q: each chain
    # runs h <- (h + term_q) * lam_inv, ending at lam^-n * sum_q lam^q term_q.
    chain = HeapBuf((batches_g * rest_g * GEN) ** 2)
    chain[GEN ** 0] = 0
    chain[GEN ** 1] = 0
    for xr in mul_range(1, batches_g):
        batch = positions * xr ** RES_BATCH
        rec = chain * xr * xr
        h = rec[GEN ** 0]
        h_high = rec[GEN ** 1]
        for k in unroll(0, RES_BATCH):
            eq_q, high_q = mldsa_residual_query(batch[GEN ** k], row_d, hs, n_cols, n_hs, hs_bits)
            h = (h + eq_q) * lam_inv
            h_high = (h_high + high_q) * lam_inv
        rec[GEN ** 2] = h
        rec[GEN ** 3] = h_high
    rest = chain * batches_g ** 2
    tail = positions * batches_g ** RES_BATCH
    for xq in mul_range(1, rest_g):
        rq = rest * xq * xq
        eq_q, high_q = mldsa_residual_query(tail[xq], row_d, hs, n_cols, n_hs, hs_bits)
        rq[GEN ** 2] = (rq[GEN ** 0] + eq_q) * lam_inv
        rq[GEN ** 3] = (rq[GEN ** 1] + high_q) * lam_inv
    end = rest * rest_g ** 2
    return end[GEN ** 0], end[GEN ** 1]

def mldsa_residual_at_query(x, fold_cs, tail_cs, prefix_len: Const, yr_log: Const, vanish: Const):
    # prod_t (a_t + b_t chain_t) at the query position x, unfactored, the challenges read at
    # runtime: mldsa_residual_query's weight for a level with a zero challenge.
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

def mldsa_weighted_level_residual(positions, fold_cs, tail_cs, lam, zero, n_queries: Const, prefix_len: Const, yr_log: Const, vanish: Const):
    # On a level with a zero challenge (zero = 1), where b_t = 0 leaves the factored chains
    # nothing to divide by: lam^2 sum_q lam^q (the query's unfactored weight); 0 otherwise.
    out = StackBuf(1)
    if zero == 0:
        out[0] = zero
    else:
        out[0] = mldsa_level_residual_sum(positions, fold_cs, tail_cs, lam, n_queries, prefix_len, yr_log, vanish)
    return out[0]

def mldsa_level_residual_sum(positions, fold_cs, tail_cs, lam, n_queries: Const, prefix_len: Const, yr_log: Const, vanish: Const):
    # lam^2 sum_q lam^q (the query's unfactored weight), over g^n_queries queries.
    acc = HeapBuf(GEN ** (n_queries + 1))
    pw = HeapBuf(GEN ** (n_queries + 1))
    acc[GEN ** 0] = 0
    pw[GEN ** 0] = lam * lam
    for xq in mul_range(1, GEN ** n_queries):
        acc[xq * GEN] = acc[xq] + pw[xq] * mldsa_residual_at_query(positions[xq], fold_cs, tail_cs, prefix_len, yr_log, vanish)
        pw[xq * GEN] = pw[xq] * lam
    return acc[GEN ** n_queries]

def mldsa_level_queries(lam, lam_inv, coefs, hs, positions, win_ptrs, n_queries: Const, base: Const, folds: Const, leaf_cells: Const, depth: Const, cap_depth: Const, mu: Const, n_hs: Const, hs_bits: Const, final: Const):
    # A level's Merkle cap, hinted and checked up to its root, and the level's query batch
    # walked into it. Returns the root, the batch's sum, and lam^n_queries. At level 0 a
    # leaf image lists its lanes from the top down: the lanes a padding-free commitment
    # leaves out are its LEADING words, whose whole blocks the committer hashes once for
    # all leaves. The flip is a compile-time index.
    cap = HeapBuf(GEN ** (4 * 2 ** cap_depth))
    hint_witness(cap[0:4 * 2 ** cap_depth], "inner_merkle_caps")
    flags = HeapBuf(GEN ** (2 ** cap_depth))
    hint_witness(flags[0:2 ** cap_depth], "inner_merkle_cap_active")
    root_0, root_1 = inner_verify_merkle_cap(cap, flags, cap_depth)
    if const(base == 1):
        pairs = n_queries // 2
        odd = n_queries % 2
    else:
        pairs = n_queries
        odd = 0
    # The cap leaf and flag a query reaches, offset past the levels above it.
    batched = mldsa_opening_queries(cap * GEN ** (2 ** (cap_depth + 1)), flags * GEN ** (2 ** (cap_depth - 1)), lam_inv, coefs, hs, positions, win_ptrs, GEN ** pairs, GEN ** odd, base, folds, leaf_cells, depth - cap_depth, mu, mu * (mu + 1) // 2, n_hs, hs_bits, final)
    return root_0, root_1, batched, lam ** n_queries

@inline
def mldsa_level_rate(ml: Const, r: Const):
    # A level's values that its rate sets, as g-powers: where its query positions start, its
    # squeezes, its queries in residual batches and the rest. Bound once, they leave the level's
    # rate dispatches the same runtime arguments in every arm, which fuses them.
    q = mldsa_LIG_QUERIES[ml + r * mldsa_LIG_RATE_STRIDE]
    return GEN ** mldsa_LIG_POS_OFF[ml + r * mldsa_LIG_RATE_STRIDE], GEN ** mldsa_LIG_SQUEEZES[ml + r * mldsa_LIG_RATE_STRIDE], GEN ** (q // RES_BATCH), GEN ** (q % RES_BATCH)

@inline
def mldsa_positions_total(m_idx: Const, r: Const):
    # Every level's query positions at rate r, as the g-power a HeapBuf takes.
    return GEN ** mldsa_LIG_POS_TOTAL[m_idx + r * mldsa_LIG_N_LOG_SIZES]

def mldsa_open_stacked(m_idx: Const, rate_sel, fs0, fs1, fs2, fs3, fs4, target, commit_root_0, commit_root_1, cursor, tabs):
    assert rate_sel == 1
    # The stacked WHIR opening, one specialization per committed log-size m_idx, the
    # rate g^rate_sel dispatched per level by a `match` into `mldsa_level_rate` (query positions'
    # offsets, squeezes, query counts), `inner_level_positions` and `mldsa_level_queries` (tree and cap
    # depths, query counts), which read the tables a rate changes at `ml + r *
    # mldsa_LIG_RATE_STRIDE`, and once into `mldsa_positions_total` (mldsa_LIG_POS_TOTAL). Every other LIG_*
    # table is read at the size's first-rate row `ml`, which `opening_placeholders` checks
    # does not vary by rate. Only the executed arm pops the opening's hint streams.
    # The opening's scalars (round tables, level roots, high parts, OUT_OF_DOMAIN values,
    # nonces, the final lane, the closing rounds) ride the SHARED stream, walked on in
    # protocol order. A Merkle root is its two F128 scalars, exactly the root's two cells.
    #
    # Returns the closing claim, the point in witness order (and 1 + it), the glued
    # claims' weights at it, and the final lane's low part at the closing point.
    n_levels = mldsa_LIG_N_LEVELS[m_idx]
    last = mldsa_LIG_YR_LEVEL[m_idx]  # the final level, n_levels - 1
    yr_log = mldsa_LIG_YR_LOG_LEN[m_idx]
    yr_len = mldsa_LIG_YR_LEN[m_idx]
    n_folds = mldsa_LIG_TOTAL_FOLDS[m_idx]
    # The final lane, its low part then its high part, read from the stream.
    final_msg = HeapBuf(GEN ** (yr_len + mldsa_LIG_FOLDS[m_idx * mldsa_LIG_MAX_LEVELS + last]))
    # Each cap root is checked against its transcript-bound level root.
    level_roots = HeapBuf(GEN ** (2 * n_levels))
    level_roots[GEN ** 0] = commit_root_0
    level_roots[GEN ** 1] = commit_root_1
    # The alphas in round order, the point's fold coordinates, and each round's
    # alpha, beta for the row folds.
    fold_challenges = HeapBuf(GEN ** n_folds)
    round_coefs = HeapBuf(GEN ** (2 * n_folds))
    # Per non-final level: its glued query batch's scalar lam^2 times lam^n (the inverse
    # chains' correction), 1/lam, and its OUT_OF_DOMAIN claim's point and scalar lam, at row lvl + 1.
    level_scales = HeapBuf(GEN ** n_levels)
    level_lam_invs = HeapBuf(GEN ** n_levels)
    level_hs = HeapBuf(GEN ** (n_levels * 2 ** HIGH_BITS_CAP))  # each high part, normalizers in
    out_of_domain_z = HeapBuf(GEN ** (n_levels * mldsa_LIG_LOG_MSG_COLS_CAP))
    out_of_domain_scalars = HeapBuf(GEN ** n_levels)
    # A level's query positions, as many as its rate squeezes, start at mldsa_LIG_POS_OFF.
    # Read from a table, not a `match`: no branch before a `HeapBuf`.
    pos_totals = HeapBuf(mldsa_LIG_N_RATES)
    for r in unroll(0, mldsa_LIG_N_RATES):
        pos_totals[GEN ** r] = mldsa_positions_total(m_idx, r)
    pos_total = pos_totals[rate_sel]
    query_positions = HeapBuf(pos_total)
    query_win_ptrs = HeapBuf(pos_total)
    claim = target
    rates = StackBuf(4 * mldsa_LIG_MAX_LEVELS)  # each level's `mldsa_level_rate`
    for lvl in unroll(0, n_levels):
        ml = m_idx * mldsa_LIG_MAX_LEVELS + lvl
        folds = mldsa_LIG_FOLDS[ml]
        mu = mldsa_LIG_LOG_MSG_COLS[ml]
        folds_off = mldsa_LIG_FOLDS_OFF[ml]
        vanish = mu * (mu + 1) // 2
        rate0, rate1, rate2, rate3 = mldsa_level_rate(ml, 0)
        rates[4 * lvl] = rate0
        rates[4 * lvl + 1] = rate1
        rates[4 * lvl + 2] = rate2
        rates[4 * lvl + 3] = rate3
        squeezes_g = rates[4 * lvl + 1]
        level_pos = query_positions * rates[4 * lvl]
        level_wins = query_win_ptrs * rates[4 * lvl]
        for j in unroll(0, folds):
            fs0, fs1, fs2, fs3, fs4, cursor, claim = mldsa_opening_round(fs0, fs1, fs2, fs3, fs4, cursor, claim, tabs, fold_challenges * GEN ** (folds_off + j), round_coefs * GEN ** (2 * (folds_off + j)))
        if const(lvl == last):
            word0, pow0, fs0, fs1, fs2, fs3, fs4, cursor = mldsa_opening_message(fs0, fs1, fs2, fs3, fs4, cursor, final_msg, const(yr_len + folds), 1)
        else:
            # The next level's root and this level's high part, then the OUT_OF_DOMAIN nonce,
            # whose permutation draws the OUT_OF_DOMAIN point's first coordinate, then its value
            # and the query nonce.
            sent = HeapBuf(GEN ** (2 + folds))
            z_first, pow_out_of_domain, fs0, fs1, fs2, fs3, fs4, cursor = mldsa_opening_message(fs0, fs1, fs2, fs3, fs4, cursor, sent, 2 + folds, 1)
            inner_grind_check(pow_out_of_domain, tabs, mldsa_OUT_OF_DOMAIN_GRIND_BITS)
            level_roots[GEN ** (2 * lvl + 2)] = sent[GEN ** 0]
            level_roots[GEN ** (2 * lvl + 3)] = sent[GEN ** 1]
            out_of_domain_row = out_of_domain_z * GEN ** ((lvl + 1) * mldsa_LIG_LOG_MSG_COLS_CAP)
            fs0, fs1, fs2, fs3, fs4 = inner_squeeze_point_from(fs0, fs1, fs2, fs3, fs4, z_first, out_of_domain_row, mu)
            sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
            rate = StackBuf(8)
            out_of_domain_y, cursor = inner_fs_next(rate, 0, cursor)
            sp = mldsa_fs_absorb_nonce(sp, rate, 1, cursor[GEN ** 0])
            cursor = cursor * GEN
            word0 = sp[0]
            pow0 = sp[1]
            fs0 = sp[8]
            fs1 = sp[9]
            fs2 = sp[10]
            fs3 = sp[11]
            fs4 = sp[12]
        # The nonce, a raw transport word, is bound by its DS_POW_NONCE absorb above;
        # its permutation draws the first query word, word0.
        inner_grind_check(pow0, tabs, mldsa_QUERY_GRIND_BITS)
        fs0, fs1, fs2, fs3, fs4 = inner_level_positions(word0, fs0, fs1, fs2, fs3, fs4, level_pos, level_wins, tabs, squeezes_g, mldsa_LIG_TREE_DEPTH[ml + 0 * mldsa_LIG_RATE_STRIDE], mldsa_LIG_CAP_DEPTH[ml + 0 * mldsa_LIG_RATE_STRIDE])
        if const(lvl != last):
            # The level's batching challenge, the query message's last inner_squeeze.
            sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
            no_rate = StackBuf(8)
            sp, lam = inner_squeeze(sp, no_rate, 0)
            lam_inv = 1 / (lam + inner_is_zero(lam))  # any value at lam = 0, which scales every use
            fs0 = sp[8]
            fs1 = sp[9]
            fs2 = sp[10]
            fs3 = sp[11]
            fs4 = sp[12]
        else:
            lam = 0
            lam_inv = 0
        # The sent coefficients scaled by the What_i normalizers of their basis
        # elements, so a query evaluates them at the unnormalized W_i(x): at the final
        # level the whole lane, its high part X_(2^mu + j) = What_mu X_j; deeper, the
        # high part alone, What_mu folded in, for the residual pass.
        if const(lvl == last):
            n_hs = const(yr_len + folds)
            hs_bits = const(yr_log + 1)
            hs = HeapBuf(GEN ** n_hs)
            for c in unroll(0, n_hs):
                sc = 1
                for i in unroll(0, hs_bits):
                    if const((c // 2 ** i) % 2 == 1):
                        sc = sc * mldsa_VANISH_INVS_BY_COLS[vanish + i]
                hs[GEN ** c] = final_msg[GEN ** c] * sc
        else:
            n_hs = 0  # the queries take no high part here
            hs_bits = 0
            hs = level_hs * GEN ** (lvl * 2 ** HIGH_BITS_CAP)
            for c in unroll(0, folds):
                sc = mldsa_VANISH_INVS_BY_COLS[vanish + mu]
                for i in unroll(0, mldsa_LIG_HIGH_BITS[ml]):
                    if const((c // 2 ** i) % 2 == 1):
                        sc = sc * mldsa_VANISH_INVS_BY_COLS[vanish + i]
                hs[GEN ** c] = sent[GEN ** (2 + c)] * sc
        fin = (lvl + 1) // (last + 1)  # 1 at the final level, whose queries are checks
        root_0, root_1, batched, lam_pow = mldsa_level_queries(lam, lam_inv, round_coefs * GEN ** (2 * folds_off), hs, level_pos, level_wins, mldsa_LIG_QUERIES[ml + 0 * mldsa_LIG_RATE_STRIDE], 1 // (lvl + 1), folds, mldsa_LIG_LEAF_CELLS[ml], mldsa_LIG_TREE_DEPTH[ml + 0 * mldsa_LIG_RATE_STRIDE], mldsa_LIG_CAP_DEPTH[ml + 0 * mldsa_LIG_RATE_STRIDE], mu * fin, n_hs, hs_bits, fin)
        level_roots[GEN ** (2 * lvl)] = root_0
        level_roots[GEN ** (2 * lvl + 1)] = root_1
        if const(lvl != last):
            # The OUT_OF_DOMAIN claim takes lam, the query batch lam^2 times its own powers of
            # lam. A query's value is its fold plus the high part's share, which enters
            # the claim linearly: the residual pass adds it, scaled by every alpha and
            # tail challenge drawn after this level, the claim's factor from here on.
            out_of_domain_scalars[GEN ** (lvl + 1)] = lam
            claim = claim + lam * out_of_domain_y
            scale = lam * lam * lam_pow
            claim = claim + scale * batched
            level_scales[GEN ** lvl] = scale
            level_lam_invs[GEN ** lvl] = lam_inv
    # ---- the closing sumcheck over the final lane's low part ----
    tail_challenges = HeapBuf(GEN ** mldsa_YR_LOG_CAP)
    for j in unroll(0, yr_log):
        fs0, fs1, fs2, fs3, fs4, cursor, claim, tail_c = mldsa_opening_tail_round(fs0, fs1, fs2, fs3, fs4, cursor, claim, tabs)
        tail_challenges[GEN ** j] = tail_c
    for j in unroll(yr_log, mldsa_YR_LOG_CAP):
        tail_challenges[GEN ** j] = 0
    yr_at_tail = mldsa_fold_final_msg(final_msg, tail_challenges, yr_log)
    # ---- the same point, indexed by committed-witness coordinate ----
    # The alphas bind coordinates in ROUND order, and level 0's are the lane fold,
    # binding the witness's TOP k coordinates: lane l of the commitment is the stack
    # block q[l * 2^(mu-k) ...], which is what makes the witness's zero padding whole
    # lanes for the committer to leave out of the encode. Every transparent weight
    # downstream is written in witness coordinates, so rotate the point left by those
    # k rounds here, while the level shape is still compile-time. Padding is zero so
    # shared prefix chains may compute unused entries above m without reading
    # uninitialized cells.
    lane_folds = mldsa_LIG_FOLDS[m_idx * mldsa_LIG_MAX_LEVELS]
    fold_head = n_folds - lane_folds
    # point1 = 1 + point, the form every eq factor reads.
    point = HeapBuf(SIZE_BITS + mldsa_QKECCAK_SLOT_LOG)
    point1 = HeapBuf(SIZE_BITS + mldsa_QKECCAK_SLOT_LOG)
    for j in unroll(0, fold_head):
        point[GEN ** j] = fold_challenges[GEN ** (lane_folds + j)]
        point1[GEN ** j] = 1 + fold_challenges[GEN ** (lane_folds + j)]
    for j in unroll(0, yr_log):
        point[GEN ** (fold_head + j)] = tail_challenges[GEN ** j]
        point1[GEN ** (fold_head + j)] = 1 + tail_challenges[GEN ** j]
    for j in unroll(0, lane_folds):
        point[GEN ** (fold_head + yr_log + j)] = fold_challenges[GEN ** j]
        point1[GEN ** (fold_head + yr_log + j)] = 1 + fold_challenges[GEN ** j]
    for j in unroll(n_folds + yr_log, SIZE_BITS + mldsa_QKECCAK_SLOT_LOG):
        point[GEN ** j] = 0
        point1[GEN ** j] = 1
    # ---- each non-final level's glued query batch, at the terminal point ----
    # Every query of a level runs the SAME product shape over its message-column
    # coordinates, the column weight prod_t (1 + c_t (1 + What_t(x))); only the
    # novel-basis chain (the query position's subspace-vanishing walk) differs. Since
    #     1 + c_t * (1 + chain_t * inv_t) == (1 + c_t) + (c_t * inv_t) * chain_t
    # a coordinate's two coefficients depend on the challenge and the baked
    # vanishing inverse alone, so they hoist out of the query loop (one row a level,
    # alphas then tail coords). Factoring b_t = c_t * inv_t out of every coordinate
    # leaves (a_t / b_t) + chain_t per query, so a query is one add and one multiply
    # a coordinate, and the level's product of the b_t scales its sum once.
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
        # On a level with a zero challenge every division takes 1, and the scale, from the
        # true coef_b, is zero: mldsa_weighted_level_residual sums that level.
        zero = inner_is_zero(after)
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
    # Per level: the glued weights' sum, then the claim's correction.
    inner_chain = HeapBuf(GEN ** (2 * n_levels))
    inner_chain[GEN ** 0] = 0
    inner_chain[GEN ** 1] = claim
    for lvl in unroll(0, last):
        ml = m_idx * mldsa_LIG_MAX_LEVELS + lvl
        # level_scales carries the lam^(n + 2) that the chains' 1/lam steps leave out.
        level_pos = query_positions * rates[4 * lvl]
        h, h_high = mldsa_level_residual(level_pos, basis_d * GEN ** (lvl * mldsa_LIG_LOG_MSG_COLS_CAP), level_hs * GEN ** (lvl * 2 ** HIGH_BITS_CAP), level_lam_invs[GEN ** lvl], rates[4 * lvl + 2], rates[4 * lvl + 3], mldsa_LIG_LOG_MSG_COLS[ml], mldsa_LIG_FOLDS[ml], mldsa_LIG_HIGH_BITS[ml])
        # accumulate lam^(n+2) * prod_t b_t * (the level's residual chain), or on a level with
        # a zero challenge its slow sum, into the total, and lam^(n+2) * (the challenges after
        # the level) * (its high chain) into the claim
        zero = inner_is_zero(level_after[GEN ** lvl])
        slow = mldsa_weighted_level_residual(level_pos, fold_challenges * GEN ** mldsa_LIG_RESIDUAL_FOLD_OFF[ml], tail_challenges, out_of_domain_scalars[GEN ** (lvl + 1)], zero, mldsa_LIG_QUERIES[ml + 0 * mldsa_LIG_RATE_STRIDE], mldsa_LIG_RESIDUAL_PREFIX_LEN[ml], yr_log, mldsa_LIG_LOG_MSG_COLS[ml] * (mldsa_LIG_LOG_MSG_COLS[ml] + 1) // 2)
        acc = inner_chain * GEN ** (2 * lvl)
        acc[GEN ** 2] = acc[GEN ** 0] + level_scale[GEN ** lvl] * h + slow
        acc[GEN ** 3] = acc[GEN ** 1] + level_scales[GEN ** lvl] * level_after[GEN ** lvl] * h_high
    # The OUT_OF_DOMAIN claims' eq weights at the same terminal point, each glued with its level's
    # lam.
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

def mldsa_keccak_layer(fs0, fs1, fs2, fs3, fs4, p0, p1, cursor, y_g, step_g, rem_g, claim, out, iota, tabs, stream, first: Const):
    # One layer (verifier::keccak::verify_layer): the claim on the states after
    # a round becomes one on the states before it. A claim's position weights are
    # never written out: they are the transpose of the linear layer applied to a
    # lane table times the eq table of six slice coordinates, which is all the
    # record keeps, and what `inner_keccak_form` evaluates them from.
    # The first layer starts with the committed outputs' value waiting in the sponge, its
    # two rate cells p0 and p1.
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    rate = StackBuf(8)
    if first == 1:
        rate[0] = p0
        rate[1] = p1
    # Each product coefficient's reader, a straight line of sums over the instance weights.
    readers = StackBuf(inner_KECCAK_PROJ_CELLS)
    for i in unroll(0, inner_KECCAK_PACK):
        readers[i] = claim[GEN ** (KC_MU + i)]
    for t in unroll(0, len(inner_KECCAK_PROJ_A)):
        readers[inner_KECCAK_PACK + t] = readers[inner_KECCAK_PROJ_A[t]] + readers[inner_KECCAK_PROJ_B[t]]
    # The product polynomial carries the claim.
    product = StackBuf(inner_KECCAK_PROD_BITS)
    projected = 0
    for pos in unroll(first, first + inner_KECCAK_PROD_BITS):
        # inner_fs_next, the word read straight into its cell, k = pos - first.
        product[pos - first] = cursor[GEN ** (pos - first)]
        coefficient = product[pos - first]
        if pos % 4 == 0:
            if pos != 0:
                sp = inner_fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        inner_fs_pack(rate, pos % 4, coefficient, DS_OBSERVE)
        projected += readers[inner_KECCAK_PROJ_OUT[pos - first]] * coefficient
    cursor = cursor * GEN ** inner_KECCAK_PROD_BITS
    assert projected + iota * claim[GEN ** KC_KAPPA] == claim[GEN ** KC_VALUE]
    # At a random point a pack is one field element, after a grind: the polynomial has
    # degree inner_KECCAK_PROD_BITS - 1.
    sp, s, cursor = mldsa_fs_grind_squeeze(sp, rate, (first + inner_KECCAK_PROD_BITS + 3) % 4 + 1, cursor, tabs, inner_KECCAK_S_GRIND_BITS)
    # mu[i] = emb_i(s), each embedding a product of small irreducible factors.
    s_powers = StackBuf(inner_KECCAK_FAC_DEG)
    s_powers[0] = 1
    s_powers[1] = s
    for b in unroll(2, inner_KECCAK_FAC_DEG):
        s_powers[b] = s_powers[b - 1] * s
    factors = StackBuf(inner_KECCAK_EMB_CELLS)
    for f in unroll(0, inner_KECCAK_FAC_N):
        acc = 0
        for t in unroll(inner_KECCAK_FAC_START[f], inner_KECCAK_FAC_START[f + 1]):
            acc += s_powers[inner_KECCAK_FAC_IDX[t]]
        factors[f] = acc
    for t in unroll(0, len(inner_KECCAK_EMB_A)):
        factors[inner_KECCAK_FAC_N + t] = factors[inner_KECCAK_EMB_A[t]] * factors[inner_KECCAK_EMB_B[t]]
    kappa = 0  # the sum of the weights
    for i in unroll(0, inner_KECCAK_PACK):
        out[GEN ** (KC_MU + i)] = factors[inner_KECCAK_EMB_OUT[i]]
        kappa += factors[inner_KECCAK_EMB_OUT[i]]
    out[GEN ** KC_KAPPA] = kappa
    value = product[inner_KECCAK_PROD_BITS - 1]
    for k in unroll(1, inner_KECCAK_PROD_BITS):
        value = value * s + product[inner_KECCAK_PROD_BITS - 1 - k]
    # The pack and the segment, a runtime number of rounds: KR_STEP step_g, KR_STEP a
    # loop step, then rem_g, one a loop step (a loop rather than an unrolled arm per remainder,
    # whose shared frame would grow every layer's).
    prev_point = claim[GEN ** KC_POINT]
    point = HeapBuf(y_g)
    rounds = HeapBuf(KR_SLOTS * KR_CAP)
    inner_fs_store(rounds, KR_FS, KR_CAP, sp)
    rounds[GEN ** (KR_CURSOR * KR_CAP)] = cursor
    rounds[GEN ** (KR_CLAIM * KR_CAP)] = value
    for xs in mul_range(1, step_g):
        rd = rounds * xs
        pp = prev_point * xs ** KR_STEP
        pt = point * xs ** KR_STEP
        round_sp = fs_load(rd, KR_FS, KR_CAP)
        cur_i = rd[GEN ** (KR_CURSOR * KR_CAP)]
        run = rd[GEN ** (KR_CLAIM * KR_CAP)]
        for q in unroll(0, KR_STEP):
            # q has degree two with the eq factor pulled out, and the prover sends its
            # coefficients linear_term and quadratic_term (g_1, g_2), constant_term being fixed by the claim. With r the
            # round's coordinate and c its challenge, q(c) = claim + (r + c) linear_term +
            # (r + c^2) quadratic_term, which is the next normalized claim. The round grinds for
            # degree three, the eq factor included.
            r_eq = pp[GEN ** q]
            rate = StackBuf(8)
            g_1, cur_i = inner_fs_next(rate, 0, cur_i)
            g_2, cur_i = inner_fs_next(rate, 1, cur_i)
            round_sp, challenge, cur_i = mldsa_fs_grind_squeeze(round_sp, rate, 2, cur_i, tabs, mldsa_ROUND3_GRIND_BITS)
            pt[GEN ** q] = challenge
            gap = r_eq + challenge
            run = run + gap * g_1 + (r_eq + challenge * challenge) * g_2
        nxt = rd * GEN
        inner_fs_store(nxt, KR_FS, KR_CAP, round_sp)
        nxt[GEN ** (KR_CURSOR * KR_CAP)] = cur_i
        nxt[GEN ** (KR_CLAIM * KR_CAP)] = run
    rem_rounds = rounds * step_g
    rem_prev = prev_point * step_g ** KR_STEP
    rem_point = point * step_g ** KR_STEP
    for x1 in mul_range(1, rem_g):
        rd = rem_rounds * x1
        r_eq = rem_prev[x1]
        round_sp = fs_load(rd, KR_FS, KR_CAP)
        cur_i = rd[GEN ** (KR_CURSOR * KR_CAP)]
        rate = StackBuf(8)
        g_1, cur_i = inner_fs_next(rate, 0, cur_i)
        g_2, cur_i = inner_fs_next(rate, 1, cur_i)
        round_sp, challenge, cur_i = mldsa_fs_grind_squeeze(round_sp, rate, 2, cur_i, tabs, mldsa_ROUND3_GRIND_BITS)
        rem_point[x1] = challenge
        gap = r_eq + challenge
        nxt = rd * GEN
        inner_fs_store(nxt, KR_FS, KR_CAP, round_sp)
        nxt[GEN ** (KR_CURSOR * KR_CAP)] = cur_i
        nxt[GEN ** (KR_CLAIM * KR_CAP)] = rd[GEN ** (KR_CLAIM * KR_CAP)] + gap * g_1 + (r_eq + challenge * challenge) * g_2
    last = rem_rounds * rem_g
    sp = fs_load(last, KR_FS, KR_CAP)
    cursor = last[GEN ** (KR_CURSOR * KR_CAP)]
    value = last[GEN ** (KR_CLAIM * KR_CAP)]
    # The bit position: degree three, the weights being one more multilinear factor.
    local = HeapBuf(KECCAK_LOCAL_BITS)
    for i in unroll(0, KECCAK_LOCAL_BITS):
        rate = StackBuf(8)
        constant_term, cursor = inner_fs_next(rate, 0, cursor)
        quadratic_term, cursor = inner_fs_next(rate, 1, cursor)
        cubic_term, cursor = inner_fs_next(rate, 2, cursor)
        sp, challenge, cursor = mldsa_fs_grind_squeeze(sp, rate, 3, cursor, tabs, mldsa_ROUND3_GRIND_BITS)
        local[GEN ** i] = challenge
        # linear_term = value + quadratic_term + cubic_term, so h(c) = constant_term + c (value + (1 + c) (quadratic_term + (1 + c) cubic_term)).
        challenge1 = 1 + challenge
        value = constant_term + challenge * (value + challenge1 * (quadratic_term + challenge1 * cubic_term))
    rate = StackBuf(8)
    t0, cursor = inner_fs_next(rate, 0, cursor)
    t1, cursor = inner_fs_next(rate, 1, cursor)
    t2, cursor = inner_fs_next(rate, 2, cursor)
    # The claim's weights at the local point.
    f_lanes = StackBuf(2 ** (KECCAK_LANE_BITS + 1) - 2)
    eqtree_frame(local * GEN ** KECCAK_Z_BITS, f_lanes, KECCAK_LANE_BITS, KECCAK_LANES)
    prev_lanes = claim[GEN ** KC_LANES]
    weight_at_local = StackBuf(1)
    if first == 1:
        # The first claim weighs a lane table times the bits of a word, x^z.
        lanes_eq = 0
        for lane in unroll(0, KECCAK_LANES):
            lanes_eq += f_lanes[LANE_OFF + lane] * prev_lanes[GEN ** lane]
        for t in unroll(0, KECCAK_Z_BITS):
            lanes_eq *= 1 + local[GEN ** t] * (1 + GEN ** (2 ** t))
        weight_at_local[0] = lanes_eq
    else:
        shifts = StackBuf(64)
        inner_keccak_shifts_eq(claim[GEN ** KC_LOCAL], local, shifts)
        weight_at_local[0] = inner_keccak_form(prev_lanes, shifts, f_lanes, LANE_OFF)
    assert weight_at_local[0] * (kappa * t0 + (kappa + t1) * t2) == value
    # t[k] = sum_j eq[j] T[j + k]: one claim on the state before chi, quadratic in beta.
    sp, beta, cursor = mldsa_fs_grind_squeeze(sp, rate, 3, cursor, tabs, inner_KECCAK_BETA_GRIND_BITS)
    out[GEN ** KC_VALUE] = t0 + beta * (t1 + beta * t2)
    out[GEN ** KC_POINT] = point
    out[GEN ** KC_LOCAL] = local
    lanes = HeapBuf(KECCAK_LANES)
    for y in unroll(0, 5):
        for x in unroll(0, 5):
            lanes[GEN ** (x + 5 * y)] = f_lanes[LANE_OFF + x + 5 * y] + beta * (f_lanes[LANE_OFF + (x + 4) % 5 + 5 * y] + beta * f_lanes[LANE_OFF + (x + 3) % 5 + 5 * y])
    out[GEN ** KC_LANES] = lanes
    # The next layer's iota term: for every i, the new claim's weight on slice 2^i - 1
    # of lane 0, through the linear layer's transpose, from its lane and slice weights.
    # The slice weights are an eq tree on the low five coordinates, times the top
    # one's factor where a weight is read.
    slices = StackBuf(2 ** KECCAK_Z_BITS - 2)
    eqtree_frame(local, slices, KECCAK_Z_BITS - 1, 2 ** (KECCAK_Z_BITS - 1))
    top = local[GEN ** (KECCAK_Z_BITS - 1)]
    top1 = 1 + top
    flips = HeapBuf(KECCAK_IOTA_BITS)
    for i in unroll(0, KECCAK_IOTA_BITS):
        flipped = lanes[GEN ** inner_KECCAK_PI[0]] * slice_weight(slices, top, top1, (2 ** i - 1 + inner_KECCAK_RHO[0]) % 64)
        for y in unroll(0, 5):
            flipped += lanes[GEN ** inner_KECCAK_PI[1 + 5 * y]] * slice_weight(slices, top, top1, (2 ** i - 1 + inner_KECCAK_RHO[1 + 5 * y]) % 64)
            flipped += lanes[GEN ** inner_KECCAK_PI[4 + 5 * y]] * slice_weight(slices, top, top1, (2 ** i + inner_KECCAK_RHO[4 + 5 * y]) % 64)
        flips[GEN ** i] = flipped
    out[GEN ** KC_FLIPS] = flips
    return sp[8], sp[9], sp[10], sp[11], sp[12], cursor

def mldsa_keccak_plain_rounds(fs0, fs1, fs2, fs3, fs4, p0, p1, cursor, value, point, tabs, n: Const, k0: Const):
    # n rounds of a degree-2 sumcheck with no equality factor, each grinding for its
    # degree. With k0 = 1 one scalar already waits in the sponge, rate cells p0 and p1,
    # and the first round's words join it.
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    for i in unroll(0, n):
        rate = StackBuf(8)
        if i == 0:
            if k0 == 1:
                rate[0] = p0
                rate[1] = p1
                c0, cursor = inner_fs_next(rate, 1, cursor)
                quadratic_term, cursor = inner_fs_next(rate, 2, cursor)
                sp, challenge, cursor = mldsa_fs_grind_squeeze(sp, rate, 3, cursor, tabs, mldsa_ROUND2_GRIND_BITS)
            else:
                c0, cursor = inner_fs_next(rate, 0, cursor)
                quadratic_term, cursor = inner_fs_next(rate, 1, cursor)
                sp, challenge, cursor = mldsa_fs_grind_squeeze(sp, rate, 2, cursor, tabs, mldsa_ROUND2_GRIND_BITS)
        else:
            c0, cursor = inner_fs_next(rate, 0, cursor)
            quadratic_term, cursor = inner_fs_next(rate, 1, cursor)
            sp, challenge, cursor = mldsa_fs_grind_squeeze(sp, rate, 2, cursor, tabs, mldsa_ROUND2_GRIND_BITS)
        gkr = value + quadratic_term
        point[GEN ** i] = challenge
        value = c0 + challenge * (gkr + challenge * quadratic_term)
    return sp[8], sp[9], sp[10], sp[11], sp[12], cursor, value

@inline
def mldsa_keccak_slot_lanes(slot, segment_point, out, first: Const, count: Const):
    # The weight an opening's slot point puts on each lane, into the frame cells
    # out[0..25): the states it speaks of start at `first`, one per segment, for the
    # first `count` segments.
    slot_weights = StackBuf(2 ** (mldsa_QKECCAK_SLOT_LOG + 1) - 2)
    eqtree_frame(slot, slot_weights, mldsa_QKECCAK_SLOT_LOG, KECCAK_LANES * inner_KECCAK_SEGMENTS)
    seg_weights = StackBuf(2 ** (inner_KECCAK_SEG_LOG + 1) - 2)
    eqtree_frame(segment_point, seg_weights, inner_KECCAK_SEG_LOG, 2 ** inner_KECCAK_SEG_LOG)
    for lane in unroll(0, KECCAK_LANES):
        lane_acc = 0
        for m in unroll(0, count):
            lane_acc += seg_weights[2 ** inner_KECCAK_SEG_LOG - 2 + m] * slot_weights[2 ** mldsa_QKECCAK_SLOT_LOG - 2 + KECCAK_LANES * (first + m) + lane]
        out[lane] = lane_acc
    return

def mldsa_verify_keccak(fs0, fs1, fs2, fs3, fs4, cursor, tau_g, chi, output_lanes, z_vals, slices, tabs, stream):
    # This leaf resumes the inner transcript and opens the committed segment output.
    # inner_KECCAK_DEPTH layers down to the committed inputs, every segment at once. The
    # last segment's output is the permutation's: the table's claims on its output
    # lanes, `output_lanes`, at the table's point chi[..tau], give that part of the
    # claim, and the prover sends the committed outputs' part. It leaves two
    # openings of q_keccak, at the two points written to `z_vals` (tau +
    # mldsa_QKECCAK_SLOT_LOG coordinates each, mldsa_QKECCAK_VARS_CAP apart): the committed
    # outputs as words at the first, returned, and the 64 `slices` at the second.
    # tau >= FLOORS[TABLE_KECCAK] is certified, so the pack count is a real count.
    # The ring-switching map's challenges are drawn after it, by the caller, under
    # the batch grind.
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    no_rate = StackBuf(8)
    pack_g = tau_g * inner_INV_GEN ** KECCAK_PACK_LOG
    y_g = pack_g * GEN ** inner_KECCAK_SEG_LOG
    # A layer runs y = log(y_g) rounds KR_STEP at a time: y_g = step_g^KR_STEP rem_g,
    # from y's bits, bound boolean and tied back (y = tau - 3 < 2^5 as tau < COUNT_BITS).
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
    out_point = z_vals
    in_point = z_vals * GEN ** mldsa_QKECCAK_VARS_CAP
    for i in unroll(0, KECCAK_PACK_LOG):
        out_point[GEN ** i] = chi[GEN ** i]
    # The claim's point: chi's pack coordinates, then a fresh segment.
    point = HeapBuf(y_g)
    chi_pack = chi * GEN ** KECCAK_PACK_LOG
    for xt in mul_range(1, pack_g):
        point[xt] = chi_pack[xt]
    # One message, the segment then the lane, after its grind: the first claim is
    # multilinear in them.
    segment = point * pack_g
    incoming = StackBuf(8)
    inner_fs_pack(incoming, 0, output_lanes[GEN ** 24], DS_OBSERVE)
    sp, r, cursor = mldsa_fs_grind_squeeze(sp, incoming, 1, cursor, tabs, inner_KECCAK_SEG_GRIND_BITS)
    segment[GEN ** 0] = r
    for i in unroll(1, inner_KECCAK_SEG_LOG):
        sp, r = inner_squeeze(sp, no_rate, 0)
        segment[GEN ** i] = r
    r_lane = HeapBuf(KECCAK_LANE_BITS)
    for i in unroll(0, KECCAK_LANE_BITS):
        sp, r = inner_squeeze(sp, no_rate, 0)
        r_lane[GEN ** i] = r
    # The committed outputs' value waits in the sponge until the first layer's words.
    value_rate = StackBuf(8)
    value, cursor = inner_fs_next(value_rate, 0, cursor)
    fs0 = sp[8]
    fs1 = sp[9]
    fs2 = sp[10]
    fs3 = sp[11]
    fs4 = sp[12]
    # The first claim combines the output lanes as words: instance weights
    # eq(chi_low), position weights eq(r_lane) on the lane times x^z on the bit.
    claims = HeapBuf((inner_KECCAK_DEPTH + 1) * inner_KC_SIZE)
    claims[GEN ** KC_KAPPA] = 1
    claims[GEN ** KC_POINT] = point
    mu_tree = HeapBuf(2 ** (KECCAK_PACK_LOG + 1) - 2)
    mldsa_eqtree(out_point, mu_tree, KECCAK_PACK_LOG)
    for i in unroll(0, inner_KECCAK_PACK):
        claims[GEN ** (KC_MU + i)] = mu_tree[GEN ** (2 ** KECCAK_PACK_LOG - 2 + i)]
    lane_tree = HeapBuf(2 ** (KECCAK_LANE_BITS + 1) - 2)
    mldsa_eqtree(r_lane, lane_tree, KECCAK_LANE_BITS)
    first_lanes = lane_tree * GEN ** (2 ** KECCAK_LANE_BITS - 2)
    claims[GEN ** KC_LANES] = first_lanes
    # `value` is the committed outputs' part; the last segment's is the table's.
    segment_tree = HeapBuf(2 ** (inner_KECCAK_SEG_LOG + 1) - 2)
    mldsa_eqtree(segment, segment_tree, inner_KECCAK_SEG_LOG)
    output = 0
    for lane in unroll(0, KECCAK_LANES):
        output += first_lanes[GEN ** lane] * output_lanes[GEN ** lane]
    claims[GEN ** KC_VALUE] = value + segment_tree[GEN ** (2 ** inner_KECCAK_SEG_LOG - 2 + inner_KECCAK_SEGMENTS - 1)] * output
    for step in unroll(0, inner_KECCAK_DEPTH):
        claim = claims * GEN ** (step * inner_KC_SIZE)
        # iota flips known positions of lane 0, per segment a different round's.
        claim_point = claim[GEN ** KC_POINT]
        segment_tree = StackBuf(2 ** (inner_KECCAK_SEG_LOG + 1) - 2)
        eqtree_frame(claim_point * pack_g, segment_tree, inner_KECCAK_SEG_LOG, 2 ** inner_KECCAK_SEG_LOG)
        # The claim's weights where iota can flip, slice 2^i - 1 of lane 0, for the
        # i this step's round constants set: the first claim's are a word's,
        # x^(2^i - 1) on lane 0; a later claim's come from its lane and slice
        # weights through the linear layer's transpose.
        flips = StackBuf(KECCAK_IOTA_BITS)
        for i in unroll(0, KECCAK_IOTA_BITS):
            used = 0
            for t in unroll(inner_KECCAK_IOTA_START[inner_KECCAK_SEGMENTS * step], inner_KECCAK_IOTA_START[inner_KECCAK_SEGMENTS * step + inner_KECCAK_SEGMENTS]):
                if const(inner_KECCAK_IOTA_IDX[t] == i):
                    used = 1
            if const(used == 1):
                if step == 0:
                    flips[i] = first_lanes[GEN ** 0] * GEN ** (2 ** i - 1)
                else:
                    claim_flips = claim[GEN ** KC_FLIPS]
                    flips[i] = claim_flips[GEN ** i]
        iota = 0
        for m in unroll(0, inner_KECCAK_SEGMENTS):
            flipped = 0
            for t in unroll(inner_KECCAK_IOTA_START[inner_KECCAK_SEGMENTS * step + m], inner_KECCAK_IOTA_START[inner_KECCAK_SEGMENTS * step + m + 1]):
                flipped += flips[inner_KECCAK_IOTA_IDX[t]]
            iota += segment_tree[2 ** inner_KECCAK_SEG_LOG - 2 + m] * flipped
        if step == 0:
            fs0, fs1, fs2, fs3, fs4, cursor = mldsa_keccak_layer(fs0, fs1, fs2, fs3, fs4, value_rate[0], value_rate[1], cursor, y_g, step_g, rem_g, claim, claim * GEN ** inner_KC_SIZE, iota, tabs, stream, 1)
        else:
            fs0, fs1, fs2, fs3, fs4, cursor = mldsa_keccak_layer(fs0, fs1, fs2, fs3, fs4, 0, 0, cursor, y_g, step_g, rem_g, claim, claim * GEN ** inner_KC_SIZE, iota, tabs, stream, 0)
    # ---- the outputs, whose instance weights are an eq already ----
    # Their position weights are a word's, so the 64 slices are only needed as
    # the word they add up to: q_keccak itself at the point.
    out_slot = out_point * tau_g
    fs0, fs1, fs2, fs3, fs4, cursor, out_value = mldsa_keccak_plain_rounds(fs0, fs1, fs2, fs3, fs4, 0, 0, cursor, value, out_slot, tabs, mldsa_QKECCAK_SLOT_LOG, 0)
    word_rate = StackBuf(8)
    word, cursor = inner_fs_next(word_rate, 0, cursor)
    out_lanes = StackBuf(KECCAK_LANES)
    mldsa_keccak_slot_lanes(out_slot, point * pack_g, out_lanes, 1, inner_KECCAK_SEGMENTS - 1)
    lanes_sum = 0
    for lane in unroll(0, KECCAK_LANES):
        lanes_sum += out_lanes[lane] * first_lanes[GEN ** lane]
    assert lanes_sum * word == out_value
    out_pack = out_point * GEN ** KECCAK_PACK_LOG
    for xt in mul_range(1, pack_g):
        out_pack[xt] = point[xt]
    # ---- the inputs: the instances of a pack first, then the slot ----
    last = claims * GEN ** (inner_KECCAK_DEPTH * inner_KC_SIZE)
    fs0, fs1, fs2, fs3, fs4, cursor, low_value = mldsa_keccak_plain_rounds(fs0, fs1, fs2, fs3, fs4, word_rate[0], word_rate[1], cursor, last[GEN ** KC_VALUE], in_point, tabs, KECCAK_PACK_LOG, 1)
    low_tree = HeapBuf(2 ** (KECCAK_PACK_LOG + 1) - 2)
    mldsa_eqtree(in_point, low_tree, KECCAK_PACK_LOG)
    mu_at_low = 0
    for i in unroll(0, inner_KECCAK_PACK):
        mu_at_low += low_tree[GEN ** (2 ** KECCAK_PACK_LOG - 2 + i)] * last[GEN ** (KC_MU + i)]
    in_slot = in_point * tau_g
    fs0, fs1, fs2, fs3, fs4, cursor, in_value = mldsa_keccak_plain_rounds(fs0, fs1, fs2, fs3, fs4, 0, 0, cursor, low_value, in_slot, tabs, mldsa_QKECCAK_SLOT_LOG, 0)
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    rate = StackBuf(8)
    for z in unroll(0, BASE_FIELD_BITS):
        if z % 4 == 0:
            if z != 0:
                sp = inner_fs_perm(sp, rate, 4)
                rate = StackBuf(8)
        w, cursor = inner_fs_next(rate, z % 4, cursor)
        slices[GEN ** z] = w
    sp = inner_fs_perm(sp, rate, 4)
    last_point = last[GEN ** KC_POINT]
    in_lanes = StackBuf(KECCAK_LANES)
    mldsa_keccak_slot_lanes(in_slot, last_point * pack_g, in_lanes, 0, inner_KECCAK_SEGMENTS)
    # shifts[r] = sum_z slices[z] eq(a, z + r), a the last layer's slice point:
    # folded a bit at a time for every r at once.
    last_local = last[GEN ** KC_LOCAL]
    level = StackBuf(64)
    for z in unroll(0, BASE_FIELD_BITS):
        level[z] = slices[GEN ** z]
    for t in unroll(0, KECCAK_Z_BITS):
        folded = StackBuf(64)
        inner_fold_shifts(level, folded, last_local[GEN ** t], t)
        level = folded
    shifts = level
    last_lanes = last[GEN ** KC_LANES]
    assert mu_at_low * inner_keccak_form(last_lanes, shifts, in_lanes, 0) == in_value
    in_pack = in_point * GEN ** KECCAK_PACK_LOG
    for xt in mul_range(1, pack_g):
        in_pack[xt] = last_point[xt]
    return sp[8], sp[9], sp[10], sp[11], sp[12], cursor, word

def mldsa_inner_groups(f0, capacity_b, f2, f3, f4, words, end):
    chain = HeapBuf((end * GEN) ** 5)
    chain[1] = f0
    chain[GEN] = capacity_b
    chain[GEN ** 2] = f2
    chain[GEN ** 3] = f3
    chain[GEN ** 4] = f4
    for x in mul_range(1, end):
        rec = chain * x ** 5
        src = words * x ** 4
        cap = fs_load(rec, 0, 1)
        rate = StackBuf(8)
        for j in unroll(0, 4):
            inner_fs_pack(rate, j, src[GEN ** j], DS_OBSERVE)
        sp = inner_fs_perm(cap, rate, 4)
        inner_fs_store(rec, 5, 1, sp)
    last = chain * end ** 5
    return last[1], last[GEN], last[GEN ** 2], last[GEN ** 3], last[GEN ** 4]

def mldsa_inner_draws(f0, capacity_b, f2, f3, f4, words, draws, tabs, end, n: Const, bits: Const, blocks: Const, rem: Const, stride: Const):
    chain = HeapBuf((end * GEN) ** 5)
    chain[1] = f0
    chain[GEN] = capacity_b
    chain[GEN ** 2] = f2
    chain[GEN ** 3] = f3
    chain[GEN ** 4] = f4
    for x in mul_range(1, end):
        rec = chain * x ** 5
        src = words * x ** stride
        if const(blocks == 0):
            cap = fs_load(rec, 0, 1)
        else:
            a, b, c, d, e = mldsa_inner_groups(rec[1], rec[GEN], rec[GEN ** 2], rec[GEN ** 3], rec[GEN ** 4], src, GEN ** blocks)
            cap = fs_cap(a, b, c, d, e)
        rate = StackBuf(8)
        for j in unroll(0, rem):
            inner_fs_pack(rate, j, src[GEN ** (blocks * 4 + j)], DS_OBSERVE)
        sp, val, cur = mldsa_fs_grind_squeeze(cap, rate, rem, src * GEN ** n, tabs, bits)
        draws[x] = val
        inner_fs_store(rec, 5, 1, sp)
    last = chain * end ** 5
    return last[1], last[GEN], last[GEN ** 2], last[GEN ** 3], last[GEN ** 4]

@inline
def inner_pack64x2(a, b):
    assert_in_k(a, b)
    return a + inner_Y_TOWER * b

@inline
def inner_split_limbs(word):
    # Hint the low limb and derive the quotient by Y. Requiring both in K proves
    # `word = lo + Y*hi`, which binds them.
    lo = StackBuf(1)
    hint_f128_limbs(lo, word)
    hi = (word + lo[0]) * inner_Y_INV
    assert_in_k(lo[0], hi)
    return lo[0], hi

def inner_is_zero(word):
    # 1 if the word is zero, else 0: its norm lo^2 + x lo hi + hi^2 is in K and zero only at zero
    # (y^2 + x y + 1 is irreducible over K).
    lo, hi = inner_split_limbs(word)
    z = StackBuf(1)
    if lo * lo + GEN * lo * hi + hi * hi == 0:
        z[0] = 1
    else:
        z[0] = 0
    return z[0]

@inline
def inner_fs_pack(rate, k: Const, x, tag: Const):
    # Scalar x as lanes (constant_term, linear_term, 0, tag) over rate cells 2k and 2k + 1: x itself, then a constant.
    rate[2 * k] = x
    rate[2 * k + 1] = inner_Y_TOWER * tag
    return

@inline
def inner_fs_perm(sp, rate, k: Const):
    # The permutation taking the k waiting scalars: they overwrite the rate, zero past them.
    nxt = StackBuf(inner_KECCAK_STATE)
    if k == 0:
        keccak([0, 0], [0, 0], nxt, cap=sp)
    if k == 1:
        keccak(rate[0:2], [0, 0], nxt, cap=sp)
    if k == 2:
        keccak(rate[0:2], rate[2:4], nxt, cap=sp)
    if k == 3:
        rate[6] = 0
        rate[7] = 0
        keccak(rate[0:2], rate[2:4], nxt, tail=rate[4:8], cap=sp)
    if k == 4:
        keccak(rate[0:2], rate[2:4], nxt, tail=rate[4:8], cap=sp)
    return nxt

@inline
def inner_fs_store(rec, field: Const, stride: Const, sp):
    # Store the capacity of permutation output `sp` as fs_load reads it.
    for j in unroll(0, FS_CELLS):
        rec[GEN ** ((field + j) * stride)] = sp[inner_KECCAK_STATE - FS_CELLS + j]
    return

@inline
def inner_fs_next(rate, k: Const, cursor):
    # Fetch and absorb in one act: the word under `cursor` becomes waiting scalar k
    # (k < 4), and the cursor steps one word on. Reading and absorbing are inseparable,
    # so no proof-stream word can enter the computation unbound: the soundness
    # invariant the whole guest rests on.
    x = cursor[GEN ** 0]
    inner_fs_pack(rate, k, x, DS_OBSERVE)
    return x, cursor * GEN

@inline
def inner_squeeze(sp, rate, k: Const):
    # A challenge: the permutation taking the k waiting scalars, read off its first two
    # lanes. Returns the new sponge and the challenge.
    nxt = inner_fs_perm(sp, rate, k)
    challenge = challenge_from_state(nxt)
    return nxt, challenge

def inner_decode_query_windows(squeezed_word, positions_out, win_ptrs_out, tabs, depth: Const, cap_depth: Const):
    # The squeezed word's bits are advice HERE, in windows: a window of w bits is hinted as g^n, n the integer
    # they spell, range checked below 2^w and read back as n's bit pattern. Each depth-bit group is a query
    # position (little-endian), whose windows are its path bits inner_QW at a time from the bottom, then the cap
    # child bit, then the cap parent index: `opening_query` dispatches on them, and query j's run of windows
    # is at win_ptrs_out[g^j]. The bits above the last position are windows too, and the windows' patterns,
    # shifted to their places, must rebuild the word. A position whose bits cross a 64-bit limb splits there,
    # the polynomial basis shifting a run as a whole only inside one limb.
    per_word = FIELD_BITS // depth
    path = depth - cap_depth
    n_pw = (path + inner_QW - 1) // inner_QW
    n_win = n_pw + 2
    wins = StackBuf(inner_QUERY_WINDOWS_CAP)
    wins_ptr = addr(wins)
    reconstructed = 0
    for j in unroll(0, per_word):
        base = j * depth
        at0 = j * n_win
        # bits of this position below the next limb; at least `depth` when it does not cross one
        cut = 64 - base % 64
        p_lo = 0
        p_hi = 0
        for i in unroll(0, n_win):
            # window i: inner_QW path bits, the last path window's remainder, the cap child bit, the cap index
            if const(i + 2 == n_win):
                off = path
                width = 1
            elif const(i + 1 == n_win):
                off = path + 1
                width = cap_depth - 1
            elif const(i + 3 == n_win):
                off = inner_QW * i
                width = path - inner_QW * i
            else:
                off = inner_QW * i
                width = inner_QW
            if const((off + width) // (cut + 1) == 0):
                p_lo += query_window(squeezed_word, wins, tabs, at0 + i, base + off, width) * inner_COORD_BASIS[off]
            elif const(off // cut == 0):
                parts = StackBuf(4)
                query_window_split(squeezed_word, wins, tabs, parts, at0 + i, base + off, width, cut - off)
                p_lo += parts[0] * inner_COORD_BASIS[off]
                p_hi += parts[1]
            else:
                p_hi += query_window(squeezed_word, wins, tabs, at0 + i, base + off, width) * inner_COORD_BASIS[off - cut]
        if const(cut // depth == 0):
            positions_out[GEN ** j] = p_lo + inner_COORD_BASIS[cut] * p_hi
            reconstructed += inner_COORD_BASIS[base] * p_lo + inner_COORD_BASIS[base + cut] * p_hi
        else:
            positions_out[GEN ** j] = p_lo
            reconstructed += inner_COORD_BASIS[base] * p_lo
        win_ptrs_out[GEN ** j] = wins_ptr * GEN ** at0
    # The bits above the last position, in windows of at most 7: max(4, their count) cells, a
    # literal size for each count a tree height below 64 gives.
    if const((FIELD_BITS - per_word * depth + 6) // 7 // 5 == 0):
        rest = StackBuf(4)
    elif const((FIELD_BITS - per_word * depth + 6) // 7 == 5):
        rest = StackBuf(5)
    else:
        rest = StackBuf(6)
    for i in unroll(0, (FIELD_BITS - per_word * depth + 6) // 7):
        start = per_word * depth + 7 * i
        if const((start + 7) // (FIELD_BITS + 1) == 0):
            width = 7
        else:
            width = FIELD_BITS - start
        reconstructed += query_window(squeezed_word, rest, tabs, i, start, width) * inner_COORD_BASIS[start]
    assert reconstructed == squeezed_word
    return

@inline
def inner_grind_check(word, tabs, nbits: Const):
    # The permutation that absorbs a grinding nonce must leave its third lane, the first
    # of `word`, its second cell, with the low nbits zero (transcript::inner_grind_check,
    # 0 < nbits < 64). That lane is rebuilt from windows of its bits at and above nbits
    # only, which IS the claim, and the word less it must be Y times a K element, which
    # pins the rebuilt lane as its first. The windows are WIN_TAB_BITS wide but the top
    # one, each range checked and read as its bit pattern, then joined by Horner in x,
    # which is GEN: no shift leaves the limb. The honest prover searches the u64 nonces
    # while verification permits the full field: each candidate still costs one
    # permutation and passes with probability 2^-nbits.
    n_win = (BASE_FIELD_BITS - nbits + WIN_TAB_BITS - 1) // WIN_TAB_BITS
    top = BASE_FIELD_BITS - nbits - WIN_TAB_BITS * (n_win - 1)
    wins = StackBuf(BASE_FIELD_BITS // WIN_TAB_BITS + 1)
    hint_windows_exponent(wins, word, nbits, WIN_TAB_BITS, n_win - 1, 0)
    hint_windows_exponent(wins, word, nbits + WIN_TAB_BITS * (n_win - 1), top, 1, n_win - 1)
    w = wins[n_win - 1]
    assert_window(w, top)
    lane = tabs[w]
    for i in unroll(1, n_win):
        w = wins[n_win - 1 - i]
        assert_window(w, WIN_TAB_BITS)
        lane = lane * GEN ** WIN_TAB_BITS + tabs[w]
    lane = lane * GEN ** nbits
    high = (word + lane) * inner_Y_INV
    assert_in_k(high, lane)
    return

def inner_verify_merkle_cap(cap, flags, depth: Const):
    # This leaf flags the parents of queried cap leaves. Every node's
    # hinted digest (node k at heap cells 2k, 2k+1) is read once into a frame run,
    # node k at cells 2(k - 1) and 2k - 1, where an internal node's hash writes its
    # digest, landing on (and so asserting) the hinted value. An active (flagged)
    # node is hashed; an inactive one pins its children's flags to zero, so every
    # active node's parent is active too, up to the root, which is always hashed.
    # The queries flag the parents of the cap leaves they reach. The run is sized
    # per depth, the cap depths a configuration reaches.
    if depth != 0:
        n_leaves = 2 ** depth
        if const(depth == 4):
            runs = StackBuf(4 * 16 - 2)
        elif const(depth == 5):
            runs = StackBuf(4 * 32 - 2)
        elif const(depth == 6):
            runs = StackBuf(4 * 64 - 2)
        elif const(depth == 7):
            runs = StackBuf(4 * 128 - 2)
        else:
            runs = StackBuf(4 * 256 - 2)
        for node in unroll(1, 2 * n_leaves):
            at = 2 * (node - 1)
            runs[at] = cap[GEN ** (2 * node)]
            runs[at + 1] = cap[GEN ** (2 * node + 1)]
        for node in unroll(1, n_leaves):
            left = 2 * (2 * node - 1)
            right = left + 2
            at = 2 * (node - 1)
            if const(node == 1):
                keccak(runs[left:left + 2], runs[right:right + 2], runs[at:at + 2])
            else:
                if flags[GEN ** node] != 0:
                    keccak(runs[left:left + 2], runs[right:right + 2], runs[at:at + 2])
                else:
                    if const(2 * node // n_leaves == 0):  # node has flagged children
                        flags[GEN ** (2 * node)] = 0
                        flags[GEN ** (2 * node + 1)] = 0
        root_0 = runs[0]
        root_1 = runs[1]
    else:
        root_0 = cap[GEN ** 2]
        root_1 = cap[GEN ** 3]
    return root_0, root_1

def inner_squeeze_point_from(fs0, fs1, fs2, fs3, fs4, first, point, n: Const):
    # n challenges whose first, `first`, a permutation already drew, the sponge its
    # capacity: the other n - 1 are fresh squeezes.
    point[GEN ** 0] = first
    sp = fs_cap(fs0, fs1, fs2, fs3, fs4)
    if const(n // 2 == 0):
        out = sp
    else:
        no_rate = StackBuf(8)
        for x in unroll(1, n):
            sp, r = inner_squeeze(sp, no_rate, 0)
            point[GEN ** x] = r
        out = [sp[8], sp[9], sp[10], sp[11], sp[12]]
    return out[0], out[1], out[2], out[3], out[4]

def inner_level_positions(word0, fs0, fs1, fs2, fs3, fs4, positions, win_ptrs, tabs, squeezes_g, depth: Const, cap_depth: Const):
    # A level's query positions, FIELD_BITS // depth a word: the first word, word0, drawn
    # by the query nonce's permutation, the rest one inner_squeeze each. Row k of sqz is the
    # capacity of the permutation that drew word k - 1; returns the last one. The count of
    # squeezes, squeezes_g = g^count, is runtime, so levels of one path shape share this code.
    sqz = HeapBuf((squeezes_g * GEN) ** FS_CELLS)
    sqz[GEN ** FS_CELLS] = fs0
    sqz[GEN ** (FS_CELLS + 1)] = fs1
    sqz[GEN ** (FS_CELLS + 2)] = fs2
    sqz[GEN ** (FS_CELLS + 3)] = fs3
    sqz[GEN ** (FS_CELLS + 4)] = fs4
    inner_decode_query_windows(word0, positions, win_ptrs, tabs, depth, cap_depth)
    for xs in mul_range(GEN, squeezes_g):
        row = sqz * xs ** FS_CELLS
        row_cap = fs_load(row, 0, 1)
        no_rate = StackBuf(8)
        row_sp, packed_word = inner_squeeze(row_cap, no_rate, 0)
        inner_fs_store(row * GEN ** FS_CELLS, 0, 1, row_sp)
        query_ptr = xs ** (FIELD_BITS // depth)
        inner_decode_query_windows(packed_word, positions * query_ptr, win_ptrs * query_ptr, tabs, depth, cap_depth)
    sp = fs_load(sqz * squeezes_g ** FS_CELLS, 0, 1)
    return sp[0], sp[1], sp[2], sp[3], sp[4]

@inline
def inner_carry_step(c0, gkr, n0, n1, e_t, u_t, v_t, t: Const):
    # Extend every t-bit prefix p of r by bit t of r, to p and p + 2^t: c0[p], gkr[p]
    # weigh the carry 0 and 1 into bit t, and e_t, u_t, v_t are bit t's weights for
    # (x, y) equal, (1, 0) and (0, 1). The zero prefix never carries.
    for p in unroll(0, 2 ** t):
        if p == 0:
            n0[0] = c0[0] * e_t
            n0[2 ** t] = c0[0] * u_t
            n1[2 ** t] = c0[0] * v_t
        else:
            n0[p] = c0[p] * e_t + gkr[p] * u_t
            n1[p] = gkr[p] * v_t
            n0[p + 2 ** t] = c0[p] * u_t
            n1[p + 2 ** t] = c0[p] * v_t + gkr[p] * e_t
    return

@inline
def inner_carry_wrap(c0, gkr, out, e_t, s_t, t: Const):
    # inner_carry_step's last bit, the carry out dropped: u_t + v_t = s_t weighs it either way.
    for p in unroll(0, 2 ** t):
        if p == 0:
            out[0] = c0[0] * e_t
            out[2 ** t] = c0[0] * s_t
        else:
            out[p] = c0[p] * e_t + gkr[p] * s_t
            out[p + 2 ** t] = c0[p] * s_t + gkr[p] * e_t
    return

@inline
def inner_keccak_shifts_eq(a, b, shifts):
    # shifts[r] for every used r: the multilinear extension of "x = y + r mod 64" at
    # (a, b), a ripple of the carry over the six bits. Split r = rl + 8 rh: the low
    # three bits leave a carry c into the high three, which then add rh + c, so
    # shifts[r] = L0[rl] H[rh] + L1[rl] H[rh + 1] over tables of eight.
    w_eq = StackBuf(KECCAK_Z_BITS)
    w_sum = StackBuf(KECCAK_Z_BITS)
    w_up = StackBuf(KECCAK_Z_BITS)
    w_down = StackBuf(KECCAK_Z_BITS)
    # Bits 0 and 3 start the two tables: their weights are the first level itself.
    lo0 = StackBuf(2)
    lo1 = StackBuf(2)
    hi0 = StackBuf(2)
    hi1 = StackBuf(2)
    # As products, (1 + a)(1 + b) + ab, a(1 + b) and (1 + a)b, trading XORs for MULs;
    # b's 1 + b_t is the local sumcheck's, already in the frame.
    for t in unroll(0, KECCAK_Z_BITS):
        a_t = a[GEN ** t]
        b_t = b[GEN ** t]
        a_t1 = 1 + a_t
        b_t1 = 1 + b_t
        if t == 0:
            lo0[0] = a_t1 * b_t1 + a_t * b_t
            lo0[1] = a_t * b_t1
            lo1[1] = a_t1 * b_t
        elif t == 3:
            hi0[0] = a_t1 * b_t1 + a_t * b_t
            hi0[1] = a_t * b_t1
            hi1[1] = a_t1 * b_t
        elif const(t + 1 == KECCAK_Z_BITS):
            w_eq[t] = a_t1 * b_t1 + a_t * b_t
            w_sum[t] = a_t + b_t
        else:
            w_eq[t] = a_t1 * b_t1 + a_t * b_t
            w_up[t] = a_t * b_t1
            w_down[t] = a_t1 * b_t
    mid0 = StackBuf(4)
    mid1 = StackBuf(4)
    inner_carry_step(lo0, lo1, mid0, mid1, w_eq[1], w_up[1], w_down[1], 1)
    low0 = StackBuf(8)
    low1 = StackBuf(8)
    inner_carry_step(mid0, mid1, low0, low1, w_eq[2], w_up[2], w_down[2], 2)
    hmid0 = StackBuf(4)
    hmid1 = StackBuf(4)
    inner_carry_step(hi0, hi1, hmid0, hmid1, w_eq[4], w_up[4], w_down[4], 1)
    high = StackBuf(8)
    inner_carry_wrap(hmid0, hmid1, high, w_eq[5], w_sum[5], 2)
    for r in unroll(0, 64):
        if inner_KECCAK_SHIFT_USED[r] == 1:
            if r % 8 == 0:
                shifts[r] = low0[0] * high[r // 8]
            else:
                shifts[r] = low0[r % 8] * high[r // 8] + low1[r % 8] * high[(r // 8 + 1) % 8]
    return

@inline
def inner_fold_shifts(src, dst, a_t, t: Const):
    # One level of sum_w eq(a, w) V[w - r] for every used r at once, LSB first: node
    # p of depth t is the vector for the residue p of r mod 2^t, 2^(6 - t) cells at
    # p 2^(6 - t). Folding bit t splits it by bit t of r, b: V[w - r] pairs the
    # parent's cells 2k - b and 2k + 1 - b.
    a_t1 = 1 + a_t
    for p in unroll(0, 2 ** t):
        for b in unroll(0, 2):
            if const(t + 1 == KECCAK_Z_BITS):
                if inner_KECCAK_SHIFT_USED[p + 2 ** t * b] == 1:
                    fold_node(src, dst, a_t, a_t1, p, b, t)
            else:
                fold_node(src, dst, a_t, a_t1, p, b, t)
    return

@inline
def inner_keccak_form(lanes, shifts, f_lanes, f_off: Const):
    # <L^T(E), f> for theta, rho, pi's transpose L^T, on weights that factor as lane
    # times slice: E = lanes (x) eZ and f = f_lanes (x) fZ, the slices entering only
    # through shifts[r] = sum_z fZ[z] eZ[(z + r) % 64]. f_lanes are frame cells from
    # f_off.
    total = 0
    column = StackBuf(5)
    column_next = StackBuf(5)
    f_column = StackBuf(5)
    for x in unroll(0, 5):
        acc = 0
        acc_next = 0
        f_acc = 0
        for y in unroll(0, 5):
            lane_weight = lanes[GEN ** inner_KECCAK_PI[x + 5 * y]]
            moved = lane_weight * shifts[inner_KECCAK_RHO[x + 5 * y]]
            f_weight = f_lanes[f_off + x + 5 * y]
            total += f_weight * moved
            acc += moved
            acc_next += lane_weight * shifts[(inner_KECCAK_RHO[x + 5 * y] + 1) % 64]
            f_acc += f_weight
        column[x] = acc
        column_next[x] = acc_next
        f_column[x] = f_acc
    for x in unroll(0, 5):
        total += f_column[x] * (column[(x + 1) % 5] + column_next[(x + 4) % 5])
    return total

def inner_ring_switch_target(slices, map_challenges):
    # T = sum_i x^i Phi(s_i) = sum_p f_p (sum_i z_p^i Psi(s_i))^(2^(8p)), z_p = x^(2^(64 - 8p))
    # in K, so a slice takes Psi alone. The eight sums run Horner over the slices from
    # the bottom, RS_CHUNK an iteration, in w_p = 1/z_p: they come out as
    # sum_i w_p^(63 - i) Psi(s_i), and the final x^63 = (z_p^63)^(2^(8p)) restores them all.
    rs_chain = HeapBuf((BASE_FIELD_BITS // RS_CHUNK + 1) * RING_MAP_WIDTH)
    for p in unroll(0, RING_MAP_WIDTH):
        rs_chain[GEN ** p] = 0
    for x_round in mul_range(1, GEN ** (BASE_FIELD_BITS // RS_CHUNK)):
        g = StackBuf(RING_MAP_WIDTH)  # read once an iteration, not once a row
        for b in unroll(0, RING_MAP_WIDTH):
            g[b] = map_challenges[GEN ** (RING_MAP_WIDTH + b)]
        rows = slices * x_round ** RS_CHUNK
        psi = StackBuf(RS_CHUNK)
        for r in unroll(0, RS_CHUNK):
            ring_psi(psi, r, rows[GEN ** r], g)
        row = rs_chain * x_round ** RING_MAP_WIDTH
        for p in unroll(0, RING_MAP_WIDTH):
            acc = row[GEN ** p]
            for r in unroll(0, RS_CHUNK):
                acc = acc * inner_RING_W[p] + psi[r]
            row[GEN ** (RING_MAP_WIDTH + p)] = acc
    sums = rs_chain * (GEN ** (BASE_FIELD_BITS // RS_CHUNK)) ** RING_MAP_WIDTH
    total = map_challenges[GEN ** 0] * sums[GEN ** 0]
    for p in unroll(1, RING_MAP_WIDTH):
        h = sums[GEN ** p]
        for t in unroll(0, RING_MAP_WIDTH * p):
            h = h * h
        total += map_challenges[GEN ** p] * h
    return total * GEN ** (BASE_FIELD_BITS - 1)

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
    s_powers = StackBuf(inner_KECCAK_FAC_DEG)
    s_powers[0] = 1
    s_powers[1] = s
    for b in unroll(2, inner_KECCAK_FAC_DEG):
        s_powers[b] = s_powers[b - 1] * s
    factors = StackBuf(inner_KECCAK_EMB_CELLS)
    for f in unroll(0, inner_KECCAK_FAC_N):
        acc = 0
        for t in unroll(inner_KECCAK_FAC_START[f], inner_KECCAK_FAC_START[f + 1]):
            acc += s_powers[inner_KECCAK_FAC_IDX[t]]
        factors[f] = acc
    for t in unroll(0, len(inner_KECCAK_EMB_A)):
        factors[inner_KECCAK_FAC_N + t] = factors[inner_KECCAK_EMB_A[t]] * factors[inner_KECCAK_EMB_B[t]]
    mu = HeapBuf(16)
    kappa = 0
    for i in unroll(0, 16):
        mu[GEN ** i] = factors[inner_KECCAK_EMB_OUT[i]]
        kappa += factors[inner_KECCAK_EMB_OUT[i]]
    return mu, kappa

def mldsa_gkr_projection(mu, product):
    readers = StackBuf(inner_KECCAK_PROJ_CELLS)
    for i in unroll(0, 16):
        readers[i] = mu[GEN ** i]
    for t in unroll(0, len(inner_KECCAK_PROJ_A)):
        readers[16 + t] = readers[inner_KECCAK_PROJ_A[t]] + readers[inner_KECCAK_PROJ_B[t]]
    value = 0
    for i in unroll(0, 47):
        value += readers[inner_KECCAK_PROJ_OUT[i]] * product[GEN ** i]
    return value

def mldsa_gkr_fixed(claim, mu, pack, weights, msg, ch, kp: Const, b: Const, width: Const):
    assert mldsa_gkr_projection(mu, msg) == claim
    s = ch[1]
    mu2, kappa = mldsa_gkr_embedding(s)
    value = msg[GEN ** 46]
    for j in unroll(1, 47):
        value = value * s + msg[GEN ** (46 - j)]
    pack2 = ch * GEN
    value = mldsa_gkr_norm(value, pack, msg * GEN ** 48, pack2, GEN ** kp)
    local = pack2 * GEN ** kp
    q = msg * GEN ** (48 + 2 * kp)
    for j in unroll(0, b):
        x = local[GEN ** j]
        quadratic_term = q[GEN ** (3 * j + 1)]
        c3 = q[GEN ** (3 * j + 2)]
        value = q[GEN ** (3 * j)] + x * (value + quadratic_term + c3 + x * (quadratic_term + x * c3))
    w = mldsa_gkr_live_basis(local, b, width)
    t = q * GEN ** (3 * b)
    assert value == mldsa_gkr_inner(w, weights, width) * (kappa * t[1] + t[GEN] * t[GEN ** 2])
    beta = local[GEN ** b]
    return t[1] + beta * (t[GEN] + beta * t[GEN ** 2]), mu2, pack2, w, beta

def mldsa_gkr_product_tree(stream, ch, root, pointout, depth: Const):
    points = HeapBuf(GEN ** (depth * (depth + 1) // 2))
    value = root
    prev = ch
    for j in unroll(0, depth):
        msg = stream * GEN ** (j * (j + 1))
        draw = ch * GEN ** (j * (j + 1) // 2)
        value = mldsa_gkr_norm(value, prev, msg, draw, GEN ** j)
        a = msg[GEN ** (2 * j)]
        b = msg[GEN ** (2 * j + 1)]
        assert value == a * b
        y = draw[GEN ** j]
        value = a + y * (a + b)
        prev = points * GEN ** (j * (j + 1) // 2)
        prev[1] = y
        for i in mul_range(1, GEN ** j):
            prev[i * GEN] = draw[i]
    for i in mul_range(1, GEN ** depth):
        pointout[i] = prev[i]
    return value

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

def mldsa_gkr_tap_sum(w, indices, end):
    sums = HeapBuf(end * GEN)
    sums[1] = 0
    for i in mul_range(1, end):
        sums[i * GEN] = sums[i] + w[indices[i]]
    return sums[end]

@inline
def mldsa_gkr_tap_group(w, indices, n: Const):
    if const(n // 33 == 0):
        total = 0
        for j in unroll(0, n):
            total += w[indices[GEN ** j]]
    else:
        total = mldsa_gkr_tap_sum(w, indices, GEN ** n)
    return total

def mldsa_gkr_transpose_rows(out, w, beta, indices, end, nz: Const, nx: Const, ny: Const):
    beta2 = beta * beta
    for i in mul_range(1, end):
        row = indices * i ** (1 + nz + nx + ny)
        z = mldsa_gkr_tap_group(w, row * GEN, nz)
        x = mldsa_gkr_tap_group(w, row * GEN ** (1 + nz), nx)
        y = mldsa_gkr_tap_group(w, row * GEN ** (1 + nz + nx), ny)
        out[row[1]] = z + beta * x + beta2 * y
    return

