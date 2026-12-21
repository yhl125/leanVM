def main():
    # Stock metadata, then (declared, extra, direct) in each lane.
    meta = StackBuf(17)
    hint_witness(meta, "meta")
    for j in unroll(0, 17):
        assert_gpow(meta[j])
    n_lx_g = meta[0]
    n_xdup_g = meta[1]
    n_raw_x_g = meta[2]
    n_lean_sphincs_g = meta[3]
    n_sdup_g = meta[4]
    n_raw_s_g = meta[5]
    n_children_g = meta[6]
    n_direct_da_g = meta[7]
    assert log(n_children_g) < MAX_RECURSIONS + 1
    assert log(n_direct_da_g) < 2
    lx_slots_g = n_lx_g * n_xdup_g
    lean_sphincs_slots_g = n_lean_sphincs_g * n_sdup_g
    la = meta[8] * meta[9]
    lb = meta[11] * meta[12]
    lc = meta[14] * meta[15]
    n_total_g = lx_slots_g * lean_sphincs_slots_g * la * lb * lc
    assert_gpow(n_total_g)
    assert_gpow(n_total_g ** CLAIM_CELLS)
    tag = hint_witness("direct_tag")
    fiat_shamir_iv = StackBuf(2)
    hint_witness(fiat_shamir_iv, "fiat_shamir_iv")
    iv_0 = fiat_shamir_iv[0]
    iv_1 = fiat_shamir_iv[1]

    # Every HeapBuf's size is computed before the first call (zkDSL.md, where a buffer is reserved).
    lx_table_size = lx_slots_g ** CLAIM_CELLS
    lean_sphincs_table_size = lean_sphincs_slots_g ** CLAIM_CELLS
    sa = la ** CLAIM_CELLS
    sb = lb ** CLAIM_CELLS
    sc = lc ** CLAIM_CELLS
    da_digests_size = (n_children_g * GEN) ** 2
    child_pi_size = n_children_g * n_children_g
    child_fresh_size = n_children_g ** DEFER_SIZE
    child_carried_size = n_children_g ** DEFER_STMT_CELLS
    written_size = n_children_g * GEN
    g_squares = exponent_tables()
    lx_table = HeapBuf(lx_table_size)
    lean_sphincs_table = HeapBuf(lean_sphincs_table_size)
    ta = HeapBuf(sa)
    tb = HeapBuf(sb)
    tc = HeapBuf(sc)
    xd_0, xd_1 = claim_list_digest(lx_table, n_lx_g)
    sd_0, sd_1 = claim_list_digest(lean_sphincs_table, n_lean_sphincs_g)
    for xd in mul_range(1, n_xdup_g):
        dup = lx_table * ((n_lx_g * xd) ** CLAIM_CELLS)
        hint_witness(dup[0:CLAIM_CELLS], "dup_claims")
    for xd in mul_range(1, n_sdup_g):
        dup = lean_sphincs_table * ((n_lean_sphincs_g * xd) ** CLAIM_CELLS)
        hint_witness(dup[0:CLAIM_CELLS], "dup_claims")
    a0, a1 = declared_lane(18, 3918756492866569803721364237421, ta, meta[8], meta[9])
    b0, b1 = declared_lane(19, 3918756492866569803531362071396, tb, meta[11], meta[12])
    lane87_0, lane87_1 = declared_lane(20, 3918756492866569803539985560420, tc, meta[14], meta[15])

    # Disjoint regions and consecutive writer marks, including duplicates.
    cover = HeapBuf(n_total_g)
    sp_cover = cover * lx_slots_g  # the leanSPHINCS region
    tabs = g_squares * GEN ** WIN_TAB_AT
    for xi in mul_range(1, n_raw_x_g):
        idx = hint_witness("raw_index")
        # The runtime bound is small by `assert_gpow(n_total_g)` above (its log below
        # the memory size). Without it this degenerates to what DEREF alone gives and an
        # index could reach past `cover`, which is the whole bijection. The bound is the
        # leanXMSS region, so a raw leanXMSS signature covers no leanSPHINCS claim.
        assert log(idx) < log(lx_slots_g)
        cover[idx] = xi
        verify_lean_xmss(lx_table * (idx ** CLAIM_CELLS))
    for xj in mul_range(1, n_raw_s_g):
        off_hint = hint_witness("sp_raw_index")
        assert log(off_hint) < log(lean_sphincs_slots_g)
        sp_cover[off_hint] = n_raw_x_g * xj
        verify_lean_sphincs(lean_sphincs_table * (off_hint ** CLAIM_CELLS), tabs)
    ma = sp_cover * lean_sphincs_slots_g
    mb = ma * la
    mc = mb * lb
    if tag == 0:
        no_direct(meta[10], meta[13], meta[16])
    else:
        dispatch_direct(tag, g_squares, n_raw_x_g * n_raw_s_g, meta[10], ta, ma, la, meta[13], tb, mb, lb, meta[16], tc, mc, lc)

    # ---- data availability ----
    # One blob digest per child, read off its statement below, then the node's own:
    # H(root, challenge) of its blob matrix, or zeros without blobs.
    da_digests = HeapBuf(da_digests_size)
    own_da = da_digests * n_children_g ** 2
    if n_direct_da_g == GEN:
        root_0, root_1, z = da_verify(tabs)
        z_top = top_limb(z)
        z_low = z + Y_SQ * z_top
        keccak([root_0, root_1], [z_low, z_top], own_da[0:2])
    else:
        own_da[1] = 0
        own_da[GEN] = 0

    # ---- children ----
    child_pi = HeapBuf(child_pi_size)
    child_fresh = HeapBuf(child_fresh_size)
    child_carried = HeapBuf(child_carried_size)
    written = HeapBuf(written_size)  # loop-carried write count, one per child
    written[GEN ** 0] = n_raw_x_g * n_raw_s_g * meta[10] * meta[13] * meta[16]
    for xc in mul_range(1, n_children_g):
        base = written[xc]
        sub = StackBuf(5)
        hint_witness(sub, "child_meta")
        assert_gpow(sub[0])
        assert_gpow(sub[1])
        cx_0, cx_1 = child_claim_list_digest(lx_table, cover, base, lx_slots_g, sub[0])
        cs_0, cs_1 = child_claim_list_digest(lean_sphincs_table, sp_cover, base * sub[0], lean_sphincs_slots_g, sub[1])
        start = base * sub[0] * sub[1]
        ca0, ca1 = inherited_lane(18, 3918756492866569803721364237421, ta, ma, start, la, sub[2])
        start *= sub[2]
        cb0, cb1 = inherited_lane(19, 3918756492866569803531362071396, tb, mb, start, lb, sub[3])
        start *= sub[3]
        cc0, cc1 = inherited_lane(20, 3918756492866569803539985560420, tc, mc, start, lc, sub[4])
        start *= sub[4]
        carried = child_carried * xc ** DEFER_STMT_CELLS
        hint_witness(carried[0:DEFER_STMT_CELLS], "child_defer")
        child_da = da_digests * xc ** 2
        hint_witness(child_da[0:2], "child_da")
        pi_0, pi_1 = common_statement(iv_0, iv_1, cx_0, cx_1, cs_0, cs_1, ca0, ca1, cb0, cb1, cc0, cc1, child_da[1], child_da[GEN], carried)
        pi = xc * xc
        child_pi[pi] = pi_0
        child_pi[pi * GEN] = pi_1
        written[xc * GEN] = start
    assert written[n_children_g] == n_total_g
    for xc in mul_range(1, n_children_g):
        pi = xc * xc
        verify_sub(child_pi[pi], child_pi[pi * GEN], iv_0, iv_1, g_squares, child_fresh * xc ** DEFER_SIZE)

    # The published blob digest: a child's or the node's own, its own if it has blobs.
    da_pick = hint_witness("da_pick")
    assert log(da_pick) < log(n_children_g * GEN)
    assert (da_pick + n_children_g) * (n_direct_da_g + 1) == 0
    da = da_digests * da_pick ** 2

    # ---- this node's own deferred claim ----
    defer_stmt = HeapBuf(DEFER_STMT_CELLS)
    if n_children_g == 1:
        # A leaf has nothing to batch, so it defers the bytecode at the all-zeros
        # point. The value rides a hint and is checked nowhere here: the outer
        # verifier compares it with the bytecode's evaluation once the proof
        # verifies, so it rejects a lie.
        leaf_value = hint_witness("leaf_defer")
        for k in unroll(0, BYTECODE_VARS):
            defer_stmt[GEN ** k] = 0
        defer_stmt[GEN ** DEFER_STMT_BC_VALUE] = leaf_value
    else:
        aggregate_claims(n_children_g, child_pi, child_fresh, child_carried, defer_stmt)

    own_0, own_1 = common_statement(iv_0, iv_1, xd_0, xd_1, sd_0, sd_1, a0, a1, b0, b1, lane87_0, lane87_1, da[1], da[GEN], defer_stmt)
    pub_ptr = GEN ** 0
    assert pub_ptr[1] == own_0
    assert GEN[1] == own_1
    return
