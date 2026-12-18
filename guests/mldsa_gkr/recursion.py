def main():
    # This entry also binds ML-DSA claims and their deferred digest.
    # It verifies raw signatures, an optional ML-DSA batch and child proofs of this program.
    # A claim identifies a key and the message it signed, and each signature is
    # verified against the claim in its own coverage slot; a leanXMSS signature carries
    # its own leaf index. It publishes at most one blob digest: that of the blob matrix it
    # checks, or one of its children's, or none.
    #
    # The declared lists are what the node publishes; the duplicate slots absorb claims a
    # child covers that the set does not declare. The coverage table is one region
    # per scheme, each its declared claims then its own duplicates:
    #
    #   [leanXMSS: declared | dup][leanSPHINCS: declared | dup][ML-DSA: declared | dup]
    #
    # so one range check per write keeps each writer inside its own region: that is
    # what makes the statement's split mean which scheme verified which claim. A
    # slot holds CLAIM_CELLS cells, including any padding.
    meta = StackBuf(11)
    hint_witness(meta, "meta")  # every count in the exponent
    n_lx_g = meta[0]
    n_xdup_g = meta[1]
    n_raw_x_g = meta[2]
    n_lean_sphincs_g = meta[3]
    n_sdup_g = meta[4]
    n_raw_s_g = meta[5]
    n_children_g = meta[6]
    n_direct_da_g = meta[7]
    n_mldsa_g = meta[8]
    n_mdup_g = meta[9]
    n_raw_m_g = meta[10]
    assert_gpow(n_mldsa_g)
    assert_gpow(n_mdup_g)
    assert_gpow(n_raw_m_g)
    mldsa_slots_g = n_mldsa_g * n_mdup_g
    assert_gpow(n_lx_g)
    assert_gpow(n_xdup_g)
    assert_gpow(n_raw_x_g)
    assert_gpow(n_lean_sphincs_g)
    assert_gpow(n_sdup_g)
    assert_gpow(n_raw_s_g)
    assert log(n_children_g) < MAX_RECURSIONS + 1
    assert log(n_direct_da_g) < 2
    lx_slots_g = n_lx_g * n_xdup_g
    lean_sphincs_slots_g = n_lean_sphincs_g * n_sdup_g
    # The sum of the three regions bounds the coverage indices, so it is what has to be a
    # memory address: its log is then below 2^30 and the runtime bounds below mean
    # what they say. An honest node holds its coverage table in memory, so it fits.
    n_total_g = lx_slots_g * lean_sphincs_slots_g * mldsa_slots_g
    assert_gpow(n_total_g)

    # The proving environment (the proof system's version and this bytecode) as one
    # digest. It rides the statement rather than the bytecode, so nothing here has to
    # know its own hash; the outer verifier pins it, and every child statement rebuilt
    # below copies it, which is what keeps a whole tree on one bytecode.
    fiat_shamir_iv = StackBuf(2)
    hint_witness(fiat_shamir_iv, "fiat_shamir_iv")
    iv_0 = fiat_shamir_iv[0]
    iv_1 = fiat_shamir_iv[1]

    # Every HeapBuf's size is computed before the first call (zkDSL.md, where a buffer is reserved).
    lx_table_size = lx_slots_g ** CLAIM_CELLS
    lean_sphincs_table_size = lean_sphincs_slots_g ** CLAIM_CELLS
    mldsa_table_size = mldsa_slots_g ** CLAIM_CELLS
    da_digests_size = (n_children_g * GEN) ** 2
    child_pi_size = n_children_g * n_children_g
    child_fresh_size = n_children_g ** DEFER_SIZE
    child_carried_size = n_children_g ** DEFER_STMT_CELLS
    written_size = n_children_g * GEN

    # ---- the claim lists ----
    g_squares = exponent_tables()

    # One table per scheme: its declared list (strictly sorted, checked by the outer
    # verifier, which holds it) followed by its own duplicate slots. The coverage
    # indices below run over one space: leanXMSS, leanSPHINCS, then ML-DSA.
    #
    # Each list's digest is a plain hash of its claims, 80 bytes a claim, its padding
    # binding its length; the statement carries the three digests side by side.
    lx_table = HeapBuf(lx_table_size)
    lean_sphincs_table = HeapBuf(lean_sphincs_table_size)
    mldsa_table = HeapBuf(mldsa_table_size)
    xd_0, xd_1 = claim_list_digest(lx_table, n_lx_g)
    sd_0, sd_1 = claim_list_digest(lean_sphincs_table, n_lean_sphincs_g)
    md_0, md_1 = claim_list_digest(mldsa_table, n_mldsa_g)
    # The duplicate slots ride the same tables but outside the hashed prefixes.
    for xd in mul_range(1, n_xdup_g):
        dup = lx_table * ((n_lx_g * xd) ** CLAIM_CELLS)
        hint_witness(dup[0:CLAIM_CELLS], "dup_claims")
    for xd in mul_range(1, n_sdup_g):
        dup = lean_sphincs_table * ((n_lean_sphincs_g * xd) ** CLAIM_CELLS)
        hint_witness(dup[0:CLAIM_CELLS], "dup_claims")

    for xd in mul_range(1, n_mdup_g):
        dup = mldsa_table * ((n_mldsa_g * xd) ** CLAIM_CELLS)
        hint_witness(dup[0:CLAIM_CELLS], "dup_claims")

    # Both limbs of the fifth cell are zero, including duplicates and inherited slots.
    for xm in mul_range(1, mldsa_slots_g):
        entry = mldsa_table * (xm ** CLAIM_CELLS)
        assert entry[GEN ** 4] == 0

    # ---- coverage ----
    # Every one of the n_total slots is written exactly once: write-once memory
    # rejects a second write (each writer's marks lie in its own range of counts, and a
    # gap-walked child list never revisits a slot, so two writes to one slot disagree),
    # and the count below rejects a missed one. So every
    # declared claim is covered by a direct check of its own kind or by a verified
    # child. Each writer is confined to its own region.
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

    m_cover = sp_cover * lean_sphincs_slots_g
    if n_raw_m_g != 1:
        verify_mldsa_leaf(n_raw_m_g, g_squares, mldsa_table, m_cover, mldsa_slots_g, n_raw_x_g * n_raw_s_g)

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
    written[GEN ** 0] = n_raw_x_g * n_raw_s_g * n_raw_m_g
    for xc in mul_range(1, n_children_g):
        base = written[xc]
        # The child's three list lengths, then its three lists, rebuilt from THIS node's
        # tables through hinted indices: everything hinted there is bound by the
        # list digests, which the child's statement carries, so a lie about any of it
        # changes the public input its proof has to satisfy.
        child_meta = StackBuf(3)
        hint_witness(child_meta, "child_meta")  # leanXMSS, leanSPHINCS, ML-DSA
        nsub_x_g = child_meta[0]
        nsub_s_g = child_meta[1]
        assert_gpow(nsub_x_g)
        assert_gpow(nsub_s_g)
        nsub_m_g = child_meta[2]
        assert_gpow(nsub_m_g)
        nsub_g = nsub_x_g * nsub_s_g * nsub_m_g
        cx_0, cx_1 = child_claim_list_digest(lx_table, cover, base, lx_slots_g, nsub_x_g)
        cs_0, cs_1 = child_claim_list_digest(lean_sphincs_table, sp_cover, base * nsub_x_g, lean_sphincs_slots_g, nsub_s_g)
        cm_0, cm_1 = child_claim_list_digest(mldsa_table, m_cover, base * nsub_x_g * nsub_s_g, mldsa_slots_g, nsub_m_g)
        carried = child_carried * xc ** DEFER_STMT_CELLS
        hint_witness(carried[0:DEFER_STMT_CELLS], "child_defer")
        child_da = da_digests * xc ** 2
        hint_witness(child_da[0:2], "child_da")
        pi_0, pi_1 = mldsa_statement_digest(iv_0, iv_1, cx_0, cx_1, cs_0, cs_1, cm_0, cm_1, child_da[1], child_da[GEN], carried)
        pi = xc * xc
        child_pi[pi] = pi_0
        child_pi[pi * GEN] = pi_1
        written[xc * GEN] = base * nsub_g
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

    own_0, own_1 = mldsa_statement_digest(iv_0, iv_1, xd_0, xd_1, sd_0, sd_1, md_0, md_1, da[1], da[GEN], defer_stmt)
    pub_ptr = GEN ** 0
    assert pub_ptr[1] == own_0
    assert GEN[1] == own_1
    return
