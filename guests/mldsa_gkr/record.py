def mldsa_inner_leaf(tag, padded: Const, table, marks, limit, mark):
    buf = StackBuf(87)
    buf[0] = tag
    if const(padded == 0):
        hint_witness(buf[1:87], "inner_record")
        vk = StackBuf(2)
        keccak_cells(buf[1:83], vk)
        slot = hint_witness("mldsa_raw_index")
        assert log(slot) < log(limit)
        marks[slot] = mark
        claim = table * slot ** CLAIM_CELLS
        assert claim[1] == vk[0]
        assert claim[GEN] == vk[1]
        assert claim[GEN ** 2] == buf[83]
        assert claim[GEN ** 3] == buf[84]
    else:
        for j in unroll(0, 86):
            buf[1 + j] = mldsa_PADDING_RECORD[j]
    out = StackBuf(2)
    keccak_cells(buf, out)
    return out[0], out[1]
