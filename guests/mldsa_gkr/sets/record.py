@inline
def check_record(buf, pk: Const, table, marks, limit, mark):
    vk = StackBuf(2)
    keccak_cells(buf[1:1 + pk], vk)
    slot = hint_witness("mldsa_raw_index")
    assert log(slot) < log(limit)
    marks[slot] = mark
    claim = table * slot ** CLAIM_CELLS
    assert claim[1] == vk[0]
    assert claim[GEN] == vk[1]
    assert claim[GEN ** 2] == buf[1 + pk]
    assert claim[GEN ** 3] == buf[2 + pk]
    return

def dsa65_mldsa_inner_leaf(tag, padded: Const, table, marks, limit, mark):
    buf = StackBuf(128)
    buf[0] = tag
    if const(padded == 0):
        hint_witness(buf[1:128], "inner_record")
        check_record(buf, 122, table, marks, limit, mark)
    else:
        for j in unroll(0, 127):
            buf[1 + j] = dsa65_mldsa_PADDING_RECORD[j]
    out = StackBuf(2)
    keccak_cells(buf, out)
    return out[0], out[1]

def dsa87_mldsa_inner_leaf(tag, padded: Const, table, marks, limit, mark):
    buf = StackBuf(169)
    buf[0] = tag
    if const(padded == 0):
        hint_witness(buf[1:169], "inner_record")
        check_record(buf, 162, table, marks, limit, mark)
    else:
        for j in unroll(0, 168):
            buf[1 + j] = dsa87_mldsa_PADDING_RECORD[j]
    out = StackBuf(2)
    keccak_cells(buf, out)
    return out[0], out[1]
