# Statement order: target IV, one digest per scheme, blob digest, deferred point and value.
def mldsa_statement_digest(iv_0, iv_1, xd_0, xd_1, sd_0, sd_1, md_0, md_1, blob_0, blob_1, defer):
    cells = StackBuf(STMT_CELLS + 2)
    cells[0] = iv_0
    cells[1] = iv_1
    cells[2] = xd_0
    cells[3] = xd_1
    cells[4] = sd_0
    cells[5] = sd_1
    cells[6] = md_0
    cells[7] = md_1
    cells[8] = blob_0
    cells[9] = blob_1
    for p in unroll(0, STMT_PAIRS):
        pack_pair(cells, 10 + 3 * p, defer[GEN ** (2 * p)], defer[GEN ** (2 * p + 1)])
    if const(DEFER_STMT_CELLS % 2 == 1):
        pack_last(cells, 10 + 3 * STMT_PAIRS, defer[GEN ** (DEFER_STMT_CELLS - 1)])
    out = StackBuf(2)
    keccak_cells(cells, out)
    return out[0], out[1]
