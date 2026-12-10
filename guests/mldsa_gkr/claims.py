# Statement order: target IV, one digest per scheme, blob digest, deferred point and value.
def mldsa_statement_digest(iv_0, iv_1, xd_0, xd_1, sd_0, sd_1, md_0, md_1, blob_0, blob_1, defer):
    cells = StackBuf(10 + DEFER_STMT_CELLS)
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
    for i in unroll(0, DEFER_STMT_CELLS):
        cells[10 + i] = defer[GEN ** i]
    out = StackBuf(2)
    keccak_cells(cells, out)
    return out[0], out[1]
