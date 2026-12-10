"""Emit calls that traverse the canonical transpose payload."""
from functools import cache

from keccak import keccak
from generate_tables import transpose_layout

@cache
def tables():
    functions = {}
    layers, masks_start, wire = transpose_layout()
    for family, depth, width, groups in layers:
        prefix = "bf" if family == "butterfly" else "pw"
        fn = f"{prefix}_transpose_{depth}"
        lines = [f"def {fn}(w, beta, table):", f"    out = HeapBuf({width})"]
        for offset, count, nz, nx, ny in groups:
            lines.append(f"    gkr_transpose_rows(out, w, beta, table * GEN ** {offset}, "
                         f"GEN ** {count}, {nz}, {nx}, {ny})")
        functions[fn] = "\n".join([*lines, "    return out"])
    return functions, wire, masks_start


def emit():
    funcs, wire, masks_start = tables()
    cells = len(wire) // 16
    chunk = 68  # Eight whole Keccak rate blocks.
    blocks, tail = divmod(cells, chunk)
    digest = keccak(wire)
    lo, hi = (int.from_bytes(digest[i:i+16], "little") for i in (0, 16))
    last = (f"block = table * GEN ** {blocks*chunk}\n    keccak_cells(block[0:{tail}], h, state=state[0:13])"
            if tail else "keccak_cells([0], h, state=state[0:13], len=0)")
    functions = list(funcs.values())
    functions.append(f'''def gkr_transpose_table():
    table = HeapBuf({cells})
    hint_witness(table[0:{cells}], "inner_transposes")
    chain = HeapBuf({13*(blocks+1)})
    for j in unroll(0, 13):
        chain[GEN ** j] = 0
    for x in mul_range(1, GEN ** {blocks}):
        st = chain * x ** 13
        row = table * x ** {chunk}
        keccak_cells(row[0:{chunk}], st[13:26], state=st[0:13], final=0)
    state = chain * GEN ** {13*blocks}
    h = StackBuf(2)
    {last}
    assert h[0] == {lo}
    assert h[1] == {hi}
    return table''')
    return "\n\n".join(functions), wire, masks_start
