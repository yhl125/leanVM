"""Emit the scheduled ML-DSA leaf verifier."""
from pathlib import Path

from family import at, family
import linear
import row
from schedule import ScalarSchedule
from statement_tags import NODE_TAG, PADDING_LEAF_TAG, REAL_LEAF_TAG, STATEMENT_TAG
from tables import FAMILIES

HERE = Path(__file__).resolve().parent
CAP = "f0, capacity_b, f2, f3, f4"


def word(data):
    return int.from_bytes(data, "little")


def digest(n, p):
    return f"""
def mldsa_inner_digest(table, marks, limit, base):
    tags = HeapBuf({1<<p})
    tags[1] = 0
    for j in unroll(0, {p}):
        for i in mul_range(1, GEN ** (2 ** j)):
            tags[i * GEN ** (2 ** j)] = tags[i] + const(2 ** (96 + j))
    tree = HeapBuf({4<<p})
    leaves = tree * GEN ** {2<<p}
    for i in mul_range(1, GEN ** {n}):
        lo, hi = mldsa_inner_leaf({word(REAL_LEAF_TAG)} + tags[i], 0, table, marks, limit, base * i)
        leaves[i ** 2] = lo
        leaves[i ** 2 * GEN] = hi
    for i in mul_range(GEN ** {n}, GEN ** {1<<p}):
        lo, hi = mldsa_inner_leaf({word(PADDING_LEAF_TAG)} + tags[i], 1, table, marks, limit, base * i)
        leaves[i ** 2] = lo
        leaves[i ** 2 * GEN] = hi
    for level in unroll(0, {p}):
        for i in mul_range(1, GEN ** (2 ** ({p}-1-level))):
            src = tree * GEN ** (4 * 2 ** ({p}-1-level)) * i ** 4
            dst = tree * GEN ** (2 * 2 ** ({p}-1-level)) * i ** 2
            st = StackBuf(2)
            keccak_cells([{word(NODE_TAG)}, src[1], src[GEN], src[GEN ** 2], src[GEN ** 3]], st)
            dst[1] = st[0]
            dst[GEN] = st[1]
    st = StackBuf(2)
    keccak_cells([{word(STATEMENT_TAG)}, {n|(p<<32)|(1<<64)}, tree[GEN ** 2], tree[GEN ** 3]], st)
    return st[0], st[1]
"""


def program(n, p, profile):
    s = ScalarSchedule(p, profile)
    mu = 16 + p
    idx = 0
    iv = bytes.fromhex("1164f167d542af4c6e7db3b036bb1a283b5527496e8a1522eb2a0de19cf3a0e9")
    funcs, meta = row.verifier(p, s)
    parts = [digest(n, p), funcs]
    main = ["def verify_mldsa_leaf(table, marks, limit, base):", "    # digest", "    d0, d1 = mldsa_inner_digest(table, marks, limit, base)", "    # transcript_setup",
            f"    stream = HeapBuf({s.length})", f'    hint_witness(stream[0:{s.length}], "inner_stream")',
            f"    draws = HeapBuf({s.count})", "    tabs = HeapBuf(WIN_TAB_LEN)",
            "    for j in unroll(0, WIN_TAB_LEN):", "        tabs[GEN ** j] = const(j)"]
    main += [f"    assert {at('stream',j)} == {value}" for j,value in enumerate((n,p,1,1))]
    main += ["    seed = StackBuf(13)", f"    keccak_cells([{word(iv[:16])}, {word(iv[16:])}, d0, d1], seed, final=0)"]
    def replay(name, events, old=CAP):
        parts.append(s.function("gkr_fs_"+name,events))
        main.extend([f"    # transcript_{name}", f"    {CAP} = gkr_fs_{name}({old}, stream, draws, tabs)"])
    replay("product",s.pre[:s.row_tau],"seed[8], seed[9], seed[10], seed[11], seed[12]")
    main += ["    # product", f"    meta = HeapBuf({meta})", "    gkr_product(stream, draws, meta)"]
    replay("row",s.pre[s.row_tau:s.inst])
    main += ["    # row constraints", "    gkr_row(stream, draws, meta)"]
    replay("columns_instance",s.pre[s.inst:])
    main += ["    z_vals = HeapBuf(2 * QKECCAK_VARS_CAP)", "    slices = HeapBuf(64)",
             f"    outs = stream * GEN ** {s.out}", f"    {CAP} = mldsa_inner_groups({CAP}, outs, GEN ** 6)",
             "    # keccak",
             f"    {CAP}, cursor, midword = mldsa_verify_keccak({CAP}, outs * GEN ** 25, GEN ** {p+7}, draws * GEN ** {s.inst}, outs, z_vals, slices, tabs, stream)",
             f"    assert cursor == stream * GEN ** {s.keccak_end}", "    states = HeapBuf(16)"]
    main.append("    routes = gkr_transpose_table()")
    for i,name in enumerate(FAMILIES):
        replay(name,s.families[i][-1])
        parts.append(family(p,s,i))
        main += [f"    # {name}", f"    m, pt, w, targets = gkr_{name}(stream, draws, routes)"]
        for j,var in enumerate(("m","pt","w","targets")):
            main.append(f"    {at('states',4*i+j)} = {var}")
    ring = s.map_a-s.lin_tau
    replay("linear",s.post[:ring])
    parts.append(linear.verifier(n,p,s))
    main += ["    # linear wiring", "    gkr_linear(stream, draws, z_vals, midword, d0, d1, states)"]
    replay("rings",s.post[ring:])
    main += ["    # ring_maps", f"    ca = draws * GEN ** {s.map_a}", f"    cb = draws * GEN ** {s.map_b}",
             f"    ta = ring_switch_target(stream * GEN ** {s.slices_a}, ca)", "    tb = ring_switch_target(slices, cb)",
             f"    lam = {at('draws',s.lam)}", f"    target = tb + lam * (ta + lam * {at('stream',s.out_of_domain_value)})",
             "    # whir",
             f"    claim, point, onepoint, inner, yr, end = mldsa_open_stacked({idx}, 1, {CAP}, target, stream[GEN ** 4], stream[GEN ** 5], stream * GEN ** {s.whir}, tabs)",
             f"    assert end == stream * GEN ** {s.length}", "    # ring_maps",
             "    coef_a = gkr_map_coeffs(ca)", "    coef_b = gkr_map_coeffs(cb)",
             f"    wa = ring_switch_weight(draws * GEN ** {s.lin_r+6}, onepoint, coef_a, GEN ** {mu})",
             f"    wb = ring_switch_weight(z_vals * GEN ** QKECCAK_VARS_CAP, onepoint, coef_b, GEN ** {p+13})",
             f"    for j in unroll({p+13}, {mu}):", "        wb *= onepoint[GEN ** j]",
             "    # whir", f"    out_of_domain = draws * GEN ** {s.out_of_domain}", "    weight = 1",
             f"    for j in unroll(0, {mu}):", "        weight *= onepoint[GEN ** j] + out_of_domain[GEN ** j]",
             "    assert claim == yr * (inner + wb + lam * (wa + lam * weight))", "    return", ""]
    return "\n".join(parts + main), s

