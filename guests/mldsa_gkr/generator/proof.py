"""Emit the scheduled ML-DSA leaf verifier."""
from family import at, family
import linear
import row
from schedule import Descriptors, RHO
from statement_tags import NODE_TAG, PADDING_LEAF_TAG, REAL_LEAF_TAG, STATEMENT_TAG
from tables import FAMILIES

CAP = "fs0"


def word(data):
    return int.from_bytes(data, "little")


def digest(tags=(REAL_LEAF_TAG, PADDING_LEAF_TAG, NODE_TAG, STATEMENT_TAG), last=24):
    real, padding, node, statement = tags
    return f"""
def mldsa_level(tree, width):
    for i in mul_range(1, width):
        src = tree * width ** 4 * i ** 4
        dst = tree * width ** 2 * i ** 2
        st = StackBuf(2)
        keccak_cells([{word(node)}, src[1], src[GEN], src[GEN ** 2], src[GEN ** 3]], st)
        dst[1] = st[0]
        dst[GEN] = st[1]
    return

def mldsa_inner_digest(table, marks, limit, base, raw, pg, padded, header, squares, tags_enabled):
    tags = HeapBuf(padded)
    tree = HeapBuf(padded ** 4)
    tags[1] = 0
    for j in unroll(0, {last}):
        if const(j // 4 == 0):
            active = 1
        else:
            active = tags_enabled[GEN ** (j - 4)]
        if active == 1:
            for i in mul_range(1, GEN ** (2 ** j)):
                tags[i * GEN ** (2 ** j)] = tags[i] + const(2 ** (96 + j))
    leaves = tree * padded ** 2
    for i in mul_range(1, raw):
        lo, hi = mldsa_inner_leaf({word(real)} + tags[i], 0, table, marks, limit, base * i)
        leaves[i ** 2] = lo
        leaves[i ** 2 * GEN] = hi
    for k in mul_range(1, padded / raw):
        i = raw * k
        lo, hi = mldsa_inner_leaf({word(padding)} + tags[i], 1, table, marks, limit, base * i)
        leaves[i ** 2] = lo
        leaves[i ** 2 * GEN] = hi
    for k in mul_range(1, pg):
        mldsa_level(tree, squares[pg / (k * GEN)])
    st = StackBuf(2)
    keccak_cells([{word(statement)}, header + {1<<64}, tree[GEN ** 2], tree[GEN ** 3]], st)
    return st[0], st[1]
"""


def program(profiles):
    g = Descriptors(profiles)
    iv = b"mldsa/inner/e192/plain-whir/v1\0\0"
    return assemble(g, digest(), row.verifier(g), linear.verifier, FAMILIES, iv, RHO, 24, 7, 16)


def assemble(g, tree, rows, wiring, names, iv, factors, last, slots, base):
    parts = [tree, rows]
    main = [f"""def verify_mldsa_leaf(raw, squares, table, marks, limit, base):
    bits = HeapBuf({last})
    enabled = HeapBuf({last-4})
    hint_decompose_bits_exponent(bits, raw * INV_GEN, {last})
    count = GEN
    n = 0
    carry = 1
    for j in unroll(0, {last}):
        b = bits[GEN ** j]
        assert b == b * b
        count *= 1 + b * (1 + GEN ** (2 ** j))
        n += (b + carry) * const(2 ** j)
        carry *= b
    assert count == raw
    n += carry * const(2 ** {last})
    seen = 0
    pg = GEN ** 4
    for j in unroll(0, {last-4}):
        seen += (1 + seen) * bits[GEN ** ({last-1} - j)]
        enabled[GEN ** ({last-5} - j)] = seen
        pg *= 1 + seen * (1 + GEN)
    padded = squares[pg]
    selector = pg * INV_GEN ** 4
    assert log(selector) < {last-3}
    stream, draws, cfg, depth = match(log(selector), range(0, {last-3}), lambda i: mldsa_load(i, pg, padded))
    assert stream[1] == n
    assert stream[GEN] == depth
    assert stream[GEN ** 2] == 1
    assert stream[GEN ** 3] == 1
    header = n + depth * const(2 ** 32)
    d0, d1 = mldsa_inner_digest(table, marks, limit, base, raw, pg, padded, header, squares, enabled)
    tabs = squares * GEN ** WIN_TAB_AT
    seed = StackBuf(13)
    keccak_cells([{word(iv[:16])}, {word(iv[16:])}, d0, d1], seed, final=0)"""]
    def replay(name, phase, old=CAP):
        parts.append(g.function("gkr_fs_"+name,phase))
        main.append(f"    {CAP} = gkr_fs_{name}({old}, stream, draws, cfg)")
    replay("product",0,"fs_ptr(seed)")
    main += [f"    meta = HeapBuf({16+7*last+sum(factors)+6})", "    gkr_product(stream, draws, meta, pg, cfg)"]
    replay("row",1)
    main.append("    gkr_row(stream, draws, meta, pg, cfg)")
    replay("columns_instance",2)
    main += ["    z_vals = HeapBuf(QKECCAK_VARS_CAP)", "    slices = HeapBuf(64)",
             f"    outs = stream * {g('out')}", f"    {CAP} = mldsa_inner_groups({CAP}, outs, GEN ** 6)",
             f"    {CAP}, cursor = mldsa_verify_keccak({CAP}, outs * GEN ** 25, pg * GEN ** {slots}, draws * {g('inst')}, outs, z_vals, slices, stream)",
             f"    assert cursor == stream * {g('keccak_end')}", "    states = HeapBuf(16)"]
    for i,name in enumerate(names):
        replay(name,3+i)
        parts.append(family(g,i,names))
        main.append(f"    m, pt, w, targets = gkr_{name}(stream, draws, pg, cfg)")
        for j,var in enumerate(("m","pt","w","targets")):
            main.append(f"    {at('states',4*i+j)} = {var}")
    replay("linear",7)
    parts.append(wiring(g))
    main.append("    gkr_linear(stream, draws, d0, d1, states, pg, bits, header, cfg)")
    replay("rings",8)
    main += [f"""    ca = draws * {g('map_a')}
    cb = draws * {g('map_b')}
    ta = ring_switch_target(stream * {g('slices_a')}, ca)
    tb = ring_switch_target(slices, cb)
    lam = draws[{g('lam')}]
    target = tb + lam * (ta + lam * stream[{g('out_of_domain_value')}])
    claim, point, onepoint, inner, yr, end = match(log(selector), range(0, {last-3}), lambda idx: mldsa_open_stacked(idx, {CAP}, target, stream[GEN ** 4], stream[GEN ** 5], stream * {g('whir')}, tabs))
    assert end == stream * {g('length')}
    coef_a = gkr_map_coeffs(ca)
    coef_b = gkr_map_coeffs(cb)
    wa = ring_switch_weight(draws * {g('lin_r')} * GEN ** 6, onepoint, coef_a, pg * GEN ** {base})
    wb = ring_switch_weight(z_vals, onepoint, coef_b, pg * GEN ** {slots+6})
    for j in unroll({slots+6}, {base}):
        wb *= onepoint[pg * GEN ** j]
    weight = mldsa_eq(point, draws * {g('out_of_domain')}, pg * GEN ** {base})
    assert claim == yr * (inner + wb + lam * (wa + lam * weight))
    return
"""]
    constants, load = g.load()
    return constants, "\n".join([load] + parts + main)
