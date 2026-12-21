"""Emit the public linear wiring sumcheck."""
from itertools import groupby
from family import add, at
from tables import RELATION_TABLES, MEMBERS, layout, BOUNDARY_PORTS
import wiring as inner

# Stage and auxiliary planes leave 8 and 7 low address bits free. Splitting
# at bit 12 lets shifted column runs reuse the same weighted low sums.
SPLIT = 12


def plane(base):
    assert base % 256 == 0
    return f"({at('high',base >> SPLIT)} * {at('b8',(base % (1 << SPLIT)) >> 8)})"


def raw_pk():
    # For h=0, coefficient c=j+128*side. Each member and side starts on a 256-bit boundary.
    lines = ["def gkr_raw_pk(w, ordinal, low):", "    parts = HeapBuf(5)"]
    for block in range(5):
        lines.append("    total = 0")
        for bit in range(10):
            pairs = [(j,(10*j+bit)%256) for j in range(128) if (10*j+bit)//256 == block]
            terms = [f"{at('ordinal',j)} * {at('low',z)}" for j,z in pairs]
            lines.append(f"    total += {at('w',bit)} * ({add(terms)})")
        lines.append(f"    {at('parts',block)} = total")
    return "\n".join(lines + ["    return parts", ""])


def boundary(fam, planes=None, members_by_family=MEMBERS, ports=BOUNDARY_PORTS, first=660, tau=39):
    stages, quot, cols, raw = planes or layout()
    k = len(members_by_family[1])
    l = len(members_by_family[0]) - k
    last = l + 2*k
    lines = [f"def gkr_boundary_{fam}(mu, pack, w, targets, rp, ro, b8, b7, high, scale, pg):",
             "    low = gkr_basis(rp, 4)", "    pos = gkr_dot(mu, low, GEN ** 16)",
             "    low_end = pg * INV_GEN ** 4", "    local = pack * low_end", "    musum = 0", "    for j in unroll(0, 16):",
             "        musum += mu[GEN ** j]", "    pos *= mldsa_eq(pack, rp * GEN ** 4, low_end)",
             "    weight = 0", "    rhs = 0"]
    low_sums = {}

    def blocks(weights, start, bases, basis, rho):
        terms = []
        for hi, group in groupby(enumerate(bases, start), lambda pair: pair[1] >> SPLIT):
            pairs = []
            for i, base in group:
                assert base % (1 << rho) == 0
                pairs.append((i, (base % (1 << SPLIT)) >> rho))
            key = weights, basis, tuple(pairs)
            if key not in low_sums:
                name = f"run_{len(low_sums)}"
                lines.append(f"    {name} = " + add([f"{at(weights,i)} * {at(basis,j)}" for i,j in pairs]))
                low_sums[key] = name
            terms.append(f"{at('high',hi)} * {low_sums[key]}")
        return "(" + add(terms) + ")"

    if fam == 3:
        bits = (quot[1]-quot[0]).bit_length()-9
        lines += [f"    rows = gkr_basis(local * GEN ** 8, {bits})"]
        for i in range(1 << bits):
            vals = []
            if i < k:
                for j in range(l):
                    vals.append(blocks("w", 1+23*j, [o+256*(l*i+j) for o in cols["SAMPLER_OUTPUT"]], "b8", 8))
                    vals.append(blocks("w", 1+23*(l+j), stages[j][7][0], "b8", 8))
                for j,pi in enumerate((last,l+k+i,l+i), 2*l):
                    vals.append(blocks("w", 1+23*j, stages[pi][7][0], "b8", 8))
            vals.append(blocks("w", 1+23*(2*l+3), [o+256*i for o in quot], "b8", 8))
            lines.append(f"    weight += {at('rows',i)} * ({add(vals)})")
        lines += [f"    weight *= {at('scale',first+24)} * ({inner.eq_points('local','ro',8)})",
                  f"    rhs = {at('scale',first+24)} * (targets[1] + w[1] * musum)"]
    else:
        members = members_by_family[fam]
        lines += [f"    member = gkr_basis(local * GEN ** 10, {(len(members)-1).bit_length()})",
                  f"    ord_eq = {inner.eq_points('local','ro',7)}"]
        if fam == 0:
            lines += ["    ordinal = gkr_basis(local, 7)", "    low = gkr_basis(ro, 8)",
                      "    raw0 = gkr_raw_pk(w * GEN ** 14, ordinal, low)",
                      "    raw1 = gkr_raw_pk(w * GEN ** 37, ordinal, low)"]
        for h in range(8):
            d = 7-h
            sc = at("scale",first+fam*8+h)
            lines += [f"    rhs += {sc} * ({at('targets',h)} + w[1] * musum)",
                      "    insert = " + inner.prod(f"(1 + {at('local',j)} + {at('ro',j+int(j>=d))})" for j in range(7)),
                      f"    side0 = insert * (1 + {at('ro',d)})", f"    side1 = insert * {at('ro',d)}"]
            for j,pi in enumerate(members):
                base, aux = stages[pi][h]
                lines.append("    val = ord_eq * " + blocks("w", 93, aux, "b7", 7))
                for side in range(2):
                    start = 1+23*side
                    terms = [blocks("w", start+46, base, "b8", 8)]
                    if h > 0:
                        terms.append(blocks("w", start, stages[pi][h-1][0], "b8", 8))
                    elif l+k <= pi < last:
                        off = raw[0]+256+10*(256*(pi-l-k)+128*side)
                        assert off%256 == 0
                        raw_sum = blocks(f"raw{side}", 0, range(off,off+5*256,256), "b8", 8)
                        lines.append(f"    val += {raw_sum}")
                    else:
                        name,port,offset = (("RESPONSE","zc",256*pi) if pi < l else
                                            ("ROUNDING","r",256*(pi-l)) if pi < l+k else ("SPARSE_CHALLENGE","cur",256*tau))
                        views, row = ports[name]
                        for bit in range(23):
                            if pi == last and 0 < bit < 13:
                                continue
                            index = int(bit >= 13) if pi == last else bit
                            columns, const = row[port][index]
                            addr = [cols[name][col-views]+offset for col in sorted(columns)]
                            assert all(col>=views for col in columns) and all(o%256==0 for o in addr)
                            if addr:
                                terms.append(f"{at('w',start+bit)} * ({add([plane(o) for o in addr])})")
                            if const:
                                lines.append(f"    rhs += {sc} * {at('member',j)} * musum * {at('w',start+bit)}")
                    lines.append(f"    val += side{side} * ({add(terms)})")
                lines.append(f"    weight += {sc} * {at('member',j)} * val")
    return "\n".join(lines + ["    return weight * pos, rhs", ""])


def openings():
    columns = layout()[2]
    routes = [(rho,0,base) for t,rho,_ in RELATION_TABLES for base in columns[t]]
    routes += [(6,8,base) for base in columns["SAMPLE_INDICES"]]
    assert len(routes) == 615
    return opening_routes(routes, 22)


def opening_routes(routes, address_bits):
    lines = ["def gkr_openings(ro, rowpoint, theta):", "    total = 0"]
    for (rho,start,delta), run in groupby(enumerate(routes), lambda kv:(kv[1][0],kv[1][1],(kv[1][2]>>kv[1][0])-kv[0])):
        ids = [j for j,_ in run]
        lines.append("    val = 0")
        for base, width in inner.intervals(ids[0]+delta, ids[-1]+delta+1):
            fixed = inner.selector("ro",rho+width,address_bits,base<<rho)
            varying = inner.prod(f"(1 + {at('ro',rho+k)} * (1 + theta ** {1<<k}))" for k in range(width))
            lines.append(f"    val += theta ** {45+base-delta} * ({fixed}) * ({varying})")
        lines.append(f"    total += val * ({inner.eq_points('rowpoint','ro',rho,start)})")
    return "\n".join(lines + ["    return total", ""])


def verifier(g):
    parts = [inner.bdd(), inner.word_forms(), openings(), raw_pk()]
    parts.extend(boundary(i) for i in range(4))
    return finish(g, parts, 615, 14, 22, 12)


def finish(g, parts, count, height, address_bits, block):
    assert (count+69) % block == 0
    lines = ["def gkr_linear(stream, draws, d0, d1, states, pg, bits, header, cfg):",
             f"    end = pg * GEN ** {address_bits}", "    chain = HeapBuf(end * GEN)",
              f"    tau = draws * {g('lin_tau')}", "    theta = tau[pg * GEN ** 20]",
             f"    scale = HeapBuf({count+70})", "    scale[1] = 1", f"    for i in mul_range(1, GEN ** {(count+69)//block}):",
             f"        block = scale * i ** {block}", "        power = block[1]",
             f"        for j in unroll(0, {block}):", "            power *= theta", "            block[GEN ** (j+1)] = power", f"    r = draws * {g('lin_r')}", "    rp = r * GEN ** 6",
             # The 24-bit incidence/word evaluator runs on the zero extension of the GKR address.
             "    ro = HeapBuf(24)", "    for j in unroll(0, 6):", "        ro[GEN ** j] = r[GEN ** j]",
             f"    for j in unroll(6, {address_bits}):", f"        ro[GEN ** j] = r[GEN ** j * pg]",
             *(f"    ro[GEN ** {j}] = 0" for j in range(address_bits,23)), "    ro[GEN ** 23] = 0", "    family, rhs = inner_families(tau, ro, theta)",
             "    tp = tau * GEN ** 20", f"    weight = family * (mldsa_eq(tp, rp, pg))",
             f"    rowpoint = draws * {g('row_r')}", "    op = gkr_openings(ro, rowpoint, theta)",
             f"    weight += op * (mldsa_eq(rowpoint * GEN ** {height}, rp, pg))",
             f"    rhs += gkr_inner(scale * GEN ** 45, stream * {g('columns')}, {count})",
             f"    words, constant = inner_words(tau, draws * {g('inst')}, theta, ro, rp, d0, d1, pg, bits, header)",
             "    rhs += constant",
             f"    rhs += gkr_dot(scale * GEN ** 19, stream * {g('out')}, GEN ** 25)",
             "    wb = " + inner.prod(f"(1 + {at('ro',i)} * (1 + GEN ** {1<<i}))" for i in range(6)),
             "    weight += wb * words", f"    b8 = gkr_basis(ro * GEN ** 8, {SPLIT-8})",
             f"    b7 = gkr_basis(ro * GEN ** 7, {SPLIT-7})", f"    high = gkr_basis(ro * GEN ** {SPLIT}, {address_bits-SPLIT})"]
    for i in range(4):
        ptrs = ", ".join(at("states",i*4+j) for j in range(4))
        lines += [f"    left, right = gkr_boundary_{i}({ptrs}, rp, ro, b8, b7, high, scale, pg)", "    weight += left", "    rhs += right"]
    lines += [f"    q = stream * {g('lin_round')}", "    chain[1] = rhs", "    for j in mul_range(1, end):",
              "        x = r[j]", "        quadratic_term = q[j ** 2 * GEN]",
              "        chain[j * GEN] = q[j ** 2] + x * (chain[j] + (1 + x) * quadratic_term)",
              "    eq = gkr_basis(ro, 6)", f"    val = gkr_dot(eq, stream * {g('slices_a')}, GEN ** 64)",
              "    assert weight * val == chain[end]", "    return", ""]
    return "\n".join(parts + lines)
