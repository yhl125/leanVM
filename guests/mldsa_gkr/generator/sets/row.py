"""Lower the canonical Boolean templates at the row sumcheck point."""
from family import add, at
from generate_rows import programs, contiguous
from wiring import selector, intervals
from row import verifier


def prefix(start, end, limit):
    return "(" + add([selector("point", start+w, end, base << start)
                      for base, w in intervals(0, limit)]) + ")"


def mask(height, spec):
    stride = spec["stride"]
    split = stride.bit_length()-1
    assert stride == 1 << split and spec["take"] <= stride and spec["count"] << split <= 1 << height
    return prefix(0, split, spec["take"]) + " * " + prefix(split, height, spec["count"])


def emit(g):
    layout = g.layout
    regs = layout["regions"]
    rows = list(regs)[4:13]
    starts = {}
    offset = 0
    for name in rows:
        starts[name] = offset
        offset += regs[name]["columns"]
    assert offset + 11 == layout["row_openings"]
    shared = {"HINT_DECODING": starts["HINT_ENDPOINTS"], "SPARSE_CHALLENGE": offset}
    height = layout["row_log_max"]
    sums = ["def other_eval(alpha, point, columns, out):", "    power = 1"]
    leaves = ["def leaf_eval(meta, point, columns, out, pg):",
              f"    common = 1 + meta[GEN] + mldsa_position(point * GEN ** {height}, pg, const(2 ** 40))"]
    logs = []
    count = 0
    for name, r, views, ports in programs(layout["set_id"]):
        if name not in rows:
            continue
        t = regs[name]
        rho, skip = t["rho"], t["views"]
        assert skip == sum(len(contiguous(v)) for v in views.values())
        assert r.ncol == t["columns"] + skip and not r.pubsel
        refs = [at("columns", shared[name]+j) for j in range(skip)]
        refs += [at("columns", starts[name]+j) for j in range(t["columns"])]
        if r.npub:
            assert r.npub == 9
            if name == "SPARSE_CHALLENGE":
                tau = regs["SAMPLE_INDICES"]["live"]
                sums.append("    flag = 0")
                for rank in range(tau):
                    sums.append("    flag += " + selector("point", 0, rho, rank*256+256-tau+rank))
            else:
                assert name == "HINT_DECODING"
                sums.append("    flag = 1 + " + selector("point", 0, rho, 0))
            public = [at("point", j) if j < rho else "0" for j in range(8)] + ["flag"]

        def form(f):
            cols, bit = f
            return "(" + add([refs[c] if c >= 0 else public[-1-c] for c in sorted(cols)] +
                             (["1"] if bit else [])) + ")"

        terms = [f"{form(z)} + {form(x)} * {form(y)}" for z,x,y in r.ands]
        terms += [form(f) for f in r.zeros]
        terms += [f"{form(x)} * {form(y)}" for x,y in r.zprods]
        if terms:
            sums.append("    acc = 0")
            for term in terms:
                sums.extend([f"    acc += power * ({term})", "    power *= alpha"])
            sums.append(f"    {at('out',2+len(logs))} = acc")
            logs.append(rho)
            count += len(terms)
        for i,(table,_,gate,_,_,_,kind) in enumerate(layout["factors"]):
            if table != name:
                continue
            active = "1" if gate == 1 else form(contiguous(ports[gate])[0])
            fields = [str(kind << layout["shifts"][3])]
            def bits(values, shift):
                fields.extend(f"{v} * {1 << (shift+j)}" for j,v in enumerate(values))
            def coord(lo, hi, shift):
                bits([at("point",j) for j in range(lo,hi)], shift)
            if i < 5:
                bits(map(form, ports[("v","y","y","v","J")[i]]), 0)
            if i < 3:
                bits(map(form, ports[("ord","n","poly")[i]][:(8,6,3)[i]]), 23)
            if i in (0,3):
                coord(9 if i == 0 else 8, rho, 32)
            if i in (3,4):
                coord(0, min(8,rho), 23)
            if i == 5:
                coord(0,8,0)
                coord(8,rho,23)
            live = mask(rho, layout["factor_masks"][i])
            leaves.append(f"    {at('out',i)} = 1 + {live} * {active} * (common + {add(fields)})")
    assert len(logs) == 7 and max(logs) == height and count == g.schedule["constraints"]
    return "\n".join(sums + ["    return", ""] + leaves + ["    return", "",
                     verifier(g, logs, layout["product_logs"], count)])
