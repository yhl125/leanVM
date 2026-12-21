"""Emit the four data-parallel circuit reductions."""
from tables import FAMILIES
from schedule import Layer

def at(name, i):
    return f"{name}[GEN ** {i}]"


def add(terms):
    return " + ".join(terms) or "0"


def family(g, i, names=FAMILIES):
    s = g.rows[0]
    k, start, terminal, layers, split, _ = s.families[i]
    width = layers[0].width
    b = (width-1).bit_length()
    lines = [f"def gkr_{names[i]}(stream, draws, pg, cfg):", f"    start = draws * {g(lambda r: r.families[i][1])}",
             "    mu = gkr_basis(start, 4)", "    pack = start * GEN ** 4",
             f"    a = gkr_basis(start * pg * GEN ** {k-s.p}, {b})", "    claim = 0",
             f"    for j in unroll(0, {width}):", "        claim += a[GEN ** j]",
             f"    assert claim == stream[{g(lambda r: r.families[i][2])}]"]
    lines.append(f"    kp = pg * GEN ** {k-s.p-4}")
    prior = None
    for j, layer in enumerate(layers):
        def current(r):
            return r.families[i][3][j]
        if isinstance(layer, Layer):
            typ = "bf" if i < 3 else "pw"
            bits = (layer.width-1).bit_length()
            lines.extend([f"    ch = draws * {g(lambda r: current(r).embed)}", "    local = ch * GEN * kp"])
            if prior is None:
                scale = f"gkr_inner(gkr_live_basis(local, {bits}, {width}), a, {width})"
            else:
                selector = ", u" if (typ, prior) == ("bf", 5) else ""
                scale = f"{typ}_join_{prior}(w, beta, local{selector})"
            lines += [f"    scale = {scale}",
                      f"    claim, mu, pack, w, beta = gkr_fixed(claim, mu, pack, scale, "
                      f"stream * {g(lambda r: current(r).product)}, ch, kp, {bits})"]
            prior = layer.depth
            if prior == 1:
                lines.append(f"    a = {typ}_join_1(w, beta)")
        else:
            lines += [f"    u = draws * {g(lambda r: current(r)[1])}",
                      f"    claim = gkr_norm(claim, pack * INV_GEN ** 4 * pg, stream * {g(lambda r: current(r)[0])}, u, GEN ** 10)",
                      f"    pack = mldsa_replace(pack, u, pg * INV_GEN ** 4, GEN ** {k-s.p-10}, pg * GEN ** {k-s.p-4})"]
    if split is not None:
        lines += [f"    weights = gkr_basis(pack * pg * GEN ** 3, 3)", f"    targets = stream * {g(lambda r: r.families[i][4])}",
                  "    assert claim == gkr_dot(weights, targets, GEN ** 8)"]
    else:
        lines += ["    targets = HeapBuf(1)", "    targets[1] = claim"]
    return "\n".join(lines + ["    return mu, pack, a, targets", ""])
