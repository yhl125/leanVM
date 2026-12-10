"""Emit the four data-parallel circuit reductions."""
from tables import FAMILIES, circuits
from schedule import Layer

def at(name, i):
    return f"{name}[GEN ** {i}]"


def add(terms):
    return " + ".join(terms) or "0"


def family(p, s, i):
    k, start, terminal, layers, split, _ = s.families[i]
    width = layers[0].width
    b = (width-1).bit_length()
    lines = [f"def gkr_{FAMILIES[i]}(stream, draws, table):", f"    start = draws * GEN ** {start}",
             "    mu = gkr_basis(start, 4)", "    pack = start * GEN ** 4",
             f"    a = gkr_basis(start * GEN ** {k}, {b})", "    claim = 0",
             f"    for j in unroll(0, {width}):", "        claim += a[GEN ** j]",
             f"    assert claim == {at('stream',terminal)}"]
    for layer in layers:
        if isinstance(layer, Layer):
            typ = "bf" if i < 3 else "pw"
            lines += [f"    claim, mu, pack, w, beta = gkr_fixed(claim, mu, pack, a, stream * GEN ** {layer.product}, "
                      f"draws * GEN ** {layer.embed}, {k-4}, {(layer.width-1).bit_length()}, {layer.width})",
                      f"    a = {typ}_transpose_{layer.depth}(w, beta, table)"]
        else:
            msg, u = layer
            name = "gkr_selection"
            lines += [f"    u = draws * GEN ** {u}", f"    claim = gkr_norm(claim, pack * GEN ** {p-4}, stream * GEN ** {msg}, u, GEN ** 10)",
                      f"    a = {name}(a, u, table)", f"    selected = HeapBuf({k-4})"]
            for j in range(k-4):
                src = at("u",j-(p-4)) if p-4 <= j < p-4+10 else at("pack",j)
                lines.append(f"    {at('selected',j)} = {src}")
            lines.append("    pack = selected")
    if split is not None:
        lines += [f"    weights = gkr_basis(pack * GEN ** {p-4+7}, 3)", f"    targets = stream * GEN ** {split}",
                  "    assert claim == gkr_dot(weights, targets, GEN ** 8)"]
    else:
        lines += ["    targets = HeapBuf(1)", "    targets[1] = claim"]
    return "\n".join(lines + ["    return mu, pack, a, targets", ""])
