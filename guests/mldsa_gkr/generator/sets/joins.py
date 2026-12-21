from joins import contraction
from tables import read


def emit(g):
    sid = g.layout["set_id"]
    forward = read("forward.json", sid)
    parts = []
    for name, tag in (("butterfly","bf"), ("pointwise","pw")):
        net = read(name+".json", sid)
        assert [len(layer) for layer in net["layers"]] == g.schedule["layer_widths"][name]
        for depth in range(1, len(net["layers"])+1):
            if (tag,depth) != ("bf",4):
                parts.append(contraction(tag, net, depth, forward))
    return "\n".join(parts)
