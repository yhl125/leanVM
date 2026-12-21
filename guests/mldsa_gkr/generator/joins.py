"""Contract each public circuit layer with the next live basis."""
from collections import defaultdict
from functools import reduce
from tables import circuits


class Form:
    def __init__(self, name, args):
        self.lines = [f"def {name}({args}):"]
        self.shared = {}

    def bind(self, expression):
        if expression not in self.shared:
            var = f"v{len(self.shared)}"
            self.lines.append(f"    {var} = {expression}")
            self.shared[expression] = var
        return self.shared[expression]

    def add(self, terms):
        return reduce(lambda a, b: self.bind(f"{a} + {b}") if a != "0" else b,
                      (v for v in terms if v != "0"), "0")

    def mul(self, x, y):
        if "0" in (x, y):
            return "0"
        if "1" in (x, y):
            return y if x == "1" else x
        return self.bind(f"{x} * {y}")

    def basis(self, pointer, width):
        def half(begin, end):
            out = ["1"]
            for b in range(begin, end):
                x = self.bind(f"{pointer}[GEN ** {b}]")
                out = [self.mul(y, z) for y in (self.add(["1", x]), x) for z in out]
            return out

        bits = (width - 1).bit_length()
        low, high = half(0, bits // 2), half(bits // 2, bits)
        return [self.mul(high[i // len(low)], low[i % len(low)]) for i in range(width)]

    def dot(self, pairs, a, b):
        # Group along the smaller support, sharing each outside multiplier.
        x, y = defaultdict(list), defaultdict(list)
        for i, j in pairs:
            x[i].append(b[j])
            y[j].append(a[i])
        groups, outside = (x, a) if len(x) <= len(y) else (y, b)
        return self.add(self.mul(outside[k], self.add(v)) for k, v in groups.items())

    def select(self, a, b, t):
        fw = t["directions"]["forward"]
        slots = fw["slot_order_index"]
        assert len(slots) == 1024 and max(slots) == 254 and t["predecessor_width"] == len(b)
        buckets = [[] for _ in range(255)]
        for idx, weight in zip(slots, self.basis("u", 1024), strict=True):
            buckets[idx].append(weight)
        bins = [self.add(items) for items in buckets]
        sums = [self.dot(t["fixed"], a, b)]
        for column in fw["columns"]:
            mask = int(column["mask"], 16)
            assert mask >> 255 == 0
            # Fixed six-bit subsets are common subexpressions across mask columns.
            coef = self.add(self.add(bins[j] for j in range(i, min(i + 6, 255)) if mask >> j & 1)
                            for i in range(0, 255, 6))
            sums.append(self.mul(coef, self.dot(column["taps"], a, b)))
        return self.add(sums)


def contraction(tag, net, depth, forward=None):
    gates = net["layers"][depth - 1]
    selector = tag == "bf" and depth == 5
    width = len(net["layers"][depth-2]) if depth > 1 else sum(w for _, w in net["inputs"])
    args = "left, beta" + (", right" if depth > 1 else "") + (", u" if selector else "")
    f = Form(f"{tag}_join_{depth}", args)
    a = f.basis("left", len(gates))
    ports = [[(i, j) for i, gate in enumerate(gates) for j in gate[key]] for key in "zxy"]
    factors = ["1", "beta", f.mul("beta", "beta")]
    if selector or depth == 1:
        # Only the boundary and the nonuniform selector require actual predecessor weights.
        rows = [[] for _ in range(width)]
        for port, factor in zip(ports, factors):
            for i, j in port:
                rows[j].append(f.mul(factor, a[i]))
        weights = [f.add(row) for row in rows]
        if selector:
            value = f.select(weights, f.basis("right", len(net["layers"][2])), forward or circuits()[2])
        else:
            f.lines.append(f"    out = HeapBuf({width})")
            f.lines.extend(f"    out[GEN ** {j}] = {v}" for j, v in enumerate(weights))
            value = "out"
    else:
        b = f.basis("right", width)
        value = f.add(f.mul(x, f.dot(port, a, b)) for x, port in zip(factors, ports))
    return "\n".join([*f.lines, f"    return {value}", ""])


def emit():
    joins = [contraction(tag, net, d)
             for tag, net in zip(("bf", "pw"), circuits()[:2], strict=True)
             for d in range(1, len(net["layers"]) + 1) if (tag, d) != ("bf", 4)]
    assert len(joins) == 21
    return "\n".join(joins)
