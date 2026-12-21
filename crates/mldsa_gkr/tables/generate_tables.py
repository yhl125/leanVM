"""Translate canonical forward tables and circuit wiring to Rust."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
import subprocess

TABLES = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(TABLES))
from row_templates import derive

FAMILIES = ("butterfly", "pointwise")
KINDS = ("prod", "lin", "relay_int", "relay_in")


def read(name, set_id=44):
    p = derive(set_id)
    root = TABLES if set_id == 44 else TABLES / str(p.set_id)
    data = json.loads((root / name).read_bytes())
    if set_id != 44 and name == "forward.json":
        assert data["format"] == 2
        for coordinates in connections(data):
            coordinates[:] = [[pair["gate"], pair["source"]] for pair in coordinates]
    return data


def connections(table):
    yield table["fixed"]
    for column in table["directions"]["forward"]["columns"]:
        yield column["taps"]


def pointwise(set_id):
    """Radix-four Booth products and a carry-save reduction of the shifted residual."""
    p = derive(set_id)
    names = [f"{tag}{i}" for tag in ("A", "Z") for i in range(p.l)]
    inputs = [["public_one", 1]] + [[name, 23] for name in names + ["C", "T", "Y"]] + [["K", 26]]
    words, nodes = {}, {}
    width = 0
    for name, bits in inputs:
        words[name] = [frozenset([j]) for j in range(width, width + bits)]
        width += bits
    zero, one = frozenset(), words["public_one"][0]

    def gate(depth, z, x=zero, y=zero):
        index = width + len(nodes)
        nodes[index] = (depth, z, x, y)
        return frozenset([index])

    def product(depth, x, y, z=zero):
        if not x or not y:
            return z
        if x == one or x == y:
            return z ^ y
        if y == one:
            return z ^ x
        return gate(depth, z, x, y)

    # Subtract one so that two final carry-save words must be complements.
    cols = [[] for _ in range(51)]
    fixed = p.q ** 2 - 1
    pairs = [(words[f"Z{i}"], words[f"A{i}"], False) for i in range(p.l)]
    for digits, a, subtract in pairs + [(words["C"], words["T"], True)]:
        for lo in range(0, 23, 2):
            prev = digits[lo - 1] if lo else zero
            low, high = digits[lo], digits[lo + 1] if lo + 1 < 23 else zero
            single = low ^ prev
            double = product(1, high ^ low, one ^ single)
            neg = high ^ one if subtract else high
            for i in range(24):
                u = product(2, single, a[i]) if i < 23 else zero
                v = product(2, double, a[i-1]) if i else zero
                cols[lo + i].append(u ^ v ^ neg)
            cols[lo].append(neg)
            cols[lo + 24].append(one ^ neg)
            fixed -= 1 << (lo + 24)
    # q = 2^23 - 2^13 + 1. Complement the subtracted bits and correct their bias.
    for name, shift in (("Y", 0), ("K", 0), ("K", 23)):
        for i, bit in enumerate(words[name], shift):
            cols[i].append(one ^ bit)
            fixed -= 1 << i
    for i, bit in enumerate(words["K"], 13):
        cols[i].append(bit)
    for i, col in enumerate(cols):
        if fixed >> i & 1:
            col.append(one)

    heights = [2]
    while heights[-1] * 3 // 2 < max(map(len, cols)):
        heights.append(heights[-1] * 3 // 2)
    depth = 2
    for height in reversed(heights):
        depth += 1
        nxt = [[] for _ in cols]
        for i, col in enumerate(cols):
            bits = sorted(filter(bool, col), key=lambda b: 2 if b == one else int(max(b) < width))
            while len(bits) >= 2:
                excess = len(bits) + len(nxt[i]) - height
                if excess <= 0 and len(bits) == 2:
                    break
                x, y, *bits = bits
                z = bits.pop(0) if bits else zero
                s = x ^ y ^ z
                if s:
                    nxt[i].append(gate(depth, s) if len(s) > 1 else s)
                if i + 1 < len(cols):
                    carry = product(depth, x ^ z, y ^ z, z)
                    if carry:
                        nxt[i + 1].append(carry)
            nxt[i].extend(bits)
            assert len(nxt[i]) <= height
        cols = nxt
    for col in cols:
        a, b = (col + [zero, zero])[:2]
        gate(depth + 1, a ^ b)

    # Relay each value once through its last use, preserving creation order on ties.
    last = {}
    levels = [[] for _ in range(depth + 1)]
    for index, (level, z, x, y) in nodes.items():
        levels[level-1].append(index)
        for src in z | x | y:
            last[src] = level
    prev = {i: i for i in range(width)}
    layers = []
    for level, ids in enumerate(levels, 1):
        gates = {}
        for index in ids:
            _, z, x, y = nodes[index]
            gate_type = "prod" if x else "lin"
            gates[index] = dict(kind=gate_type, **{k: sorted(prev[v] for v in form)
                                                  for k, form in zip("zxy", (z, x, y))})
        for src, pos in prev.items():
            if last.get(src, 0) > level:
                gates[src] = dict(kind="relay_in" if src < width else "relay_int", x=[], y=[], z=[pos])
        order = sorted(gates, key=lambda v: KINDS.index(gates[v]["kind"]))
        layers.append([gates[v] for v in order])
        prev = {src: i for i, src in enumerate(order)}
    return dict(inputs=inputs, layers=layers, zero_columns=[["POINTWISE", 51]],
                terminals=list(range(51)), bit_order="least_significant_first")


def sources(set_id):
    p = derive(set_id)
    # The ring, forward butterflies and selector basis are shared by all sets.
    bf = (TABLES / "butterfly.json").read_bytes()
    forward = read("forward.json")
    order = [pow(p.zeta, int(f"{i:08b}"[::-1], 2), p.q) for i in range(1, p.n)]
    assert order == forward["directions"]["forward"]["order"] == json.loads(bf)["public_selection"]["forward"]
    forward["netlist_sha256"] = sha256(bf).hexdigest()
    # Distinguish directed edges from arrays of bytes in the public source.
    forward["format"] = 2
    for coordinates in connections(forward):
        coordinates[:] = [dict(gate=i, source=j) for i, j in coordinates]
    forward["families"] = [
        ["forward", [f"z{i}" for i in range(p.l)] + [f"t1_{i}" for i in range(p.k)]],
        ["forward", [f"w_prime_{i}" for i in range(p.k)]], ["forward", ["c"]]]
    # Extend the low index, keeping the original 24 address variables in place.
    def log(n):
        return (n - 1).bit_length()
    rows = log(p.k * p.l * 512)
    dims = {0: log(p.l * p.n) + 5, 7: log(p.k * p.n) + 3, 8: rows + 5,
            9: rows + 4, 15: log(p.k) + 3}
    lines = []
    for i, line in enumerate((TABLES / "wiring-order.txt").read_text().splitlines()):
        variables = list(map(int, line.split()))
        old = len(variables) - 24
        variables.extend(range(old, dims.get(i, old)))
        lines.append(" ".join(map(str, variables)))
    def encode(obj):
        return (json.dumps(obj, separators=(",", ":")) + "\n").encode()
    return {"butterfly.json": bf, "forward.json": encode(forward),
            "pointwise.json": encode(pointwise(set_id)), "wiring-order.txt": ("\n".join(lines) + "\n").encode()}


def rust_table(path, set_id=44):
    if set_id == 44:
        data = (TABLES / "forward.json").read_bytes()
        assert sha256(data).hexdigest() == "dadbb52b359d02195cc637a19267108faaaae25fb8fea3091cc6db0c29f725e6"
        lines = [(TABLES / "shapes.rs").read_text()]
    else:
        for name, content in sources(set_id).items():
            if (TABLES / str(set_id) / name).read_bytes() != content:
                raise ValueError("stale table " + name)
        lines = []
    table = read("forward.json", set_id)

    def const(name, ty, value):
        lines.append(f"const {name}: {ty} = {value};")

    for family in FAMILIES:
        net = read(family + ".json", set_id)
        name = family.upper()
        if set_id != 44:
            shapes = [[sum(g["kind"] == kind for g in layer) for kind in KINDS] for layer in net["layers"]]
            const(name, "&[[usize; 4]]", "&" + str(shapes))
        assert net["bit_order"] == "least_significant_first" and net["inputs"][0] == ["public_one", 1]
        assert net["terminals"] == list(range(len(net["layers"][-1])))
        assert sum(w for _, w in net["zero_columns"]) == len(net["terminals"])
        const(name + "_WORDS", "&[usize]", "&" + str([w for _, w in net["inputs"][1:]]))
        layers = []
        for gates in net["layers"]:
            forms = ["[" + ",".join("&" + str(g[k]) for k in ("z", "x", "y")) + "]" for g in gates]
            layers.append("&[\n" + ",\n".join(forms) + "]")
        const(name + "_TAPS", "&[&[Forms]]", "&[\n" + ",\n".join(layers) + "]")

    net = read("butterfly.json", set_id)
    public = net["public_selection"]
    layers = net["layers"]
    assert table["layer"] == 4 and table["predecessor_width"] == len(layers[2])
    assert all(not g["x"] and not g["y"] for g in layers[3])
    tags = [g.get("select", [0, 0]) for g in layers[3]]
    const("SELECT_TAGS", "&[[usize; 2]]", "&" + str(tags))
    coeffs = [f"({z}, {v['3']}, {v['5']})" for z, v in sorted(public["coefficients"].items(),
                                                               key=lambda kv: int(kv[0]))]
    const("COEFFICIENTS", "&[(u32, [u32; 7], [u32; 31])]", "&[" + ",\n".join(coeffs) + "]")
    const("FIXED", "&[[u16; 2]]", "&" + str(table["fixed"]))
    for direction, desc in table["directions"].items():
        assert desc["order"] == public[direction] and len(desc["slot_order_index"]) == 1024
        cols = []
        for col in desc["columns"]:
            mask = int(col["mask"], 16)
            words = [(mask >> (64 * i)) & (2**64 - 1) for i in range(4)]
            cols.append(f"({words}, &{col['taps']})")
        lines.append(f"static {direction.upper()}: Direction = Direction {{ order: &{desc['order']}, "
                     + f"slots: &{desc['slot_order_index']}, columns: &[" + ",\n".join(cols) + "] };")
    path.write_text("\n".join(lines) + "\n")


def schedule(path):
    source = read("schedule.json")
    minimum, maximum = source["min_depth"], source["max_depth"]
    assert len(source["profiles"]) == maximum - minimum + 1
    lines = []
    for key in ("min_depth", "max_depth", "stack_base", "initial_reduction", "subsequent_reduction",
                "fold_grind", "out_of_domain_grind", "query_grind", "ring_grind"):
        lines.append(f"pub const {key.upper()}: usize = {source[key]};")
    lines.append("pub const SCHEDULES: &[&[Level]] = &[")
    for profile in source["profiles"]:
        lines.append("&[")
        for columns, rate, folds, agreement, queries, (e, s) in profile:
            lines.append(f"Level {{ columns: {columns}, rate: {rate}, folds: {folds}, agreement: {agreement}, "
                         f"queries: {queries}, slack: {e}, sqrt_lower: {s} }},")
        lines.append("],")
    lines.append("];")
    lines.append("pub const QUERY_COUNTS: &[&[usize]] = &[")
    lines.extend("&" + str([level[4] for level in profile]) + "," for profile in source["profiles"])
    lines.append("];")
    path.write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--set", type=int, default=44)
    parser.add_argument("--sources", action="store_true")
    args = parser.parse_args()
    if args.sources:
        if args.set == 44:
            parser.error("legacy sources are fixed")
        for name, data in sources(args.set).items():
            (args.out / name).write_bytes(data)
    else:
        outputs = [args.out / "gates.rs"]
        rust_table(outputs[0], args.set)
        if args.set == 44:
            outputs.append(args.out / "schedule.rs")
            schedule(outputs[1])
        subprocess.run(["rustfmt", "--edition", "2024", "--config-path", TABLES.parents[2] / "rustfmt.toml",
                        *outputs], check=True)
