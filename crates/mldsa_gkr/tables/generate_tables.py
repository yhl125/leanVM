"""Translate canonical forward tables and circuit wiring to Rust."""
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import sys
import subprocess

TABLES = Path(__file__).resolve().parent
FAMILIES = ("butterfly", "pointwise")


def read(name):
    return json.loads((TABLES / name).read_bytes())


def transpose_layout():
    """Return the traversal of each layer, its mask offset and the encoded field addresses."""
    cells = []
    layers = []
    for family in FAMILIES:
        net = read(family + ".json")
        width = sum(bits for _, bits in net["inputs"])
        for depth, layer in enumerate(net["layers"], 1):
            if (family, depth) != ("butterfly", 4):
                rows = [[[], [], []] for _ in range(width)]
                for gate_id, gate in enumerate(layer):
                    for k, port in enumerate(("z", "x", "y")):
                        for source in gate[port]:
                            rows[source][k].append(gate_id)
                groups = defaultdict(list)
                for index, row in enumerate(rows):
                    groups[tuple(map(len, row))].append([index, *row[0], *row[1], *row[2]])
                runs = []
                for arities, group in groups.items():
                    runs.append((len(cells), len(group), *arities))
                    cells.extend(entry for row in group for entry in row)
                layers.append((family, depth, width, runs))
            width = len(layer)
    masks_start = len(cells)
    for column in read("forward.json")["directions"]["forward"]["columns"]:
        mask = int(column["mask"], 16)
        cells.extend(16 * group + ((mask >> (4 * group)) & 15) for group in range(64))

    powers = [1]
    for _ in range(max(cells)):
        value = powers[-1]
        powers.append(((value << 1) & (2**64 - 1)) ^ (0x1b if value >> 63 else 0))
    return layers, masks_start, b"".join(powers[index].to_bytes(16, "little") for index in cells)


def rust_table(path):
    data = (TABLES / "forward.json").read_bytes()
    assert sha256(data).hexdigest() == "dadbb52b359d02195cc637a19267108faaaae25fb8fea3091cc6db0c29f725e6"
    table = json.loads(data)
    lines = [(TABLES / "shapes.rs").read_text()]

    def const(name, ty, value):
        lines.append(f"const {name}: {ty} = {value};")

    for family in FAMILIES:
        net = read(family + ".json")
        name = family.upper()
        assert net["bit_order"] == "least_significant_first" and net["inputs"][0] == ["public_one", 1]
        assert net["terminals"] == list(range(len(net["layers"][-1])))
        assert sum(w for _, w in net["zero_columns"]) == len(net["terminals"])
        const(name + "_WORDS", "&[usize]", "&" + str([w for _, w in net["inputs"][1:]]))
        layers = []
        for gates in net["layers"]:
            forms = ["[" + ",".join("&" + str(g[k]) for k in ("z", "x", "y")) + "]" for g in gates]
            layers.append("&[\n" + ",\n".join(forms) + "]")
        const(name + "_TAPS", "&[&[Forms]]", "&[\n" + ",\n".join(layers) + "]")

    net = read("butterfly.json")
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
        for columns, rate, folds, agreement, queries, witnesses in profile:
            triples = ", ".join(f"({m}, {degree}, {aux})" for m, degree, aux in witnesses)
            lines.append(f"Level {{ columns: {columns}, rate: {rate}, folds: {folds}, agreement: {agreement}, "
                         f"queries: {queries}, witnesses: &[{triples}] }},")
        lines.append("],")
    lines.append("];")
    lines.append("pub const QUERY_COUNTS: &[&[usize]] = &[")
    lines.extend("&" + str([level[4] for level in profile]) + "," for profile in source["profiles"])
    lines.append("];")
    path.write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    out = Path(sys.argv[1])
    rust_table(out / "gates.rs")
    schedule(out / "schedule.rs")
    subprocess.run(["rustfmt", "--edition", "2024", "--config-path", TABLES.parents[2] / "rustfmt.toml",
                    out / "gates.rs", out / "schedule.rs"], check=True)
    _, _, wiring = transpose_layout()
    assert sha256(wiring).hexdigest() == "94ea4005eb9fcb4ff87498c7d7438e586d93282313f89ef4e8768bef6276b7d1"
    (out / "transposes.bin").write_bytes(wiring)
