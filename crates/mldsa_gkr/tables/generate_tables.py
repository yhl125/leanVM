"""Translate canonical forward tables and circuit wiring to Rust."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import subprocess

TABLES = Path(__file__).resolve().parent
FAMILIES = ("butterfly", "pointwise")


def read(name):
    return json.loads((TABLES / name).read_bytes())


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
    out = Path(sys.argv[1])
    rust_table(out / "gates.rs")
    schedule(out / "schedule.rs")
    subprocess.run(["rustfmt", "--edition", "2024", "--config-path", TABLES.parents[2] / "rustfmt.toml",
                    out / "gates.rs", out / "schedule.rs"], check=True)
