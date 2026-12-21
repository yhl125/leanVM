"""Render set-specific gates, ports, bit addresses and fixed transcript groups."""
from hashlib import sha256
from itertools import groupby
import json
from pathlib import Path
import re
import sys

from profiles import PINS

C = Path("crates/mldsa_gkr")
M = Path("formal/Proofs/mldsa_gkr/MldsaGkr")
sys.path.insert(0, str(C / "tables"))
from generate_tables import read
import generate_rows


def inputs(sid):
    raw = (C / f"profiles/{sid}/schedule.json").read_bytes()
    assert sha256(raw).hexdigest() == PINS[sid]
    s = json.loads(raw)
    raw = (C / f"generated/{sid}/layout.json").read_bytes()
    assert sha256(raw).hexdigest() == s["layout_sha256"]
    l = json.loads(raw)
    assert l["set_id"] == s["set_id"] == sid
    assert l["opening"] == s["opening"] and s["stack_base"] == l["base"] == 17
    return l, s


def literal(x):
    if isinstance(x, tuple):
        return "(" + ", ".join(map(literal, x)) + ")"
    if isinstance(x, list):
        return "[" + ", ".join(map(literal, x)) + "]"
    return json.dumps(x)


def layers(net):
    for layer in net["layers"]:
        yield [(g["z"], g["x"], g["y"]) for g in layer]


def common(sid, widths):
    # The shared selection layer and the shared butterfly must use these exact literals.
    src = (M / "Verifier/Data.lean").read_text()
    def same(name, value):
        row = re.search(rf"^def {name} : .*? := (.*)$", src, re.M)
        assert row and row[1] == literal(value), name
    f = read("forward.json", sid)
    fw = f["directions"]["forward"]
    same("forward", fw["order"])
    same("slotOrder", fw["slot_order_index"])
    same("fixed", list(map(tuple, f["fixed"])))
    same("selectionColumns", [(int(c["mask"], 16), list(map(tuple, c["taps"]))) for c in fw["columns"]])
    net = read("butterfly.json", sid)
    same("butterflyInputs", sum(w for _, w in net["inputs"]))
    assert list(map(len, net["layers"])) == widths
    for i, layer in enumerate(layers(net)):
        same("butterfly" + str(i), layer)


def groups(l, s, row):
    # Yield one width per boundary followed by draws. A query is not a boundary.
    p = row["p"]
    yield 0, 17 + p
    yield 0, 1
    for i, r in enumerate(l["product_logs"]):
        for j in range(p + r):
            yield from [(0, 1)] * j
            yield 0, 1 + (p + l["row_log_max"] + 1 if i == 5 and j + 1 == p + r else 0)
    yield from [(0, 1)] * (p + l["row_log_max"])
    h = p + l["keccak"]["slots"].bit_length() - 1
    yield 0, h
    yield 0, 6
    for i in range(12):
        yield from [(0, 1)] * (1 + h - 3 + 11)
        yield 0, 2 if i == 11 else 1
    yield from [(0, 1)] * (h + 6)
    for i, log in enumerate(l["family_logs"]):
        widths = s["layer_widths"]["pointwise" if i == 3 else "butterfly"]
        yield 0, p + log + (widths[-1] - 1).bit_length()
        for j, width in reversed(list(enumerate(widths))):
            if i < 3 and j == 3:
                yield from [(0, 1)] * 10
            else:
                yield from [(0, 1)] * (1 + p + log - 4 + (width - 1).bit_length())
                yield 0, 1 + (p + 21 if i == 3 and j == 0 else 0)
    yield from [(0, 1)] * (p + 23)
    yield 0, 33
    for v in row["levels"]:
        yield from [(0, 1)] * v["folds"]
        if v["columns"] > 5:
            yield 0, v["columns"]
            yield 17, v["draws"] + 1
        else:
            yield 17, v["draws"]
            yield from [(0, 1)] * v["columns"]


def generate():
    out = ["import MldsaGkr.Verifier.Data", "import MldsaGkr.Profiles.Schedule",
           "", "namespace MldsaGkr.Verifier.Sets.Data", "open MldsaGkr.Profiles (Variant layout)",
           "set_option maxRecDepth 100000", "set_option maxHeartbeats 8000000",
           "", "abbrev RowTemplate := MldsaGkr.Verifier.Data.RowTemplate",
           "abbrev productRhos (v : Variant) := (layout v).productLogs",
           "abbrev thetaExponents (v : Variant) := List.range (layout v).linearItems"]
    for name in ("slotOrder", "forward", "fixed", "selectionColumns", "butterfly", "butterflyInputs"):
        out.append(f"abbrev {name} := MldsaGkr.Verifier.Data.{name}")
    fixed = ["import MldsaGkr.Profiles.Types", "", "namespace MldsaGkr.Verifier.Sets.Data",
             "open MldsaGkr.Profiles (Variant)", "",
             "def runs : Variant → Nat → List (Nat × Nat × Nat)"]
    for sid in (65, 87):
        l, s = inputs(sid)
        common(sid, s["layer_widths"]["butterfly"])
        out.append(f"\nnamespace Dsa{sid}\n")
        def emit(name, typ, data):
            out.append(f"def {name} : {typ} := {literal(data)}\n")
        net = read("pointwise.json", sid)
        assert list(map(len, net["layers"])) == s["layer_widths"]["pointwise"]
        assert sum(w for _, w in net["inputs"]) == l["pointwise"]["inputs"]
        emit("pointwiseInputs", "Nat", l["pointwise"]["inputs"])
        names = []
        for i, layer in enumerate(layers(net)):
            names.append(f"layer{i}")
            emit(names[-1], "List (List Nat × List Nat × List Nat)", layer)
        out.append("def pointwise := [" + ", ".join(names) + "]\n")
        rows = read("row_templates.json", sid)
        assert rows == json.loads(generate_rows.source(sid))
        assert rows["padding"] == l["padding"] and rows["tags"] == l["tags"]
        regions = l["regions"]
        tables = list(regions)[4:13]
        assert [tables.index(t[0]) for t in l["factors"]] == [2, 3, 6, 8, 4, 0]
        assert [regions[t[0]]["rho"] for t in l["factors"]] == l["product_logs"]
        emit("rowRhos", "List Nat", [regions[k]["rho"] for k in tables])
        emit("bases", "List Nat", [r["first"] for r in regions.values()])
        emit("wiringDimensions", "List Nat", l["dimensions"])
        emit("members", "List (List Nat)", l["members"])
        emit("kindShift", "Nat", l["shifts"][3])
        stem = f"dsa{sid}/".encode()
        emit("stem", "Nat", int.from_bytes(stem, "little"))
        iv = stem + b"inner/e192/plain-whir/v1\0\0"
        assert len(iv) == 32
        emit("iv", "List UInt64", [int.from_bytes(iv[i:i+8], "little") for i in range(0, 32, 8)])
        names = []
        for i, k in enumerate(tables):
            a, t = regions[k], rows["rows"][k]
            assert t["columns"] == a["columns"] + a["views"] and not t["select"]
            def form(f):
                cols, bit = f
                return bool(bit), [c if c >= 0 else t["columns"] + ~c for c in cols]
            vals = [k, t["columns"], a["views"],
                    [(key, list(map(form, fs))) for key, fs in t["ports"].items()],
                    [(o[0][0], form(x), form(y)) for o, x, y in t["gates"]],
                    list(map(form, t["zeros"])), [(form(x), form(y)) for x, y in t["products"]]]
            names.append(f"row{i}")
            out.append(f"def row{i} : RowTemplate := ⟨" + ", ".join(map(literal, vals)) + "⟩\n")
        out += ["def rowTemplates := [" + ", ".join(names) + "]", f"\nend Dsa{sid}\n"]
        for r in s["rows"][:9]:
            seq = list(groups(l, s, r))
            assert sum(k for _, k in seq) == r["verifier"]["draws"]
            runs = [(w, k, len(list(g))) for (w, k), g in groupby(seq)]
            fixed.append(f'  | .dsa{sid}, {r["p"]} => {literal(runs)}')
    for name in ("pointwiseInputs", "pointwise", "rowRhos", "bases", "wiringDimensions",
                 "members", "kindShift", "stem", "iv", "rowTemplates"):
        out.append(f"def {name} (v : Variant) := match v with\n  | .dsa65 => Dsa65.{name}\n  | .dsa87 => Dsa87.{name}\n")
    fixed += ["  | _, _ => []", ""]
    return {f: "\n".join(lines + ["end MldsaGkr.Verifier.Sets.Data", ""]).encode()
            for f, lines in [("Data.lean", out), ("FixedTables.lean", fixed)]}
