"""Emit the shared leaf verifier from the canonical inner schedule and public tables."""
import argparse
from hashlib import sha256
from itertools import accumulate
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
GUEST = HERE.parent
ROOT = HERE.parents[2]
PROFILE = ROOT / "crates" / "aggregation" / "src" / "leaf_profile.rs"

from proof import program, word
from tables import TABLES, read
from joins import emit

SYMBOL = re.compile(r"\b[A-Za-z_]\w*\b")
DEFINITION = re.compile(r"(?m)^(?:@inline\n)?def (\w+)\(|^(\w+)\s*=")
FIELD_MASK = (1 << 64) - 1
WINDOW = 6
STACK_BITS = 2_753_663


def base_mul(left, right):
    result = 0
    while right:
        if right & 1:
            result ^= left
        left = ((left << 1) & FIELD_MASK) ^ (0x1B if left >> 63 else 0)
        right >>= 1
    return result


def base_inverse(value):
    result = 1
    for bit in range(64):
        if bit != 0:
            result = base_mul(result, value)
        value = base_mul(value, value)
    return result


def subspace_tables(maximum):
    roots = [1]
    layer = [1 << bit for bit in range(1, maximum + 1)]
    for _ in range(maximum):
        root = roots[-1]
        layer = [base_mul(value, value ^ root) for value in layer]
        roots.append(layer.pop(0))
    inverses = [base_inverse(root) for root in roots]
    assert all(base_mul(root, inverse) == 1 for root, inverse in zip(roots, inverses))
    return (
        [value for end in range(1, len(roots) + 1) for value in roots[:end]],
        [value for end in range(1, len(inverses) + 1) for value in inverses[:end]],
    )


def level0_lanes(schedule, depth):
    # The level-0 lanes the native verifier reads per leaf (`proof.rs`: the stack's occupied
    # words in whole lanes of 2^columns words), and the leaf's words, one a lane.
    columns, _, folds, *_ = schedule["profiles"][depth - schedule["min_depth"]][0]
    assert columns + folds == schedule["stack_base"] + depth
    words = schedule.get("words", (STACK_BITS + 63) // 64) << depth
    return (words + (1 << columns) - 1) >> columns, 1 << folds


def opening_constants(profile, schedule, depth):
    # A level-0 leaf image is leaf_words - lanes zeros, then the transmitted row (`transcript.rs`,
    # `merkle`). The guest bakes the zeros in: 21 of 64 words at every depth of the schedule.
    if "opening" in schedule:
        lanes = schedule["opening"]["live_lanes"]
    else:
        lanes = 43
    for every in range(schedule["min_depth"], schedule["max_depth"] + 1):
        assert level0_lanes(schedule, every) == (lanes, 64)
    lanes, leaf_words = level0_lanes(schedule, depth)
    assert leaf_words - lanes == schedule.get("opening", {}).get("zero_lanes", 21)
    columns = [row[0] for row in profile]
    rates = [row[1] for row in profile]
    folds = [row[2] for row in profile]
    queries = [row[4] for row in profile]
    path_heights = [col + rate for col, rate in zip(columns, rates)]
    caps = []
    for count, height in zip(queries, path_heights):
        near = min(height, max(2, (count - 1).bit_length() - WINDOW + 1))
        caps.append(height - (height - near) // WINDOW * WINDOW)
    per_draw = [192 // height for height in path_heights]
    draws = [(count + per - 1) // per for count, per in zip(queries, per_draw)]
    positions = list(accumulate((d * per for d, per in zip(draws, per_draw)), initial=0))
    fold_offsets = list(accumulate(folds, initial=0))
    terminal = columns[-1]
    roots, root_inverses = subspace_tables(max(columns))
    values = {
        "LIG_N_LOG_SIZES": len(schedule["profiles"]),
        "QUERY_WINDOWS_CAP": max(d * (1 + (h-c)//WINDOW)
                                 for d,h,c in zip(per_draw, path_heights, caps)),
        "LIG_N_RATES": 1,
        "LIG_MAX_LEVELS": len(profile),
        "LIG_LOG_MSG_COLS_CAP": max(columns),
        "YR_LOG_CAP": terminal,
        "FOLD_GRIND_BITS": schedule["fold_grind"],
        "OUT_OF_DOMAIN_GRIND_BITS": schedule["out_of_domain_grind"],
        "QUERY_GRIND_BITS": schedule["query_grind"],
        "LIG_N_LEVELS": [len(profile)],
        "LIG_YR_LEVEL": [len(profile) - 1],
        "LIG_YR_LOG_LEN": [terminal],
        "LIG_YR_LEN": [1 << terminal],
        "LIG_TOTAL_FOLDS": [fold_offsets[-1]],
        "LIG_CAP_DEPTH": caps,
        "LIG_POS_OFF": positions[:-1],
        "LIG_POS_TOTAL": [positions[-1]],
        "VANISH_BY_COLS": roots,
        "VANISH_INVS_BY_COLS": root_inverses,
        "LIG_QUERIES": queries,
        "LIG_FOLDS": folds,
        "LIG_LEAF_CELLS": [1 << (folds[0] - 1), *(3 << (fold - 1) for fold in folds[1:])],
        "LIG_LEVEL0_LANES": lanes,
        "LIG_PACKED_ROW_CAP": 1 << (folds[0] - 1),
        "LIG_ROW_CAP": 1 << max(folds),
        "LIG_PATH_CAP": 2 * max(height - cap for height, cap in zip(path_heights, caps)),
        "LIG_TREE_DEPTH": path_heights,
        "LIG_SQUEEZES": draws,
        "LIG_LOG_MSG_COLS": columns,
        "LIG_RESIDUAL_FOLD_OFF": fold_offsets[1:],
        "LIG_RESIDUAL_PREFIX_LEN": [col - terminal for col in columns],
        "LIG_HIGH_BITS": [(fold - 1).bit_length() for fold in folds],
        "LIG_FOLDS_OFF": fold_offsets[:-1],
    }
    values["LIG_RATE_STRIDE"] = len(profile)
    return values


def opening_tables(schedule):
    rows = [opening_constants(profile, schedule, depth)
            for depth, profile in enumerate(schedule["profiles"], 4)]
    last = 23 if "opening" in schedule else 24
    assert (schedule["min_depth"], schedule["max_depth"], len(rows)) == (4, last, last - 3)
    width = max(r["LIG_MAX_LEVELS"] for r in rows)
    assert width == 9
    values = {}
    for name, value in rows[-1].items():
        if name.startswith("VANISH"):
            assert all(value[:len(r[name])] == r[name] for r in rows)
        elif isinstance(value, list):
            value = [item for r in rows for item in r[name] + [0] * (max(len(t[name]) for t in rows) - len(r[name]))]
        else:
            value = max(r[name] for r in rows)
        values[name] = value
    cap = max(values["LIG_POS_TOTAL"])
    values.update(LIG_POS_CAP=cap, Q_WINS=cap, Q_MARK=2*cap, Q_FOLD=3*cap,
                  LIG_RATE_STRIDE=width*len(rows))
    for r in rows:
        for j in range(r["LIG_N_LEVELS"][0]):
            h, c = r["LIG_TREE_DEPTH"][j], r["LIG_CAP_DEPTH"][j]
            assert 2 <= c <= 8 and 6 <= h-c <= 30 and (h-c) % 6 == 0
            assert 192 % h <= 28 and r["LIG_QUERIES"][j] < 256
    return "\n".join(f"mldsa_{name} = {value}" for name, value in values.items())


def definitions(source):
    matches = list(DEFINITION.finditer(source))
    return {
        match[1] or match[2]: source[match.start():matches[i + 1].start() if i + 1 < len(matches) else len(source)].strip()
        for i, match in enumerate(matches)
    }


def stock_source():
    return (ROOT / "guests" / "lean_ethereum.py").read_text()


def reductions(standard, tables):
    """Specialize the upstream opening code, leaving the stock guest untouched."""
    stock = definitions(standard)
    # Thirty levels below the cap at the largest depth. The stock walk
    # covers four 6-bit windows. Include its fifth window and ties.
    walk = stock["walk_path"]
    start = walk.rindex("    else:")
    end = walk.index("    return", start)
    arm = walk[start:end]
    extra = arm.replace("27", "33")
    step = next(line for line in arm.splitlines() if "win + 3" in line)
    extra = extra.replace(step, step + "\n" + step.replace("3", "4"))
    stock["walk_path"] = (walk[:start] + arm.replace("    else:", "    elif const(path_depth == 4 * QW):")
                          + extra + walk[end:])
    stock["walk_run"] = stock["walk_run"].replace("    else:\n        walk = StackBuf(16 * QW + 8)",
        "    elif const(path_depth == 4 * QW):\n        walk = StackBuf(16 * QW + 8)\n"
        "    else:\n        walk = StackBuf(20 * QW + 9)")
    # One rate. The bit stack occupies exactly 43 lanes for every p.
    body = stock["open_stacked"]
    body = body[:body.index("    lane_log =")] + "    zeros = GEN ** 21\n    rate_sel = 1\n" + body[body.index("    yr_log ="):]
    body = body.replace("rate_sel, fs0", "fs0").replace(", g_total, cursor, tabs, g_squares", ", cursor, tabs")
    body = re.sub(r"    assert_small_g_power.*\n", "", body)
    assert body.count(", yr_at_tail") == 1
    body = body.replace(", yr_at_tail", ", yr_at_tail, cursor")
    body = body.replace("def open_stacked(", "def mldsa_open_stacked(")
    # Pull in exactly the helpers whose bodies or dependencies specialize.
    # bind_names shares all others.
    stock["open_stacked"] = body
    names = list(stock)
    opening = [n for n in names[names.index("decode_query_windows"):names.index("open_stacked")+1]
               if stock[n].startswith(("@inline", "def "))]
    constants = {n.removeprefix("mldsa_"): n for n in definitions(tables)}
    text = "\n\n".join(stock[n] for n in opening)
    text = SYMBOL.sub(lambda m: constants.get(m[0], m[0]), text)
    text = text.replace('"merkle_', '"inner_merkle_')
    # Keccak receives an already drawn instance and 25 output lanes. The
    # next challenge after its last 64 slices starts the lattice circuit.
    kk = stock["verify_keccak"]
    kk = kk[kk.index("    no_rate ="):]
    front = """def mldsa_verify_keccak(sp, cursor, tau_g, rho, output_lanes, z_vals, slices, stream):
    no_rate = StackBuf(8)
    incoming = StackBuf(8)
    fs_pack(incoming, 0, output_lanes[GEN ** 24], DS_OBSERVE)
    a = HeapBuf(KECCAK_LANE_BITS)
    sp, r = squeeze(sp, incoming, 1)
    a[1] = r
    for i in unroll(1, KECCAK_LANE_BITS):
        sp, r = squeeze(sp, no_rate, 0)
        a[GEN ** i] = r
    weights = HeapBuf(KECCAK_OUT_WORDS)
    table = HeapBuf(2 ** (KECCAK_LANE_BITS + 1) - 2)
    eqtree(a, table, KECCAK_LANE_BITS)
    out_value = 0
    for i in unroll(0, KECCAK_LANES):
        w = table[GEN ** (LANE_OFF + i)]
        weights[GEN ** i] = w
        out_value += w * output_lanes[GEN ** i]
    for i in unroll(KECCAK_LANES, KECCAK_OUT_WORDS):
        weights[GEN ** i] = 0
    in_value = 0
"""
    kk = front + kk[kk.index("    pack_g ="):]
    kk = re.sub(r"\bc2\b", "quadratic_term", kk)
    kk = kk.replace("    point = rho * GEN ** KECCAK_PACK_LOG", """    point = HeapBuf(y_g)
    src = rho * GEN ** KECCAK_PACK_LOG
    for x in mul_range(1, pack_g):
        point[x] = src[x]""")
    kk = kk.replace("    sp, map_first = squeeze(sp, rate, 4)\n", "")
    kk = kk[:kk.index("    in_weights = weights")] + """    assert on_inputs + opened[GEN ** OPEN_EQ_INST] * gamma * total == value
    return fs_ptr(sp), cursor
"""
    # Spell out local variables in the specialized reductions. Keep the
    # upstream comments with the original functions, before specialization.
    source = re.sub(r"(?m)^ +#.*\n", "", text + "\n\n" + kk)
    def descriptive_name(m):
        name = m[0]
        full = "out_of_domain"
        prefix = "".join(w[0] for w in full.split("_")) + "_"
        if name.startswith(prefix):
            return full + "_" + name.removeprefix(prefix)
        return name
    return SYMBOL.sub(descriptive_name, source)


def bind_names(source, standard):
    # The leaf has an independent Fiat-Shamir transcript and fixed-rate opening.
    # Share helpers only if their code and their full dependency closures match.
    inner, stock = definitions(source), definitions(standard)
    def normalized(text):
        return " ".join(re.sub(r"#[^\n]*", "", text).split())
    deps = {name: set(SYMBOL.findall(normalized(body))) & inner.keys() - {name}
            for name, body in inner.items()}
    shared = {name for name in inner.keys() & stock.keys() if normalized(inner[name]) == normalized(stock[name])}
    while any(not deps[name] <= shared for name in shared):
        shared = {name for name in shared if deps[name] <= shared}
    private = set()
    pending = ["verify_mldsa_leaf"]
    while pending:
        name = pending.pop()
        if name not in private and name not in shared:
            private.add(name)
            pending.extend(deps[name])
    replacements = {name: "inner_" + name for name in private if name in stock}
    selected = "\n\n".join(body for name, body in inner.items() if name in private)
    return SYMBOL.sub(lambda match: replacements.get(match[0], match[0]), selected)


def generate(output=GUEST, profile_path=PROFILE):
    schedule = read("schedule.json")
    assert sha256((TABLES / "forward.json").read_bytes()).hexdigest() == (
        "dadbb52b359d02195cc637a19267108faaaae25fb8fea3091cc6db0c29f725e6"
    )
    calls = emit()
    padding = bytes.fromhex((TABLES / "padding.hex").read_text())[:1376]
    padding_words = [word(padding[at:at + 16]) for at in range(0, len(padding), 16)]
    constants, source = program(schedule["profiles"])
    standard = stock_source()
    retained = [constants, opening_tables(schedule), f"mldsa_PADDING_RECORD = {padding_words}"]
    retained.append(reductions(standard, retained[1]))
    for component in ("reductions", "gadgets", "record", "row_constraints"):
        body = (GUEST / f"{component}.py").read_text()
        retained.append(body)
    aliases = {
        "inner_draws": "mldsa_inner_draws", "eqtree": "mldsa_eqtree",
        "other_eval": "mldsa_other_eval", "leaf_eval": "mldsa_leaf_eval",
    }
    for name in definitions("\n".join(retained)):
        if name.startswith("mldsa_gkr_"):
            aliases[name.removeprefix("mldsa_")] = name
    source = SYMBOL.sub(lambda match: aliases.get(match[0], match[0]), source)
    calls = SYMBOL.sub(lambda match: aliases.get(match[0], match[0]), calls)
    all_parts = "\n".join([*retained, calls, source])
    # All retained private reductions are bound to their own constants and queues.
    leaf = bind_names(all_parts, standard)
    output.mkdir(parents=True, exist_ok=True)
    assert leaf.count("def verify_mldsa_leaf") == 1
    first_function = re.search(r"(?m)^(?:@inline\n)?def ", leaf).start()
    (output / "leaf_constants.py").write_text(leaf[:first_function])
    templates = "\n".join((GUEST / f"{part}.py").read_text() for part in ("record", "row_constraints"))
    body = leaf[first_function:] + "\n"
    if body.count(templates) != 1:
        raise ValueError("expected the record and row constraints together in the leaf")
    prefix, suffix = body.split(templates)
    (output / "leaf_prelude.py").write_text(prefix)
    joins, leaf = suffix.split("def mldsa_load(")
    (output / "selection.py").write_text(joins)
    (output / "leaf.py").write_text("def mldsa_load(" + leaf)
    replay = [
        "// Generated by generate.py from the canonical leaf schedule.",
        "/// Example batch size retained for source compatibility.",
        '#[deprecated(note = "example only, use the actual ordered record count")]',
        "pub const MLDSA_LEAF_RECORDS: usize = 1024;",
        "/// Words each sampled level-0 row of the inner proof transmits, after its leaf image's zeros.",
        f"pub const MLDSA_LEVEL0_LANES: usize = {level0_lanes(schedule, schedule['min_depth'])[0]};",
    ]
    profile_path.write_text("\n".join(replay) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        help="write every output here (default: guests/mldsa_gkr, and crates/aggregation/src for leaf_profile.rs)")
    parser.add_argument("--sets", type=Path, metavar="INCIDENCE", help="emit both sibling profiles using the native route exports")
    args = parser.parse_args()
    if args.sets is not None:
        from sets.emit import generate_sets
        return generate_sets(args.sets, args.output or PROFILE.parent / "set_profiles")
    if args.output is None:
        generate()
    else:
        generate(args.output, args.output / "leaf_profile.rs")


if __name__ == "__main__":
    main()
