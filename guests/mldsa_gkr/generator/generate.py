"""Emit a leaf specialization from the canonical inner schedule and public tables."""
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

from keccak import keccak
from proof import program, word
from tables import TABLES, read
from transpose import emit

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
    words = (STACK_BITS + 63) // 64 << depth
    return (words + (1 << columns) - 1) >> columns, 1 << folds


def opening_constants(profile, schedule, depth):
    # A level-0 leaf image is leaf_words - lanes zeros, then the transmitted row (`transcript.rs`,
    # `merkle`). The guest bakes the zeros in: 21 of 64 words at every depth of the schedule.
    for every in range(schedule["min_depth"], schedule["max_depth"] + 1):
        assert level0_lanes(schedule, every) == (43, 64)
    lanes, leaf_words = level0_lanes(schedule, depth)
    assert leaf_words - lanes == 21
    columns = [row[0] for row in profile]
    rates = [row[1] for row in profile]
    folds = [row[2] for row in profile]
    queries = [row[4] for row in profile]
    path_heights = [col + rate for col, rate in zip(columns, rates)]
    caps = []
    for count, height in zip(queries, path_heights):
        near = min(height, max(2, (count - 1).bit_length() - WINDOW + 1))
        caps.append(height - (height - near) // WINDOW * WINDOW)
    per_draw = [128 // height for height in path_heights]
    draws = [(count + per - 1) // per for count, per in zip(queries, per_draw)]
    positions = list(accumulate((d * per for d, per in zip(draws, per_draw)), initial=0))
    fold_offsets = list(accumulate(folds, initial=0))
    terminal = columns[-1]
    roots, root_inverses = subspace_tables(max(columns))
    values = {
        "LIG_N_LOG_SIZES": 1,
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
        "LIG_LEAF_CELLS": [1 << (folds[0] - 1), *(1 << fold for fold in folds[1:])],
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
    return "\n".join(f"mldsa_{name} = {value}" for name, value in values.items())


def definitions(source):
    matches = list(DEFINITION.finditer(source))
    return {
        match[1] or match[2]: source[match.start():matches[i + 1].start() if i + 1 < len(matches) else len(source)].strip()
        for i, match in enumerate(matches)
    }


def stock_source():
    return (ROOT / "guests" / "lean_ethereum.py").read_text()


def import_helpers(source, standard):
    stock = definitions(standard)

    def definition(match):
        name, local = match.groups()
        lines = stock[name].splitlines()
        while lines and (not lines[-1].strip() or lines[-1].startswith("#")):
            lines.pop()
        body = "\n".join(lines)
        if local:
            # The inner layer resumes its own Fiat-Shamir transcript and uses its round grind.
            names = {name: local, "fs_grind_squeeze": "mldsa_fs_grind_squeeze",
                     "ROUND3_GRIND_BITS": "mldsa_ROUND3_GRIND_BITS"}
            body = SYMBOL.sub(lambda token: names.get(token[0], token[0]), body)
        # Name polynomial coefficients by degree in the specialized code and its comments.
        degrees = ("constant_term", "linear_term", "quadratic_term", "cubic_term")
        def coefficient(token):
            return degrees[int(token[1])]
        if local:
            body = re.sub(r"\bc([0-3])\b", coefficient, body)
        else:
            body = re.sub(r"#[^\n]*", lambda m: re.sub(r"\bc([0-3])\b", coefficient, m[0]), body)
        return body

    return re.sub(r"(?m)^from lean_ethereum import (\w+)(?: as (\w+))?$", definition, source)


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


def generate(count, output=GUEST, profile_path=PROFILE):
    schedule = read("schedule.json")
    if not 1 <= count <= 1 << schedule["max_depth"]:
        raise ValueError("ML-DSA position tag")
    depth = max(schedule["min_depth"], (count - 1).bit_length())
    profile = schedule["profiles"][depth - schedule["min_depth"]]
    assert sha256((TABLES / "forward.json").read_bytes()).hexdigest() == (
        "dadbb52b359d02195cc637a19267108faaaae25fb8fea3091cc6db0c29f725e6"
    )
    calls, payload, masks_start = emit()
    assert len(payload) == 1_004_912
    assert sha256(payload).hexdigest() == "94ea4005eb9fcb4ff87498c7d7438e586d93282313f89ef4e8768bef6276b7d1"
    assert keccak(payload).hex() == "fb11dc64b9e4f1bb49bf44288e9fcb2aea2d245c79da6dba0d98075ae37bb2c8"
    selection = (GUEST / "selection.py").read_text()
    assert f"mask_routes = table * GEN ** {masks_start}" in selection
    padding = bytes.fromhex((TABLES / "padding.hex").read_text())[:1376]
    padding_words = [word(padding[at:at + 16]) for at in range(0, len(padding), 16)]
    source, _ = program(count, depth, profile)
    standard = stock_source()
    retained = [opening_constants(profile, schedule, depth), f"mldsa_PADDING_RECORD = {padding_words}"]
    for component in ("reductions", "gadgets", "record", "row_constraints", "selection"):
        body = (GUEST / f"{component}.py").read_text()
        retained.append(import_helpers(body, standard) if component == "reductions" else body)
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
    (output / "leaf_constants.py").write_text(f"MLDSA_LEAF_RECORDS = {count}\nMLDSA_POSITION_BITS = {depth}\n\n{leaf[:first_function]}")
    templates = "\n".join((GUEST / f"{part}.py").read_text() for part in ("record", "row_constraints", "selection"))
    body = leaf[first_function:] + "\n"
    if body.count(templates) != 1:
        raise ValueError("expected the record, row constraints and selection together in the leaf")
    prefix, suffix = body.split(templates)
    (output / "leaf_prelude.py").write_text(prefix)
    (output / "leaf.py").write_text(suffix)
    replay = [
        "// Generated by generate.py from the canonical leaf schedule.",
        "/// Number of ordered records in this guest's ML-DSA leaf.",
        f"pub const MLDSA_LEAF_RECORDS: usize = {count};",
        "/// Words each sampled level-0 row of the inner proof transmits, after its leaf image's zeros.",
        f"pub const MLDSA_LEVEL0_LANES: usize = {level0_lanes(schedule, depth)[0]};",
    ]
    profile_path.write_text("\n".join(replay) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=int)
    parser.add_argument("--output", type=Path,
                        help="write every output here (default: guests/mldsa_gkr, and crates/aggregation/src for leaf_profile.rs)")
    args = parser.parse_args()
    if args.output is None:
        generate(args.records)
    else:
        generate(args.records, args.output, args.output / "leaf_profile.rs")


if __name__ == "__main__":
    main()
