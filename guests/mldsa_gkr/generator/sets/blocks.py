"""Specialize only the profile-dependent parts of the leaf prelude."""
from generate import GUEST, SYMBOL, definitions, opening_tables
from generate_rows import padding
from proof import word
from . import joins, proof


def blocks(g, routes):
    sid = g.layout["set_id"]
    constants, source = proof.program(g, routes)
    record = padding(sid)[:16*g.layout["record_cells"]]
    cells = [word(record[i:i+16]) for i in range(0,len(record),16)]
    constants += opening_tables(g.schedule) + f"\nmldsa_PADDING_RECORD = {cells}\n"
    prelude = definitions((GUEST/"leaf_prelude.py").read_text())
    zeros = g.layout["opening"]["zero_lanes"]
    opening = prelude["mldsa_open_stacked"]
    assert opening.count("zeros = GEN ** 21") == 1
    opening = opening.replace("zeros = GEN ** 21", f"zeros = GEN ** {zeros}")
    source = "\n\n".join([prelude["inner_level_rate"], prelude["inner_positions_total"],
                            opening, joins.emit(g), source])
    # Keep common gadgets in the existing prelude. The record reader belongs to the caller.
    names = {name: f"dsa{sid}_{name}" for name in definitions(constants+source)}
    names["mldsa_inner_leaf"] = f"dsa{sid}_mldsa_inner_leaf"
    for name in prelude:
        if name.startswith("mldsa_gkr_") or name in ("mldsa_eqtree","mldsa_inner_draws"):
            names[name.removeprefix("mldsa_")] = name
    return tuple(SYMBOL.sub(lambda m: names.get(m[0], m[0]), part) for part in (constants, source))
