from hashlib import sha256
import json
from tables import TABLES, manifest
from . import blocks, profiles
from .schedule import Schedule


def generate_sets(routes, output):
    output.mkdir(parents=True, exist_ok=True)
    for sid in (65,87):
        raw = (TABLES.parent / "generated" / str(sid) / "layout.json").read_bytes()
        layout = json.loads(raw)
        schedule = json.loads((TABLES.parent / "profiles" / str(sid) / "schedule.json").read_bytes())
        assert schedule["layout_sha256"] == sha256(raw).hexdigest()
        assert layout == manifest(sid) and schedule["set_id"] == sid
        assert schedule["opening"] == layout["opening"] and schedule["field_bits"] == 192
        assert schedule["stack_base"] == layout["base"] == 17 and schedule["words"] == layout["words"]
        g = Schedule(layout, schedule)
        constants, source = blocks.blocks(g, routes)
        (output / f"dsa{sid}.rs").write_text(profiles.rust(g))
        (output / f"constants{sid}.py").write_text(constants)
        (output / f"leaf{sid}.py").write_text(source)
