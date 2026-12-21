"""Emit the two registered native profiles from the reviewed manifests."""
import json, hashlib, runpy
from pathlib import Path
root = Path("crates/mldsa_gkr")
def generate():
    sets = runpy.run_path("parameters/derive.py")["load"]()
    buf = ["// Derived from the per-set layout and schedule manifests.", "use super::{Level, Profile};"]
    for sid in (65,87):
        iv = sets[sid].tags.inner_iv
        iv += "\\0" * (32 - len(iv))
        data=(root/f"generated/{sid}/layout.json").read_bytes()
        layout=json.loads(data)
        s=json.loads((root/f"profiles/{sid}/schedule.json").read_bytes())
        assert s["layout_sha256"] == hashlib.sha256(data).hexdigest()
        assert s["set_id"] == layout["set_id"] == sid
        o=s["opening"]
        assert o == layout["opening"] and o["zero_lanes"] < o["zero_limit_exclusive"] == 32
        assert s["stack_base"] == layout["base"] == 17
        assert s["words"]==layout["words"] and s["field_bits"]==192
        assert (o["min_depth"],o["max_depth"],o["max_count"],o["stack_log_max"])==(4,23,1<<23,40)
        assert (o["rate_selector"],o["lane_words"],o["live_lanes"],o["zero_lanes"])==(1,2048,(s["words"]+2047)//2048,64-o["live_lanes"])
        assert [s[k+"_grind"] for k in ["fold","out_of_domain","query","ring"]]==[0,0,17,0]
        assert len(s["rows"])==20
        buf += ["#[rustfmt::skip]",f"pub(super) static DSA{sid}: Profile = Profile {{",
                f'    layout_sha256: "{s["layout_sha256"]}",',
                f'    base: {s["stack_base"]}, lanes: {o["live_lanes"]}, dims: {layout["dimensions"]},',
                f'    items: {layout["linear_items"]}, iv: verifier::Digest(*b"{iv}"),',
                '    rows: [']
        for d,row in enumerate(s["rows"],4):
            assert row["p"]==d and row["mu"]==d+17 and row["lane_words"]==2048<<d
            levels=row["levels"]
            fields="columns rate folds agreement queries slack sqrt_lower".split()
            buf.append("        (&[")
            for level in levels:
                buf.append("            Level { "+", ".join(f"{k}: {level[k]}" for k in fields)+" },")
            buf.append("        ], &"+str([l["queries"] for l in levels])+"),")
        buf += ["    ],","};"]
    return "\n".join(buf)+"\n"
