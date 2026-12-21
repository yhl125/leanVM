"""Write derived files in a separate tree and compare with the checked-in bytes."""
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import codec
import native
import pointwise
import profiles
import schedule
import verifier_tables


def compare(path, data):
    copy = out / path
    copy.parent.mkdir(parents=True, exist_ok=True)
    copy.write_bytes(data)
    if copy.read_bytes() != path.read_bytes():
        raise ValueError(f"different bytes in {path}")
    print("equal", sha256(data).hexdigest(), path)


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir()
    crate = Path("crates/mldsa_gkr")
    formal = Path("formal/Proofs/mldsa_gkr")
    for name in ("65", "87"):
        compare(crate / f"profiles/{name}/schedule.json", schedule.encode(schedule.profile(name)))
    compare(crate / "src/sets/entry/profiles.rs", native.generate().encode())
    compare(formal / "MldsaGkr/Profiles/Data.lean", profiles.render())
    for variant, width in [(65, 5), (87, 7)]:
        compare(formal / f"Gadget/Netlist/PointwiseData{variant}.lean", pointwise.pointwise(variant, width))
    for name, raw in verifier_tables.generate().items():
        compare(formal / "MldsaGkr/Verifier/Sets" / name, raw)
    compare(Path("crates/aggregation/src/multiset/vectors/golden.json"),
            (json.dumps(codec.vectors(), sort_keys=True, indent=2)+"\n").encode())
