"""Canonical circuit data and committed stack addresses."""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import struct
import sys

TABLES = Path(__file__).resolve().parents[3] / "crates" / "mldsa_gkr" / "tables"

sys.path.insert(0, str(TABLES))
from generate_rows import contiguous, programs
from generate_tables import read


@lru_cache(None)
def circuits():
    return tuple(read(name) for name in ("butterfly.json", "pointwise.json", "forward.json"))


MEMBERS = ((0,1,2,3,8,9,10,11), (4,5,6,7), (12,))
FAMILIES = ("FORWARD_EIGHT", "FORWARD_FOUR", "FORWARD_ONE", "POINTWISE")


def row_tables():
    ports = {}
    dimensions = []
    heights = {"ROUNDING": 10, "RESPONSE": 10, "MATRIX_SAMPLING": 13, "CHALLENGE_SAMPLING": 9,
               "SAMPLE_INDICES": 6, "SPARSE_CHALLENGE": 14, "HINT_DECODING": 7,
               "HINT_ENDPOINTS": 0, "SAMPLER_OUTPUT": 12}
    boundary = {"ROUNDING": "r", "RESPONSE": "zc", "SPARSE_CHALLENGE": "cur"}
    for name, row, views, named in programs():
        if name in ("BF", "POINTWISE"):
            continue
        view_count = sum(len(contiguous(forms)) for forms in views.values())
        dimensions.append((name, heights[name], row.ncol - view_count))
        if port := boundary.get(name):
            ports[name] = view_count, {port: [(sorted(cols), bit) for cols, bit in named[port]]}
    return tuple(dimensions), ports


RELATION_TABLES, BOUNDARY_PORTS = row_tables()


@lru_cache(None)
def layout():
    sizes = [1 << 19] + ([256]*23 + [128]*26)*104 + [1024]*26
    for _, rho, count in RELATION_TABLES:
        sizes.extend([1 << rho]*count)
    sizes.extend([1 << k for k in (14,8,15,9,13)])
    bases = [0]*len(sizes)
    at = 0
    for i in sorted(range(len(sizes)), key=sizes.__getitem__, reverse=True):
        assert at % sizes[i] == 0
        bases[i] = at
        at += sizes[i]
    assert at == 2753663 and sha256(struct.pack(f"<{len(bases)}I", *bases)).hexdigest() == (
        "5e6e4f137af6f2e6b1a0d00cac952a13a5063d38a1066fcecd2e859e98cc382f")
    at = 1
    stages = []
    for _ in range(13):
        row = []
        for _ in range(8):
            row.append((bases[at:at+23], bases[at+23:at+49]))
            at += 49
        stages.append(row)
    quot = bases[at:at+26]
    at += 26
    columns = {}
    for name, _, count in RELATION_TABLES:
        columns[name] = bases[at:at+count]
        at += count
    return stages, quot, columns, bases[at:]


