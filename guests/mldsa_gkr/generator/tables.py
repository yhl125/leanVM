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




def opening_shape(base, words):
    """Size buffers from the existing profiles at matching total word logs."""
    from itertools import accumulate

    stock = read("schedule.json")
    last = 40 - base
    start = base + 4 - stock["stack_base"] - stock["min_depth"]
    profiles = stock["profiles"][start:]
    assert len(profiles) == last - 3
    width = max(map(len, profiles))
    lanes = ((words << 6) + (1 << base) - 1) >> base
    assert 0 <= 64 - lanes < 32
    ends = []
    positions = windows = path = columns = residual = 0
    for depth, profile in enumerate(profiles, 4):
        cursor = 0
        for i, (col, rate, fold, _, queries, _) in enumerate(profile):
            assert fold == (4 if i else 6)
            assert col + fold == (profile[i-1][0] if i else depth + base)
            height = col + rate
            cap = height - 6 * ((height - max(2, (queries-1).bit_length()-5)) // 6)
            per = 192 // height
            cursor += per * ((queries + per - 1) // per)
            windows = max(windows, per * (1 + (height-cap)//6))
            path = max(path, 2 * (height-cap))
            columns = max(columns, col)
        ends.append(cursor)
        positions = max(positions, cursor)
        residual = max(residual, profile[-1][0])
    return dict(min_depth=4, max_depth=last, max_count=1 << last, stack_log_max=40,
                live_lanes=lanes, zero_lanes=64-lanes, zero_limit_exclusive=32,
                lane_words=1 << (base-6), rate_selector=1, depth_count=len(profiles),
                level_stride=width, rate_stride=width*len(profiles), max_columns=columns,
                residual_log_max=residual, path_capacity=path, query_windows=windows,
                position_capacity=positions, position_ends=ends,
                query_offsets=[i*positions for i in range(4)],
                fold_offsets=[0, *accumulate([6]+[4]*(width-1))],
                vanish_prefix_lengths=list(accumulate(range(1, columns+2))))


def manifest(set_id):
    """Layout in bits per position. A live count denotes a half-open prefix."""
    import json
    from generate_rows import padding, source
    from row_templates import derive

    p = derive(set_id)
    table = TABLES if set_id == 44 else TABLES / str(set_id)
    spec = json.loads(source(44)) if set_id == 44 else read("row_templates.json", set_id)
    assert spec["set_id"] == set_id and sha256(padding(set_id)).hexdigest() == spec["padding"]
    domains = spec["regions"]
    streams = p.k * p.l

    def power(n):
        return 1 << (n-1).bit_length()

    blocks = dict(tr=p.pk_bytes//136+1, mu=1, challenge=(64+p.w1_bytes)//136+1,
                  ball=2, leaf=(16+p.record_bytes)//136+1, node=1)
    other = sum(blocks.values())
    slots = power(8*max(streams, (other+1)//2))
    heads = power(streams+6)
    live = 6*streams+other
    keccak = dict(matrix=6*streams, blocks=blocks, nonmatrix=other,
                  signature=live-blocks["leaf"]-1, live=live, slots=slots,
                  heads=streams+6, head_slots=heads, output_start=32*heads,
                  terminal_words=25*(streams+6), terminal_capacity=14*slots,
                  lane_starts=[0, 25*slots, 50*slots, 64*slots],
                  matrix_mask="8*s+j for s<streams and j<6",
                  other_mask="8*(i//2)+6+i%2 for i<nonmatrix",
                  filler="Zero input, compute all rounds and use the actual output")
    transforms = p.l + 2*p.k + 1
    members = [list(range(p.l)) + list(range(p.l+p.k, transforms-1)),
               list(range(p.l, p.l+p.k)), [transforms-1]]
    pw = domains["POINTWISE"]
    at = 0
    ports = {}
    for name, width in read("pointwise.json", set_id)["inputs"]:
        ports[name] = dict(start=at, width=width)
        at += width
    pointwise = dict(inputs=at, words=len(ports)-1, ports=ports, **pw,
                     products=pw["live"]*(p.l+1), min_quotient=1,
                     rule="Zero operands require the shifted quotient q")
    regions = {}

    def reserve(name, rows, columns, **fields):
        assert rows == power(rows)
        regions[name] = dict(rho=rows.bit_length()-1, columns=columns,
                             extent=rows*columns, **fields)

    reserve("KECCAK", slots*4096, 1)
    # Output and auxiliary planes never tie, so each type forms one run.
    reserve("NTT_OUTPUT", 256, 23*8*transforms)
    reserve("NTT_AUX", 128, 26*8*transforms)
    reserve("QUOTIENT", pw["size"], 26)
    rows = []
    for name, row in spec["rows"].items():
        if name in ("BF", "POINTWISE"):
            continue
        rows.append(name)
        views = sum(len(row["ports"][v]) for v in row["views"])
        domain = domains[name]
        reserve(name, domain["size"], row["columns"]-views, views=views,
                live=domain["live"], filler=domain["filler"])
    raw = dict(PK=p.pk_bytes, MESSAGE=32, SIGNATURE=p.sig_bytes, MU=40, DIGITS=p.w1_bytes)
    for name, size in raw.items():
        reserve(name, power(8*size), 1, live=8*size)
    cursor = 0
    for region in sorted(regions.values(), key=lambda r: -r["rho"]):
        assert cursor % (1 << region["rho"]) == 0
        region["first"] = cursor
        cursor += region["extent"]
    words = (cursor+63)//64
    base = (words-1).bit_length()
    dims = [len(line.split())-24 for line in (table/"wiring-order.txt").read_text().splitlines()]
    dims.extend([5+heads.bit_length()-1, 2])
    logs = [regions[name]["rho"] for name in rows]
    columns = sum(regions[name]["columns"] for name in rows)
    factors = spec["factors"]
    # Public mask is the union of count prefixes of length take at stride.
    masks = []
    for name, *_ in factors:
        if name == "MATRIX_SAMPLING":
            masks.append(dict(count=streams, stride=512, take=336))
        else:
            masks.append(dict(count=1, stride=domains[name]["size"], take=domains[name]["live"]))
    packet = spec["hint_packet"]
    assert len(packet) == 8*p.k+25
    return dict(set_id=set_id, regions=regions, keccak=keccak, pointwise=pointwise,
                members=members, family_logs=[10+(len(m)-1).bit_length() for m in members]+[logs[0]],
                matrix=spec["matrix"], factors=factors, factor_masks=masks, shifts=spec["shifts"],
                product_logs=[regions[f[0]]["rho"] for f in factors],
                hint_packet=packet, limb_bits=[min(len(packet),64), max(0,len(packet)-64)],
                padding=spec["padding"], tags=spec["tags"], record_cells=p.record_cells,
                leaf_cells=p.tagged_leaf_cells, round_bits=[p.m.bit_length(), (2*p.gamma2-1).bit_length()],
                rules=dict(batch="Use signed padding at and above count, bind padding label and position",
                           matrix="After candidate 335 reject q and carry the count. Reset on each new stream",
                           challenge="Rank equals tau so the done flag disables emission",
                           sparse="Use the final cells and their cell zero view. Link next only below tau",
                           hints="Keep endpoints and public slot bits. At or beyond the limit active is false",
                           rounding="The adjusted zero residue has remainder gamma2 minus one",
                           response="Encoded gamma1 decodes to zero",
                           sampler="Zero is a residue. Do not read a missing stream",
                           factors="Apply both public mask and selector, otherwise contribute one",
                           butterfly="Pad member lists to binary size with zero rows and flags, keep public selectors",
                           tail="Zero unused raw, terminal, partial word and spare bits"),
                dimensions=dims, row_log_max=max(logs), draw_dimension=max(dims),
                matrix_index_max=32*(512*(streams-1)+335)+22,
                row_openings=columns+11, linear_items=columns+81,
                retained_bits=sum(regions[name]["extent"] for name in rows),
                raw_bits=sum(regions[name]["extent"] for name in raw),
                bits=cursor, words=words, base=base, spare_bits=(64 << base)-cursor,
                opening=opening_shape(base, words))
