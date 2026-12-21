"""Generate the binary row templates and verify the fixed padding record."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import sys

TABLES = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(TABLES))
import row_templates


PADDING = {
    44: "097058b9d03ce8ca7f4ce1ba1899df27e865416bd3510611e42521b6e4621f4a",
    65: "e9e0dad3c64fc608bfe7168588f668c26c8ee48f3eacd456ffaed3c48fb19113",
    87: "793f97cea0ea893eb072733f6bdc9557791d6cd176626d4621d068a2e24c4ef1",
}


def padding(set_id=44):
    p = row_templates.derive(set_id)
    path = TABLES if set_id == 44 else TABLES / str(set_id)
    data = bytes.fromhex((path / "padding.hex").read_text())
    if len(data) != p.signed_bytes or hashlib.sha256(data).hexdigest() != PADDING[set_id]:
        raise ValueError("wrong signed padding record")
    return data


def programs(set_id=44):
    ns = vars(row_templates)
    for name in ('BF','POINTWISE','ROUNDING','RESPONSE','MATRIX_SAMPLING','CHALLENGE_SAMPLING','SAMPLE_INDICES','SPARSE_CHALLENGE','HINT_DECODING','HINT_ENDPOINTS','SAMPLER_OUTPUT'):
        r = ns['Row'](set_id)
        views = {}
        if name in ('SAMPLE_INDICES','SPARSE_CHALLENGE'):
            j, sign, cell = r.inp(8), r.col(), r.inp(2)
            names = dict(J=j,s=sign,cj=cell)
            if name == 'SPARSE_CHALLENGE':
                views = names
                r, names = ns[name](j, cell, sign, r)
        elif name == 'HINT_DECODING':
            endpoints = [r.inp(8) for _ in range(r.p.k)]
            views = dict(e=endpoints)
            r, names = ns[name](endpoints, r)
        elif name == 'SAMPLER_OUTPUT':
            names = dict(v=r.inp(23))
        else:
            r, names = ns[name](set_id)
        yield name, r, views, names


def contiguous(value):
    if isinstance(value, list):
        return [f for xs in value for f in contiguous(xs)]
    return [value]


def generate(out, row_label=str, *, set_id=44):
    def num(x):
        out.write(struct.pack('<i', x))
    def form(f):
        cols, bit = f
        num(bit)
        num(len(cols))
        for c in sorted(cols):
            num(c)
    def label(s):
        num(len(s))
        out.write(s.encode())
    for name, r, views, ports in programs(set_id):
        label(row_label(name))
        num(r.ncol)
        num(sum(len(contiguous(v)) for v in views.values()))
        num(r.npub)
        ports = {**views, **ports}
        num(len(ports))
        for k, value in ports.items():
            label(k)
            fs = contiguous(value)
            num(len(fs))
            for f in fs:
                form(f)
        num(len(r.ands))
        for dest, left, right in r.ands:
            num(next(iter(dest[0])))
            form(left)
            form(right)
        num(len(r.pubsel))
        for w, oh, bits in r.pubsel:
            num(len(oh))
            for f in oh:
                form(f)
            for f in bits:
                form(f)
        num(len(r.zeros))
        for f in r.zeros:
            form(f)
        num(len(r.zprods))
        for l,rhs in r.zprods:
            form(l)
            form(rhs)


def source(set_id):
    p = row_templates.derive(set_id)
    streams = p.k * p.l
    points = p.k * p.n
    candidates = streams * 512
    outputs = streams * p.n
    # Live extent, power-of-two domain, and the values needed beyond the live extent.
    def domain(n, filler, size=None):
        return dict(live=n, size=size or 1 << (n - 1).bit_length(), filler=filler)

    regions = dict(
        ROUNDING=domain(points, dict(r=0, h=0, t=0, v=p.gamma2-1)),
        RESPONSE=domain(p.l * p.n, dict(f=p.gamma1)),
        MATRIX_SAMPLING=domain(candidates, dict(v=p.q, ord=0)),
        CHALLENGE_SAMPLING=domain(264, dict(y=255, n=p.tau)),
        SAMPLE_INDICES=domain(p.tau, dict(J=0, s=0, cj="final[0]"), 64),
        SPARSE_CHALLENGE=domain((p.tau + 1) * p.n, dict(cur="final[k]", eqi=0), 16384),
        HINT_DECODING=domain(p.hint_limit, dict(y=0, py=0), 128),
        HINT_ENDPOINTS=domain(1, {}), SAMPLER_OUTPUT=domain(outputs, dict(v=0)),
        POINTWISE=domain(points, dict(A=0, Z=0, C=0, T=0, Y=0, K=p.q)))
    factors = [
        ["MATRIX_SAMPLING", "u<336 and stream<k*l", "em", "v", "ord", "stream", 1],
        ["CHALLENGE_SAMPLING", "u<264", "eff", "y", "n", 0, 2],
        ["HINT_DECODING", "slot<hint_limit", "active", "y", "poly", 0, 3],
        ["SAMPLER_OUTPUT", "stream<k*l", 1, "v", "index", "stream", 1],
        ["SAMPLE_INDICES", "rank<tau", 1, "J", "rank", 0, 2],
        ["ROUNDING", "poly<k", "h", "index", "poly", 0, 3],
    ]
    rows = {}
    for name, r, views, ports in programs(set_id):
        forms = {key: contiguous(value) for key, value in {**views, **ports}.items()}
        rows[name] = dict(columns=r.ncol, views=list(views), public=r.npub, ports=forms,
                          gates=r.ands, select=r.pubsel, zeros=r.zeros, products=r.zprods)
    # Each entry binds one LE bit of the packet to its actual column (negative for public).
    packet = []
    for key in ("e", "sb", "nz", "y", "py"):
        for bit, (cols, offset) in enumerate(rows["HINT_DECODING"]["ports"][key]):
            assert not offset and len(cols) == 1
            limb, shift = divmod(len(packet), 64)
            packet.append([limb, shift, key, bit, next(iter(cols))])
    obj = dict(set_id=set_id, padding=PADDING[set_id], tags=[p.tags.real, p.tags.padding],
               regions=regions, factors=factors, shifts=[0, 23, 32, 32 + (streams - 1).bit_length(), 40],
               matrix=dict(stride=512, candidates=336, required=p.n, filler=p.q),
               hint_packet=packet, rows=rows)
    return (json.dumps(obj, default=sorted, separators=(",", ":")) + "\n").encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--set", type=int, default=44)
    parser.add_argument("--sources", action="store_true")
    args = parser.parse_args()
    padding(args.set)
    if args.sources:
        if args.set == 44:
            parser.error("legacy sources are fixed")
        (args.out / "row_templates.json").write_bytes(source(args.set))
    else:
        if args.set != 44 and (TABLES / str(args.set) / "row_templates.json").read_bytes() != source(args.set):
            raise ValueError("stale row templates")
        with (args.out / "templates.bin").open("wb") as stream:
            generate(stream, set_id=args.set)
