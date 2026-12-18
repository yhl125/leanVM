"""Generate the binary row templates and verify the fixed padding record."""
import hashlib
from pathlib import Path
import struct
import sys

import row_templates


def programs():
    ns = vars(row_templates)
    for name in ('BF','POINTWISE','ROUNDING','RESPONSE','MATRIX_SAMPLING','CHALLENGE_SAMPLING','SAMPLE_INDICES','SPARSE_CHALLENGE','HINT_DECODING','HINT_ENDPOINTS','SAMPLER_OUTPUT'):
        r = ns['Row']()
        views = {}
        if name in ('SAMPLE_INDICES','SPARSE_CHALLENGE'):
            j, sign, cell = r.inp(8), r.col(), r.inp(2)
            names = dict(J=j,s=sign,cj=cell)
            if name == 'SPARSE_CHALLENGE':
                views = names
                r, names = ns[name](j, cell, sign, r)
        elif name == 'HINT_DECODING':
            endpoints = [r.inp(8) for _ in range(4)]
            views = dict(e=endpoints)
            r, names = ns[name](endpoints, r)
        elif name == 'SAMPLER_OUTPUT':
            names = dict(v=r.inp(23))
        else:
            r, names = ns[name]()
        yield name, r, views, names


def contiguous(value):
    if isinstance(value, list):
        return [f for xs in value for f in contiguous(xs)]
    return [value]


def generate(out, row_label=str):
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
    for name, r, views, ports in programs():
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


if __name__ == "__main__":
    out = Path(sys.argv[1])
    with (out / "templates.bin").open("wb") as stream:
        generate(stream)
    padding = bytes.fromhex(Path(__file__).with_name("padding.hex").read_text())
    assert hashlib.sha256(padding).hexdigest() == "097058b9d03ce8ca7f4ce1ba1899df27e865416bd3510611e42521b6e4621f4a"
