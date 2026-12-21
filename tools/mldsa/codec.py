"""Independent byte oracle for SPEC.md. Reuse only the repository's Python Keccak."""
import json
from pathlib import Path
import runpy
import struct

RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
      0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
      0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
      0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
      0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]
MASK = (1 << 64) - 1


def rol(x, n):
    return ((x << n) | (x >> (64 - n))) & MASK if n else x


def permute(a):
    for rc in RC:
        c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rol(c[(x + 1) % 5], 1) for x in range(5)]
        a = [[a[x][y] ^ d[x] for y in range(5)] for x in range(5)]
        b = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                b[y][(2 * x + 3 * y) % 5] = rol(a[x][y], ROT[x][y])
        a = [[b[x][y] ^ ((~b[(x + 1) % 5][y]) & b[(x + 2) % 5][y]) for y in range(5)] for x in range(5)]
        a[0][0] ^= rc
    return a


def keccak256(data, suffix=0x01):
    rate = 136
    msg = bytearray(data) + bytes([suffix])
    while len(msg) % rate:
        msg.append(0)
    msg[-1] |= 0x80
    a = [[0] * 5 for _ in range(5)]
    for off in range(0, len(msg), rate):
        for i in range(rate // 8):
            a[i % 5][i // 5] ^= int.from_bytes(msg[off + 8 * i:off + 8 * i + 8], "little")
        a = permute(a)
    return b"".join(a[i % 5][i // 5].to_bytes(8, "little") for i in range(4))


K = keccak256
registry = runpy.run_path("parameters/derive.py")["load"]()
sets = list(registry.values())
words = [bytes(31) + bytes([s.scheme_byte]) for s in sets]


def U(n):
    return struct.pack("<I", n)


def L(n):
    return struct.pack("<Q", n)


def tag(s, width=16):
    assert len(s) <= width
    return s.encode().ljust(width, b"\0")


def inputs():
    for s in sets:
        if s.set_id == 44:
            rows = Path(__file__).with_name("records44.txt").read_text().splitlines()
        else:
            path = Path(f"crates/mldsa_gkr/tests/fixtures/sets/{s.set_id}/records.tsv")
            rows = ["".join(line.split("\t")[3:]) for line in path.read_text().splitlines()[:2]]
        for i, row in zip((0, 6), rows, strict=True):
            signed = bytes.fromhex(row)
            assert len(signed) == s.signed_bytes
            yield f"{s.set_id}.{i}", signed
    yield "padding", bytes.fromhex(Path("crates/mldsa_gkr/tables/padding.hex").read_text())


def permutation(data):
    lanes = struct.unpack("<25Q", data)
    state = permute([lanes[i::5] for i in range(5)])
    return b"".join(L(state[i % 5][i // 5]) for i in range(25))


def da(root):
    a = permutation(K(b"leanDA/rs-membership/v1") + root + bytes(136))
    w = struct.unpack("<25Q", permutation(bytes(128) + a[128:]))
    return root + L(w[0] ^ w[3]) + L(w[1] ^ w[3]) + L(w[2]) + bytes(8)


def length(data, size):
    if len(data) != size:
        raise ValueError("TrailingBytes" if len(data) > size else "Length")


def read(data, slots=False):
    length(data[:8], 8)
    n = int.from_bytes(data[:8], "little")
    width = 80 if slots else 96
    length(data[8:], n * width)
    prev = None
    for i in range(8, len(data), width):
        item = data[i:i+width]
        if slots:
            if any(item[64:]):
                raise ValueError("Padding")
        elif any(item[:31]):
            raise ValueError("SchemePrefix")
        elif item[:32] not in words:
            raise ValueError("UnknownTag")
        if prev is not None and item <= prev:
            raise ValueError("Duplicate" if item == prev else "Unsorted")
        prev = item


def depth(b, n):
    if n == 0:
        raise ValueError("ZeroCount")
    d = max(4, (n - 1).bit_length())
    if b + d > 40:
        raise ValueError("AboveCap")
    return d


def direct(tags):
    if len(set(tags)) > 1:
        raise ValueError("MixedDirect")


def export(stock, root):
    if stock:
        raise ValueError("Stock")
    if root is not None:
        raise ValueError("Da")


def key(s, pk):
    if len(pk) != s.pk_bytes:
        raise ValueError("KeyLength")
    return K(pk)


def vectors():
    rows = dict(inputs())
    out = {}

    def put(name, value):
        assert name not in out
        out[name] = "0x" + value.hex()
        return value

    def reject(name, fn, *args):
        try:
            fn(*args)
        except ValueError as error:
            out["reject." + name] = str(error)
        else:
            raise AssertionError(name)

    entries = []
    for s, word in zip(sets, words):
        name = str(s.set_id) + "."
        a, b = [rows[name + str(i)][:s.record_bytes] for i in (0, 6)]
        pad = rows["padding"][:s.record_bytes] if s.set_id == 44 else a
        pk = a[:s.pk_bytes]
        h = put(name+"key", key(s, pk))
        m = a[s.pk_bytes:s.pk_bytes+32]
        entries.append(put(name+"triple", word+m+h))
        put(name+"record", a)
        put(name+"other", b)
        put(name+"pad", pad)
        reject(name+"key", key, s, pk[:-1])
        reject(name+"signed", length, rows[name+"0"][:-1], s.signed_bytes)
        iv = put(name+"iv", tag(s.tags.inner_iv, 32))
        for base in (16, 17, 18):
            cap = 2**(40-base)
            for pos in (0, 1, cap-1):
                for t in (s.tags.real, s.tags.padding):
                    put(f"{name}{base}.{pos}.{t[-1]}", t.encode()+U(pos))
        for case, records in [("single", [a]), ("repeat", [a, b, a]), ("reorder", [b, a, a])]:
            p = name + case + "."
            n = len(records)
            d = depth(16 if s.set_id == 44 else 17, n)
            leaves = [(s.tags.real if i < n else s.tags.padding).encode() + U(i) +
                      (records[i] if i < n else pad) for i in range(1 << d)]
            if case == "single":
                put(p+"real", leaves[0])
                put(p+"padding", leaves[1])
            level = list(map(K, leaves))
            trace = b"".join(level)
            while len(level) > 1:
                parents = [tag(s.tags.node)+x+y for x, y in zip(level[::2], level[1::2])]
                level = list(map(K, parents))
                trace += b"".join(level)
            put(p+"tree", trace)
            put(p+"node", parents[0])
            header = put(p+"header", tag(s.tags.header)+U(n)+U(d)+U(1)+U(0)+level[0])
            put(p+"init", iv+put(p+"digest", K(header))+bytes(136))
            put(p+"shape", b"".join(L(x)+bytes(16) for x in (n,d,1,1)))
    for base in (16, 17, 18):
        cap = 2**(40-base)
        put(f"cap.{base}", L(cap))
        for n in (1, 16, 17, cap-1, cap):
            put(f"depth.{base}.{n}", U(depth(base,n)))
        reject(f"cap.{base}", depth, base, cap+1)
    reject("zero", depth, 16, 0)
    reject("mixed", direct, words[:2])
    reject("stock", export, True, None)
    reject("sphincs", export, True, None)
    reject("da", export, False, bytes(32))
    x, y, z = entries
    reject("tag", read, L(1)+bytes(96))
    reject("prefix", read, L(1)+b"\1"+x[1:])
    reject("short", read, L(1)+x[:-1])
    reject("huge", read, L(2**64-1))
    reject("extra", read, L(1)+x+b"\0")
    reject("order", read, L(2)+y+x)
    reject("duplicate", read, L(2)+x+x)
    for limb in (0, 1):
        reject(f"pad.{limb}", read, L(1)+bytes(64+8*limb)+b"\1"+bytes(15-8*limb), True)
    # Two synthetic pairs sort oppositely inside and outside the first lane.
    lo = words[0]+bytes(32)+b"\xff"*32
    hi = words[0]+b"\xff"*32+bytes(32)
    for case, triples in [("empty", []), ("one", [x]), ("all", [z,x,y,x]),
                          ("equal", [words[1]+x[32:],x]), ("sort", [hi,lo,hi])]:
        unique = sorted(set(triples))
        frame = put(case+".frame", L(len(unique))+b"".join(unique))
        read(frame)
        lanes = b""
        for s, word in zip(sets, words):
            p = case+"."+str(s.set_id)+"."
            slots = sorted(t[64:]+t[32:64]+bytes(16) for t in unique if t.startswith(word))
            raw = put(p+"slots", b"".join(slots))
            read(L(len(slots))+raw, True)
            pre = put(p+"pre", tag(s.tags.lane)+word+L(len(slots))+K(raw))
            lanes += put(p+"lane", K(pre))
        if case != "all":
            continue
        for v in (2,3):
            p = f"outer.{v}."
            iv = K(put(p+"program", b"leanvm-v1"+b"".join(L(i) for i in range(1<<v))))
            stock = K(bytes([1])*80)+K(bytes([2])*80)
            blob = K(put(p+"da", da(bytes([3])*32))) if v==2 else bytes(32)
            q = put(p+"q", bytes(range(24*(v+1))))
            pre = put(p+"pre", iv+stock+lanes+blob+q+bytes(-len(q)%16))
            put(p+"digest", K(pre))
    return out
