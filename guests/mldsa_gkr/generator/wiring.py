"""Lower the public incidence and word routes to zkDSL."""
from statement_tags import NODE_TAG, PADDING_LEAF_TAG, REAL_LEAF_TAG, STATEMENT_TAG
from collections import defaultdict
from pathlib import Path
from family import at

HERE = Path(__file__).resolve().parent


def prod(parts):
    return " * ".join(parts) or "1"


def eq_points(a, b, n, off=0):
    return prod(f"(1 + {at(a,i+off)} + {at(b,i)})" for i in range(n))


def selector(name, lo, hi, value):
    return prod(at(name,k) if value >> k & 1 else f"(1 + {at(name,k)})" for k in range(lo,hi))


def intervals(lo, hi):
    while lo < hi:
        width = (hi - lo).bit_length() - 1
        if lo:
            width = min(width, (lo & -lo).bit_length() - 1)
        yield lo, width
        lo += 1 << width


def bdd():
    lines = []
    def node(i):
        return str(i) if i < 2 else f"v{i}"
    for line in (HERE / "bit-circuits.txt").read_text().splitlines():
        a, *args = line.split()
        if a == "family":
            family, side = args
            lines.append(f"\ndef inner_family_{family}_{side}(tau, ro):")
        elif a == "root":
            lines.append("    return " + node(int(args[0])))
        else:
            var = int(a)
            idx, l, h = map(int, args)
            x = at("tau", var) if var < 20 else at("ro", var-20)
            lo, hi = node(l), node(h)
            if l == 0:
                expr = x if h == 1 else f"{x} * {hi}"
            elif h == 0:
                expr = f"(1 + {x}) * {lo}"
            else:
                expr = f"{lo} + {x} * ({lo} + {hi})"
            lines.append(f"    v{idx} = {expr}")
    lines += ["", "def inner_families(tau, ro, theta):", "    lhs = 0", "    rhs = 0"]
    for i in range(17):
        for side in ("lhs", "rhs"):
            lines += [f"    v = inner_family_{i}_{side}(tau, ro)", f"    {side} += theta ** {i} * v"]
    lines.append("    return lhs, rhs")
    return "\n".join(lines)


def terminal_word(e, lane):
    k = 25*e + lane
    return k//14 + 128*(50+k%14)


def word_forms():
    words, consts = defaultdict(list), defaultdict(int)
    for line in (HERE / "word-incidence.txt").read_text().splitlines():
        idx, kind, val = line.split()
        idx, val = int(idx), int(val)
        if kind == "word":
            words[idx].append(val)
        else:
            assert kind == "constant"
            consts[idx] ^= val
    lines = ["def inner_words(tau, inst, theta, ro, rp, d0, d1, pg, bits, header):"]
    def emit(text):
        lines.append("    " + text)
    def tree(name, coordinate, bits):
        emit(f"buf_{name} = HeapBuf({(2 << bits)-2})")
        emit(f"eqtree({coordinate}, buf_{name}, {bits})")
        emit(f"{name} = buf_{name} * GEN ** {(1 << bits)-2}")
    tree("wdlo", "ro * GEN ** 6", 9)
    tree("wdhi", "ro * GEN ** 15", 9)
    tree("ht", "tau", 10)
    tree("kt", "inst * pg", 7)
    ids = {a for w in words.values() for a in w} | {terminal_word(e,l) for e in (20,21) for l in range(4)}
    for a in sorted(ids):
        emit(f"word_{a} = {at('wdlo', a%512)} * {at('wdhi',a//512)}")
    emit("head = 0")
    emit("output = 0")
    emit("rhs = 0")
    for idx in sorted(words.keys() | consts.keys()):
        if idx < 1024:
            coeff, total = f"theta ** 17 * {at('ht',idx)}", "head"
        else:
            t, l = divmod(idx-1024, 32)
            coeff, total = f"theta ** {19+l} * {at('kt',t)}", "output"
        emit(f"v = {coeff}")
        if words[idx]:
            emit(f"{total} += v * (" + " + ".join(f"word_{a}" for a in words[idx]) + ")")
        if consts[idx]:
            emit(f"rhs += v * {consts[idx]}")
    emit("tp = tau * GEN ** 20")
    emit("lhs = head * mldsa_eq(tp, rp, pg) + output * mldsa_eq(inst, rp, pg)")
    emit("p0 = mldsa_zero_basis(tp, pg)")
    emit("rest = mldsa_zero_basis(rp * GEN, pg * INV_GEN)")
    emit("r0 = (1 + rp[1]) * rest")
    emit("r1 = rp[1] * rest")
    def h(head, lane):
        return f"(theta ** 17 * {at('ht',32*head+lane)})"
    tag_r, tag_p = (int.from_bytes(x,"little") for x in (REAL_LEAF_TAG[8:], PADDING_LEAF_TAG[8:]))
    emit("idx = mldsa_position(tp, pg, const(2 ** 32))")
    emit("pad = mldsa_pad(tp, bits, pg)")
    emit(f"rhs += {h(20,1)} * ({tag_r} + idx + {tag_r^tag_p} * pad)")
    for l in (0,1):
        node, header = (int.from_bytes(tag[8*l:8*l+8], "little") for tag in (NODE_TAG,STATEMENT_TAG))
        emit(f"rhs += {h(21,l)} * ({node} + p0 * {node^header})")
    emit(f"rhs += p0 * ({h(21,2)} * header + {h(21,3)} + {h(21,8)})")
    emit(f"rhs += (1 + p0) * {h(21,10)} + {1<<63} * {h(21,16)}")
    # c = 2i+b shifts the position point one coordinate. The high bit selects internal/leaf children.
    emit("shift = mldsa_eq(tp, rp * GEN, pg * INV_GEN)")
    for side in (0,1):
        emit(f"child = {selector('rp',0,1,side)} * shift")
        emit(f"leaf = child * tp[pg * INV_GEN]")
        emit(f"node = child + leaf + p0 * r{side}")
        for l in range(4):
            emit(f"lhs += {h(21,2+4*side+l)} * (leaf * word_{terminal_word(20,l)} + node * word_{terminal_word(21,l)})")
    for l in range(4):
        emit(f"lhs += p0 * r1 * {h(21,4+l)} * word_{terminal_word(21,l)}")
    emit("lo0, hi0 = split_limbs(d0)")
    emit("lo1, hi1 = split_limbs(d1)")
    for l, limb in enumerate(("lo0","hi0","lo1","hi1")):
        emit(f"v = theta ** 18 * p0 * {selector('tau',0,2,l)}")
        emit(f"rhs += v * {limb}")
        emit(f"lhs += r0 * v * word_{terminal_word(21,l)}")
    emit("return lhs, rhs")
    return "\n".join(lines)

