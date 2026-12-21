from pathlib import Path
from runpy import run_path

derive = run_path(str(Path(__file__).resolve().parents[3] / "parameters" / "derive.py"))["derive"]


class Row:
    def __init__(self, set_id=44):
        self.p = derive(set_id)
        self.ncol = 0; self.npub = 0; self.ands = []; self.zeros = []; self.zprods = []; self.pubsel = []
    def pub(self, n): self.npub += n; return [(frozenset([-(self.npub - n + k) - 1]), 0) for k in range(n)]
    def col(self): self.ncol += 1; return (frozenset([self.ncol - 1]), 0)
    def inp(self, n): return [self.col() for _ in range(n)]
    def c(self, bit): return (frozenset(), bit & 1)
    def cb(self, v, n): return [self.c(v >> k) for k in range(n)]
    def bit_xor(self, a, b):
        form = (a[0] ^ b[0], a[1] ^ b[1])
        return form
    def bit_not(self, a): return (a[0], a[1] ^ 1)
    def bit_and(self, l, r):
        if not l[0]: return r if l[1] else self.c(0)     # literal constant operand: fold
        if not r[0]: return l if r[1] else self.c(0)
        o = self.col(); self.ands.append((o, l, r)); return o
    def zero(self, f): self.zeros.append(f)                 # row constraint  f = 0          (no column)
    def zprod(self, l, r): self.zprods.append((l, r))       # row constraint  l*r = 0        (no column)
    def fa(self, p, q, c): return self.bit_xor(self.bit_xor(p, q), c), self.bit_xor(self.bit_and(self.bit_xor(p, c), self.bit_xor(q, c)), c)
    def add(self, xs, ys, cin=None):
        c = cin if cin is not None else self.c(0); out = []
        for k in range(max(len(xs), len(ys))):
            p = xs[k] if k < len(xs) else self.c(0); q = ys[k] if k < len(ys) else self.c(0)
            t, c = self.fa(p, q, c); out.append(t)
        return out, c
    def sub(self, xs, ys):                               # xs - ys mod 2^len(xs); carry = [xs >= ys]
        ys = list(ys) + [self.c(0)] * (len(xs) - len(ys))
        return self.add(xs, [self.bit_not(y) for y in ys], self.c(1))
    def mux(self, sel, hi, lo): return [self.bit_xor(l, self.bit_and(sel, self.bit_xor(h, l))) for h, l in zip(hi, lo)]
    def csubq(self, v):                                  # 24-bit v < 2q  ->  v mod q
        d, ge = self.sub(v, self.cb(self.p.q, 24)); return self.mux(ge, d[:23], v[:23])
    def addq(self, a, t): u, c = self.add(a, t); return self.csubq(u + [c])
    def subq(self, a, t):
        d, ge = self.sub(a, t); lt = self.bit_not(ge)
        return self.add(d, [lt if (self.p.q >> k) & 1 else self.c(0) for k in range(23)])[0]
    def mul(self, xs, ys):
        acc = [self.c(0)] * (len(xs) + len(ys))
        for i in range(len(ys)):
            u, c = self.add(acc[i:i + len(xs)], [self.bit_and(xs[j], ys[i]) for j in range(len(xs))])
            acc[i:i + len(xs)] = u; acc[i + len(xs)] = c
        return acc
    def eqc(self, bits, pub):                            # [bits == pub]
        acc = self.bit_not(self.bit_xor(bits[0], pub[0]))
        for b in range(1, len(bits)): acc = self.bit_and(acc, self.bit_not(self.bit_xor(bits[b], pub[b])))
        return acc
def pair(R, u, v): t = R.bit_and(u, v); return [R.bit_xor(R.bit_xor(R.bit_not(u), v), t), R.bit_xor(u, t), R.bit_xor(v, t), t]
def onehot4(R, w):
    lo, hi = pair(R, w[0], w[1]), pair(R, w[2], w[3]); oh = [[None] * 4 for _ in range(4)]
    for a in (1, 2, 3):
        for b in (1, 2, 3): oh[a][b] = R.bit_and(lo[a], hi[b])
    for b in (1, 2, 3): oh[0][b] = R.bit_xor(hi[b], R.bit_xor(R.bit_xor(oh[1][b], oh[2][b]), oh[3][b]))
    for a in range(4): oh[a][0] = R.bit_xor(lo[a], R.bit_xor(R.bit_xor(oh[a][1], oh[a][2]), oh[a][3]))
    return [oh[d & 3][d >> 2] for d in range(16)]
def onehot3(R, w):
    lo = pair(R, w[0], w[1]); h1 = [R.bit_and(lo[a], w[2]) for a in (1, 2, 3)]
    h = [R.bit_xor(w[2], R.bit_xor(R.bit_xor(h1[0], h1[1]), h1[2]))] + h1
    return [R.bit_xor(lo[a], h[a]) for a in range(4)] + h
def csa(R, p, q, r, n):
    s, c = [], [R.c(0)]
    for k in range(n):
        u, v = R.fa(*[(t[k] if k < len(t) else R.c(0)) for t in (p, q, r)]); s.append(u); c.append(v)
    return s, c
def BF(set_id=44):        # public columns PT[w][d][m] = bit m of (d * zeta * 16^w mod q); zeta = ZETAS[2^s + (m_row >> (7-s))]
    R = Row(set_id); a = R.inp(23); b = R.inp(23); S = []
    for w in range(6):
        oh = onehot4(R, b[4 * w:4 * w + 4]) if w < 5 else onehot3(R, b[20:23])
        Sw = R.inp(23); R.pubsel.append((w, oh, Sw)); S.append(Sw)   # constraint Sw[m] + sum_d oh[d]*PT[w][d][m] = 0
    x1, linear = csa(R, S[0], S[1], S[2], 23); x2, quadratic = csa(R, S[3], S[4], S[5], 23)
    x3, c3 = csa(R, x1, linear, x2, 24); x4, c4 = csa(R, x3, c3, quadratic, 25)
    residue, _ = R.add(x4 + [R.c(0)], c4[:26])
    lo, hi = residue[:23], residue[23:26]
    u, cu = R.add(lo[13:], hi); f, _ = R.sub(lo[:13] + u + [cu], hi)
    t = R.csubq(f)
    return R, dict(a=a, b=b, S=S, ap=R.addq(a, t), bp=R.subq(a, t))
def POINTWISE(set_id=44):        # q^2 + sum_j A_j Z_j + (K << 13) == C*T + Y + (K << 23) + K   over 50 bits
    R = Row(set_id); A = [R.inp(23) for _ in range(R.p.l)]; Z = [R.inp(23) for _ in range(R.p.l)]
    C = R.inp(23); T = R.inp(23); Y = R.inp(23); K = R.inp(26); z = R.c(0)
    lhs = R.cb(R.p.q ** 2, 50)
    for j in range(R.p.l): lhs, _ = R.add(lhs, R.mul(A[j], Z[j]) + [z] * 4)
    lhs, _ = R.add(lhs, [z] * 13 + K + [z] * 11)
    rhs, _ = R.add(R.mul(C, T) + [z] * 4, Y + [z] * 27)
    rhs, _ = R.add(rhs, [z] * 23 + K + [z]); rhs, _ = R.add(rhs, K + [z] * 24)
    for p, q in zip(lhs, rhs): R.zero(R.bit_xor(p, q))
    return R, dict(A=A, Z=Z, C=C, T=T, Y=Y, K=K)
def ROUNDING(set_id=44):        # r canonical; t = floor((r+G-1)/2G); v = remainder; digit = UseHint(h, r)
    R = Row(set_id)
    G, m = R.p.gamma2, R.p.m
    tw, vw = m.bit_length(), (2 * G - 1).bit_length()
    r = R.inp(23); h = R.col(); t = R.inp(tw); v = R.inp(vw); z = R.c(0)
    R.zero(R.sub(r + [z], R.cb(R.p.q, 24))[1])                                   # r < q
    lhs, lc = R.add(r, R.cb(G - 1, 23)); acc = [z] * 24
    if set_id == 44:
        for sh in range(vw):
            if (2 * G >> sh) & 1:
                acc, _ = R.add(acc, [z] * sh + t + [z] * (24 - tw - sh))
    else:
        # 2G has consecutive set bits. Subtraction keeps both operands in 24 bits.
        lo = (2 * G & -(2 * G)).bit_length() - 1
        assert 2 * G == (1 << vw) - (1 << lo) and tw + vw == 24
        acc, _ = R.sub([z] * vw + t, [z] * lo + t)
    rhs, _ = R.add(acc, v + [z] * (24 - vw))
    for p, q in zip(lhs + [lc], rhs): R.zero(R.bit_xor(p, q))                      # r + G - 1 == 2G*t + v
    R.zero(R.sub(v, R.cb(2 * G, vw))[1])                                     # v < 2G
    pos0 = R.sub(v, R.cb(G, vw))[1]                                          # v >= G  <=>  r0 > 0 (t < m)
    if set_id != 44:
        # The low bits reduce t modulo m. At t=m the exceptional low digit is nonpositive.
        assert m == 1 << R.p.w_bits
        high = t[:R.p.w_bits]
        pos = R.bit_and(pos0, R.bit_not(t[-1]))
        one = R.cb(1, len(high))
        up, down = R.add(high, one)[0], R.sub(high, one)[0]
        return R, dict(r=r, h=h, t=t, v=v, digit=R.mux(h, R.mux(pos, up, down), high))
    # Preserve the legacy factorizations and column order.
    e44 = R.bit_and(R.bit_and(t[2], t[3]), R.bit_and(t[5], R.bit_not(t[4])))
    r1 = [R.bit_xor(tb, e44) if (m >> k) & 1 else tb for k, tb in enumerate(t)]
    pos = R.bit_and(pos0, R.bit_not(e44))
    inc, _ = R.add(r1, R.cb(1, tw))
    w43 = R.bit_and(R.bit_and(R.bit_and(r1[0], r1[1]), R.bit_and(r1[3], r1[5])), R.bit_and(R.bit_not(r1[2]), R.bit_not(r1[4])))
    up = [R.bit_xor(b, w43) if (m >> k) & 1 else b for k, b in enumerate(inc)]
    dec, _ = R.sub(r1, R.cb(1, tw))
    zero = R.bit_and(R.bit_and(R.bit_and(R.bit_not(r1[0]), R.bit_not(r1[1])), R.bit_and(R.bit_not(r1[2]), R.bit_not(r1[3]))), R.bit_and(R.bit_not(r1[4]), R.bit_not(r1[5])))
    down = [R.bit_xor(b, zero) if (((1 << tw) - m) >> k) & 1 else b for k, b in enumerate(dec)]
    return R, dict(r=r, h=h, t=t, v=v, digit=R.mux(h, R.mux(pos, up, down), r1))
def RESPONSE(set_id=44):
    R = Row(set_id)
    p = R.p
    f = R.inp(p.z_bits)
    zc = R.csubq(R.sub(R.cb(p.q + p.gamma1, 24), f)[0])
    R.zero(R.bit_not(R.sub(f, R.cb(p.beta + 1, p.z_bits))[1]))
    R.zero(R.sub(f, R.cb(2 * p.gamma1 - p.beta, p.z_bits))[1])
    return R, dict(f=f, zc=zc)
def MATRIX_SAMPLING(set_id=44):        # public mask act(u) = [u < 336]; leaf uses act * em
    R = Row(set_id); v = R.inp(23); o = R.inp(9)
    acc = R.bit_not(R.sub(v + [R.c(0)], R.cb(R.p.q, 24))[1]); em = R.bit_and(acc, R.bit_not(o[8]))
    return R, dict(v=v, ord=o, em=em, nxt=R.add(o, [acc])[0])
def CHALLENGE_SAMPLING(set_id=44):        # public mask act(u) = [u < 264]; leaf uses act * eff
    R = Row(set_id); y = R.inp(8); n = R.inp(6)
    le = R.sub(R.add(n + [R.c(0)] * 2, R.cb(R.p.n - R.p.tau, 8))[0], y)[1]
    a, b, c, d, e, f = [v if R.p.tau >> i & 1 else R.bit_not(v) for i, v in enumerate(n)]
    done = R.bit_and(R.bit_and(R.bit_and(a, b), R.bit_and(c, f)), R.bit_and(d, e))
    eff = R.bit_and(le, R.bit_not(done))
    return R, dict(y=y, n=n, eff=eff, nxt=R.add(n, [eff])[0])
def HINT_ENDPOINTS(set_id=44):
    R = Row(set_id)
    e = [R.inp(8) for _ in range(R.p.k)]
    for prev, end in zip(e, e[1:]):
        R.zero(R.bit_not(R.sub(end, prev)[1]))
    R.zero(R.bit_not(R.sub(R.cb(R.p.hint_limit, 8), e[-1])[1]))
    return R, dict(e=e)
def HINT_DECODING(e, R):
    assert len(e) == R.p.k
    y = R.inp(8); py = R.inp(8); sb = R.pub(8); nz = R.pub(1)[0]
    g = [R.sub(sb, end)[1] for end in e]
    eq = [R.eqc(end, sb) for end in e[:-1]]
    nf = R.bit_not(eq[0])
    for first in eq[1:]:
        nf = R.bit_and(nf, R.bit_not(first))
    active = R.bit_not(g[-1]); an = R.bit_and(active, nf)
    R.zprod(an, R.bit_and(nz, R.sub(py, y)[1]))
    for yb in y: R.zprod(g[-1], yb)
    # On sorted endpoints each index bit toggles at multiples of its place value.
    poly = []
    for b in range((R.p.k - 1).bit_length()):
        bit = R.c(0)
        for j in range(1 << b, R.p.k, 1 << b):
            bit = R.bit_xor(bit, g[j-1])
        poly.append(bit)
    return R, dict(y=y, py=py, sb=sb, nz=nz, active=active, poly=poly)
def SPARSE_CHALLENGE(J, cj, s, R=None):   # J, cj, s: views of SAMPLE_INDICES. Public columns: kb = 8 bits of k; eqi = [rank < tau and k == n - tau + rank]
    R = R or Row(); cur = R.inp(2); kb = R.pub(8); eqi = R.pub(1)[0]; eqj = R.eqc(J, kb); nxt = []
    for x, new in ((0, R.bit_not(s)), (1, s)):
        mid = R.bit_xor(cur[x], R.bit_and(eqi, R.bit_xor(cur[x], cj[x])))
        nxt.append(R.bit_xor(mid, R.bit_and(eqj, R.bit_xor(mid, new)))); R.zprod(eqj, R.bit_xor(cur[x], cj[x]))
    return R, dict(cur=cur, nxt=nxt, kb=kb, eqi=eqi)
