def mldsa_gkr_small_basis(point, n: Const):
    if const(n == 0):
        leaf = HeapBuf(1)
        leaf[1] = 1
    else:
        tree = HeapBuf(GEN ** (2 ** (n + 1) - 2))
        mldsa_eqtree(point, tree, n)
        leaf = tree * GEN ** (2 ** n - 2)
    return leaf

def mldsa_gkr_tensor(out, low, high, end):
    for i in mul_range(1, end):
        dst = out * i ** 16
        h = high[i]
        for j in unroll(0, 16):
            dst[GEN ** j] = h * low[GEN ** j]
    return

def mldsa_gkr_live_basis(point, n: Const, width: Const):
    if const(n // 5 == 0):
        out = mldsa_gkr_small_basis(point, n)
    else:
        out = HeapBuf(GEN ** width)
        low = mldsa_gkr_small_basis(point, 4)
        high = mldsa_gkr_small_basis(point * GEN ** 4, n - 4)
        mldsa_gkr_tensor(out, low, high, GEN ** (width // 16))
        for j in unroll(16 * (width // 16), width):
            out[GEN ** j] = high[GEN ** (width // 16)] * low[GEN ** (j - 16 * (width // 16))]
    return out

def mldsa_gkr_basis(point, n: Const):
    return mldsa_gkr_live_basis(point, n, 2 ** n)

def mldsa_gkr_dot(a, b, end):
    sums = HeapBuf(end * GEN)
    sums[1] = 0
    for i in mul_range(1, end):
        sums[i * GEN] = sums[i] + a[i] * b[i]
    return sums[end]

def mldsa_gkr_inner_blocks(a, b, end):
    sums = HeapBuf(end * GEN)
    sums[1] = 0
    for i in mul_range(1, end):
        left = a * i ** 16
        right = b * i ** 16
        val = sums[i]
        for j in unroll(0, 16):
            val += left[GEN ** j] * right[GEN ** j]
        sums[i * GEN] = val
    return sums[end]

def mldsa_gkr_inner(a, b, width: Const):
    val = mldsa_gkr_inner_blocks(a, b, GEN ** (width // 16))
    for j in unroll(16 * (width // 16), width):
        val += a[GEN ** j] * b[GEN ** j]
    return val

def mldsa_gkr_norm(claim, prev, messages, draws, end):
    state = HeapBuf(end * GEN)
    state[1] = claim
    for i in mul_range(1, end):
        x = draws[i]
        r = prev[i]
        q = messages * i ** 2
        state[i * GEN] = state[i] + (r + x) * q[1] + (r + x * x) * q[GEN]
    return state[end]

def mldsa_gkr_embedding(s):
    s_powers = StackBuf(KECCAK_FAC_DEG)
    s_powers[0] = 1
    s_powers[1] = s
    for b in unroll(2, KECCAK_FAC_DEG):
        s_powers[b] = s_powers[b - 1] * s
    factors = StackBuf(KECCAK_EMB_CELLS)
    for f in unroll(0, KECCAK_FAC_N):
        acc = 0
        for t in unroll(KECCAK_FAC_START[f], KECCAK_FAC_START[f + 1]):
            acc += s_powers[KECCAK_FAC_IDX[t]]
        factors[f] = acc
    for t in unroll(0, len(KECCAK_EMB_A)):
        factors[KECCAK_FAC_N + t] = factors[KECCAK_EMB_A[t]] * factors[KECCAK_EMB_B[t]]
    mu = HeapBuf(16)
    kappa = 0
    for i in unroll(0, 16):
        mu[GEN ** i] = factors[KECCAK_EMB_OUT[i]]
        kappa += factors[KECCAK_EMB_OUT[i]]
    return mu, kappa

def mldsa_gkr_projection(mu, product):
    readers = StackBuf(KECCAK_PROJ_CELLS)
    for i in unroll(0, 16):
        readers[i] = mu[GEN ** i]
    for t in unroll(0, len(KECCAK_PROJ_A)):
        readers[16 + t] = readers[KECCAK_PROJ_A[t]] + readers[KECCAK_PROJ_B[t]]
    value = 0
    for i in unroll(0, 47):
        value += readers[KECCAK_PROJ_OUT[i]] * product[GEN ** i]
    return value

def mldsa_gkr_fixed(claim, mu, pack, weights, msg, ch, kp: Const, b: Const, width: Const):
    assert mldsa_gkr_projection(mu, msg) == claim
    s = ch[1]
    mu2, kappa = mldsa_gkr_embedding(s)
    value = msg[GEN ** 46]
    for j in unroll(1, 47):
        value = value * s + msg[GEN ** (46 - j)]
    pack2 = ch * GEN
    value = mldsa_gkr_norm(value, pack, msg * GEN ** 48, pack2, GEN ** kp)
    local = pack2 * GEN ** kp
    q = msg * GEN ** (48 + 2 * kp)
    for j in unroll(0, b):
        x = local[GEN ** j]
        quadratic_term = q[GEN ** (3 * j + 1)]
        c3 = q[GEN ** (3 * j + 2)]
        value = q[GEN ** (3 * j)] + x * (value + quadratic_term + c3 + x * (quadratic_term + x * c3))
    w = mldsa_gkr_live_basis(local, b, width)
    t = q * GEN ** (3 * b)
    assert value == mldsa_gkr_inner(w, weights, width) * (kappa * t[1] + t[GEN] * t[GEN ** 2])
    beta = local[GEN ** b]
    return t[1] + beta * (t[GEN] + beta * t[GEN ** 2]), mu2, pack2, w, beta

def mldsa_gkr_product_tree(stream, ch, root, pointout, depth: Const):
    points = HeapBuf(GEN ** (depth * (depth + 1) // 2))
    value = root
    prev = ch
    for j in unroll(0, depth):
        msg = stream * GEN ** (j * (j + 1))
        draw = ch * GEN ** (j * (j + 1) // 2)
        value = mldsa_gkr_norm(value, prev, msg, draw, GEN ** j)
        a = msg[GEN ** (2 * j)]
        b = msg[GEN ** (2 * j + 1)]
        assert value == a * b
        y = draw[GEN ** j]
        value = a + y * (a + b)
        prev = points * GEN ** (j * (j + 1) // 2)
        prev[1] = y
        for i in mul_range(1, GEN ** j):
            prev[i * GEN] = draw[i]
    for i in mul_range(1, GEN ** depth):
        pointout[i] = prev[i]
    return value

def mldsa_gkr_map_coeffs(ch):
    cs = HeapBuf(64)
    for b in unroll(0, 8):
        v = ch[GEN ** (8 + b)]
        for j in unroll(0, 8):
            cs[GEN ** (8 * j + b)] = ch[GEN ** j] * v
            if const(j != 7):
                for k in unroll(0, 8):
                    v = v * v
    return cs

def mldsa_gkr_tap_sum(w, indices, end):
    sums = HeapBuf(end * GEN)
    sums[1] = 0
    for i in mul_range(1, end):
        sums[i * GEN] = sums[i] + w[indices[i]]
    return sums[end]

@inline
def mldsa_gkr_tap_group(w, indices, n: Const):
    if const(n // 33 == 0):
        total = 0
        for j in unroll(0, n):
            total += w[indices[GEN ** j]]
    else:
        total = mldsa_gkr_tap_sum(w, indices, GEN ** n)
    return total

def mldsa_gkr_transpose_rows(out, w, beta, indices, end, nz: Const, nx: Const, ny: Const):
    beta2 = beta * beta
    for i in mul_range(1, end):
        row = indices * i ** (1 + nz + nx + ny)
        z = mldsa_gkr_tap_group(w, row * GEN, nz)
        x = mldsa_gkr_tap_group(w, row * GEN ** (1 + nz), nx)
        y = mldsa_gkr_tap_group(w, row * GEN ** (1 + nz + nx), ny)
        out[row[1]] = z + beta * x + beta2 * y
    return
