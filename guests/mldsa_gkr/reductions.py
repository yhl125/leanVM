def mldsa_eqtree(point_ptr, out, n_coords: Const):
    # The eq tensor of the n_coords challenges at point_ptr[0..n_coords), built by
    # doubling into out (size 2^(n_coords+1) - 2); the final 2^n_coords values start
    # at offset 2^n_coords - 2.
    r0 = point_ptr[GEN ** 0]
    out[GEN ** 0] = 1 + r0
    out[GEN ** 1] = r0
    for t in unroll(1, n_coords):
        rt = point_ptr[GEN ** t]
        one_plus_rt = 1 + rt
        prev = out * GEN ** (2 ** t - 2)
        lo = out * GEN ** (2 ** (t + 1) - 2)
        hi = lo * GEN ** (2 ** t)
        if const(t // 3 == 0):
            for j in unroll(0, 2 ** t):
                pw = prev[GEN ** j]
                lo[GEN ** j] = pw * one_plus_rt
                hi[GEN ** j] = pw * rt
        else:
            for x in mul_range(1, GEN ** (2 ** (t - 3))):
                src = prev * x ** 8
                left = lo * x ** 8
                right = hi * x ** 8
                for j in unroll(0, 8):
                    pw = src[GEN ** j]
                    left[GEN ** j] = pw * one_plus_rt
                    right[GEN ** j] = pw * rt
    return

def mldsa_inner_groups(sp, words, end):
    chain = HeapBuf(end * GEN)
    chain[1] = sp
    for x in mul_range(1, end):
        src = words * x ** 4
        rate = StackBuf(8)
        for j in unroll(0, 4):
            fs_pack(rate, j, src[GEN ** j], DS_OBSERVE)
        nxt = fs_perm(chain[x], rate, 4)
        fs_store(chain * x, 1, 1, nxt)
    return chain[end]

def mldsa_inner_draws(sp, words, draws, end, blocks: Const, rem: Const, stride: Const):
    chain = HeapBuf(end * GEN)
    chain[1] = sp
    for x in mul_range(1, end):
        src = words * x ** stride
        if const(blocks == 0):
            cap = chain[x]
        else:
            cap = mldsa_inner_groups(chain[x], src, GEN ** blocks)
        rate = StackBuf(8)
        for j in unroll(0, rem):
            fs_pack(rate, j, src[GEN ** (blocks * 4 + j)], DS_OBSERVE)
        nxt, val = squeeze(cap, rate, rem)
        draws[x] = val
        fs_store(chain * x, 1, 1, nxt)
    return chain[end]
