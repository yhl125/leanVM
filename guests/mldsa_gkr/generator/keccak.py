"""Ethereum Keccak-256 for authenticating guest tables."""

from functools import lru_cache
from struct import pack, unpack

MASK = (1 << 64) - 1
RHO = (0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39,
       41, 45, 15, 21, 8, 18, 2, 61, 56, 14)
PI = tuple(i // 5 + 5 * ((2 * (i % 5) + 3 * (i // 5)) % 5) for i in range(25))
RC = (0x1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b,
      0x80000001, 0x8000000080008081, 0x8000000000008009, 0x8a, 0x88,
      0x80008009, 0x8000000a, 0x8000808b, 0x800000000000008b,
      0x8000000000008089, 0x8000000000008003, 0x8000000000008002,
      0x8000000000000080, 0x800a, 0x800000008000000a, 0x8000000080008081,
      0x8000000000008080, 0x80000001, 0x8000000080008008)


def permute(a):
    for rc in RC:
        c = [a[x] ^ a[5+x] ^ a[10+x] ^ a[15+x] ^ a[20+x] for x in range(5)]
        d = [c[x-1] ^ ((c[(x+1) % 5] << 1) & MASK) ^ (c[(x+1) % 5] >> 63)
             for x in range(5)]
        b = [0] * 25
        for i, n in enumerate(RHO):
            v = a[i] ^ d[i % 5]
            b[PI[i]] = ((v << n) & MASK) | (v >> (64-n))
        for i in range(0, 25, 5):
            v, w, x, y, z = b[i:i+5]
            a[i:i+5] = (v ^ (~w & x), w ^ (~x & y), x ^ (~y & z),
                        y ^ (~z & v), z ^ (~v & w))
        a[0] ^= rc
    return a


@lru_cache(maxsize=1024)
def keccak(data):
    padded = bytearray(data)
    padded.extend(bytes(136 - len(data) % 136))
    padded[len(data)] = 1
    padded[-1] ^= 128
    state = [0] * 25
    for offset in range(0, len(padded), 136):
        words = unpack("<17Q", padded[offset:offset+136])
        state[:17] = [a ^ b for a, b in zip(state, words)]
        permute(state)
    return pack("<4Q", *state[:4])
