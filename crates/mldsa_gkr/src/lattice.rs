use std::sync::LazyLock;

pub const Q: i64 = 8_380_417;
pub const G: i64 = 95_232;
pub type Poly = [i64; 256];

pub fn unpack(bytes: &[u8], i: usize, width: usize) -> i64 {
    let offset = i * width;
    let start = offset / 8;
    let count = ((offset % 8 + width).div_ceil(8)).min(4);
    let mut word = [0u8; 4];
    word[..count].copy_from_slice(&bytes[start..start + count]);
    i64::from((u32::from_le_bytes(word) >> (offset % 8)) & ((1 << width) - 1))
}

static ZETAS: LazyLock<Poly> = LazyLock::new(|| {
    let mut powers = [1; 256];
    for i in 1..256 {
        powers[i] = powers[i - 1] * 1753 % Q;
    }
    std::array::from_fn(|i| powers[(i as u8).reverse_bits() as usize])
});

pub fn twiddle(s: usize, m: usize) -> i64 {
    ZETAS[(1 << s) + (m >> (7 - s))]
}

pub fn forward(mut poly: Poly) -> Vec<Poly> {
    let mut stages = vec![poly];
    for s in 0..8 {
        let half = 128 >> s;
        for m in 0..128 {
            let lo = 2 * (m & !(half - 1)) + (m & (half - 1));
            let a = poly[lo];
            let b = poly[lo + half] * twiddle(s, m) % Q;
            poly[lo] = (a + b) % Q;
            poly[lo + half] = (a - b).rem_euclid(Q);
        }
        stages.push(poly);
    }
    stages
}

pub fn inverse(mut poly: Poly) -> Poly {
    let mut idx = 256;
    for stage in 0..8 {
        let half = 1 << stage;
        for start in (0..256).step_by(2 * half) {
            idx -= 1;
            for lo in start..start + half {
                let (a, b) = (poly[lo], poly[lo + half]);
                poly[lo] = (a + b) % Q;
                poly[lo + half] = ((b - a) * ZETAS[idx]).rem_euclid(Q);
            }
        }
    }
    poly.map(|x| x * 8_347_681 % Q)
}

pub fn hints(sig: &[u8]) -> Result<[Poly; 4], &'static str> {
    let mut first = 0;
    let mut hints = [[0; 256]; 4];
    for (i, poly) in hints.iter_mut().enumerate() {
        let end = usize::from(sig[2416 + i]);
        if !(first..=80).contains(&end) {
            return Err("hint endpoint");
        }
        let bytes = &sig[2336 + first..2336 + end];
        if bytes.windows(2).any(|p| p[0] >= p[1]) {
            return Err("hint order");
        }
        for &k in bytes {
            poly[k as usize] = 1;
        }
        first = end;
    }
    if sig[2336 + first..2416].iter().any(|&b| b != 0) {
        return Err("hint padding");
    }
    Ok(hints)
}

pub fn digit(r: i64, hint: i64) -> i64 {
    let t = (r + G - 1) / (2 * G);
    let (hi, lo) = if t == 44 { (0, r - Q) } else { (t, r - 2 * G * t) };
    (hi + if lo > 0 { hint } else { -hint }).rem_euclid(44)
}

#[test]
fn transform_round_trip() {
    let x = std::array::from_fn(|i| (i as i64 * 74_927 + 5) % Q);
    assert_eq!(inverse(forward(x)[8]), x);
}
