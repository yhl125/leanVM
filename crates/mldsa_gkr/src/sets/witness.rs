use super::{GAMMA1, GAMMA2, Input, Params, Permutations, Result};
use crate::lattice::{Poly, Q, forward, inverse, unpack};

pub struct Position {
    pub params: &'static Params,
    pub permutations: Permutations,
    pub matrix_bytes: Vec<Vec<u8>>,
    pub matrix: Vec<Poly>,
    pub ball_bytes: Vec<u8>,
    pub ranks: Vec<u8>,
    pub cells: Vec<Poly>,
    pub transforms: Vec<Vec<Poly>>,
    pub quotients: Vec<Poly>,
    pub hints: Vec<Poly>,
    pub digits: Vec<u8>,
}

pub fn hints(p: &Params, data: &[u8]) -> Result<Vec<Poly>> {
    if data.len() != p.hint_limit + p.k {
        return Err("hint length");
    }
    let (indices, ends) = data.split_at(p.hint_limit);
    let mut first = 0;
    let mut result = vec![[0; 256]; p.k];
    for (poly, &end) in result.iter_mut().zip(ends) {
        let end = usize::from(end);
        if !(first..=p.hint_limit).contains(&end) {
            return Err("hint endpoint");
        }
        let bytes = &indices[first..end];
        if bytes.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err("hint order");
        }
        for &i in bytes {
            poly[usize::from(i)] = 1;
        }
        first = end;
    }
    if indices[first..].iter().any(|&b| b != 0) {
        return Err("hint padding");
    }
    Ok(result)
}

pub fn candidate(b: &[u8]) -> i64 {
    i64::from(u32::from_le_bytes([b[0], b[1], b[2] & 127, 0]))
}

pub fn digit(r: i64, hint: i64) -> i64 {
    let t = (r + GAMMA2 - 1) / (2 * GAMMA2);
    let low = r - 2 * GAMMA2 * t - i64::from(t == 16);
    (t + if low > 0 { hint } else { -hint }).rem_euclid(16)
}

pub fn lattice(r: Input<'_>) -> Result<Position> {
    let p = r.params;
    let hints = hints(p, &r.sig[p.hint_offset()..])?;
    let mut permutations = Permutations::new(p.slots);
    let mut matrix_bytes = Vec::new();
    let mut matrix = vec![[0; 256]; p.k * p.l];
    for (s, poly) in matrix.iter_mut().enumerate() {
        let input = [&r.pk[..32], &[(s % p.l) as u8, (s / p.l) as u8]].concat();
        let bytes = permutations.sponge(Some(s), &input, 0x1f, 6);
        let mut accepted = bytes.chunks_exact(3).map(candidate).filter(|&v| v < Q);
        for v in poly {
            *v = accepted.next().ok_or("matrix sampler domain")?;
        }
        matrix_bytes.push(bytes);
    }
    // Reserve the tr, mu and challenge slots. The challenge needs the sampled ball first.
    permutations.next = 1 + r.pk.len() / 136 + 1 + 1 + (64 + 128 * p.k) / 136;
    let ball_bytes = permutations.sponge(None, &r.sig[..p.prefix], 0x1f, 2);
    let mut choices = ball_bytes[8..].iter().copied();
    let mut cells = vec![[0; 256]];
    let mut ranks = Vec::new();
    for n in 0..p.tau {
        let i = 256 - p.tau + n;
        let j = choices.find(|&b| usize::from(b) <= i).ok_or("ball sampler domain")?;
        let mut next = cells[n];
        next[i] = next[usize::from(j)];
        next[usize::from(j)] = if ball_bytes[n / 8] >> (n % 8) & 1 == 0 {
            1
        } else {
            Q - 1
        };
        ranks.push(j);
        cells.push(next);
    }
    let mut transforms = Vec::new();
    for j in 0..p.l {
        let mut z = [0; 256];
        for (f, value) in z.iter_mut().enumerate() {
            let x = GAMMA1 - unpack(&r.sig[p.prefix..], 256 * j + f, 20);
            if x.abs() >= GAMMA1 - p.beta {
                return Err("z norm");
            }
            *value = x.rem_euclid(Q);
        }
        transforms.push(forward(z));
    }
    transforms.resize_with(p.l + p.k, Vec::new);
    for i in 0..p.k {
        transforms.push(forward(std::array::from_fn(|f| {
            unpack(&r.pk[32..], 256 * i + f, 10) << 13
        })));
    }
    let c = transforms.len();
    transforms.push(forward(cells[p.tau]));
    let mut quotients = vec![[0; 256]; p.k];
    let mut digits = vec![0; 128 * p.k];
    for i in 0..p.k {
        let y = std::array::from_fn(|f| {
            let sum = (0..p.l)
                .map(|j| matrix[i * p.l + j][f] * transforms[j][8][f])
                .sum::<i64>();
            let diff = sum - transforms[c][8][f] * transforms[p.l + p.k + i][8][f];
            quotients[i][f] = Q + diff.div_euclid(Q);
            diff.rem_euclid(Q)
        });
        let w = inverse(y);
        transforms[p.l + i] = forward(w);
        for (f, &x) in w.iter().enumerate() {
            digits[128 * i + f / 2] |= (digit(x, hints[i][f]) as u8) << (4 * (f % 2));
        }
    }
    Ok(Position {
        params: p,
        permutations,
        matrix_bytes,
        matrix,
        ball_bytes,
        ranks,
        cells,
        transforms,
        quotients,
        hints,
        digits,
    })
}

pub fn position(r: Input<'_>) -> Result<Position> {
    let mut w = lattice(r)?;
    let ps = &mut w.permutations;
    let ball_end = ps.ends.pop().unwrap();
    let next = std::mem::take(&mut ps.next);
    let tr = ps.sponge(None, r.pk, 0x1f, 1);
    let mu = ps.sponge(None, &[&tr[..64], &[0, 0], r.message].concat(), 0x1f, 1);
    let check = ps.sponge(None, &[&mu[..64], &w.digits].concat(), 0x1f, 1);
    if check[..r.params.prefix] != r.sig[..r.params.prefix] {
        return Err("challenge digest");
    }
    assert_eq!(ps.next + 2, next);
    ps.next = next;
    ps.ends.push(ball_end);
    Ok(w)
}
