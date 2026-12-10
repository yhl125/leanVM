pub(crate) mod batch;

use crate::lattice::{self, Poly, Q};
use crate::sponge::{Permutations, permutation_slot};

pub struct Position {
    pub permutations: Permutations,
    pub matrix_bytes: Vec<Vec<u8>>,
    pub matrix: [Poly; 16],
    pub ball_bytes: Vec<u8>,
    pub ranks: Vec<u8>,
    pub cells: Vec<Poly>,
    pub transforms: Vec<Vec<Poly>>,
    pub quotients: [Poly; 4],
    pub hints: [Poly; 4],
    pub digits: Vec<u8>,
}

pub fn position(pk: &[u8], msg: &[u8], sig: &[u8]) -> Result<Position, &'static str> {
    if (pk.len(), msg.len(), sig.len()) != (crate::PUBLIC_KEY_BYTES, crate::MESSAGE_BYTES, crate::SIGNATURE_BYTES) {
        return Err("input length");
    }
    let mut position = lattice_position(pk, sig)?;
    let ps = &mut position.permutations;
    let tr = ps.sponge(&(0..10).map(permutation_slot).collect::<Vec<_>>(), 136, 0x1f, pk);
    let mu = ps.sponge(&[permutation_slot(10)], 136, 0x1f, &[&tr[..64], &[0, 0], msg].concat());
    let check = ps.sponge(
        &(11..18).map(permutation_slot).collect::<Vec<_>>(),
        136,
        0x1f,
        &[&mu[..64], &position.digits].concat(),
    );
    if check[..32] != sig[..32] {
        return Err("challenge digest");
    }
    Ok(position)
}

pub(crate) fn lattice_position(pk: &[u8], sig: &[u8]) -> Result<Position, &'static str> {
    let hints = lattice::hints(sig)?;
    let mut permutations = Permutations::default();
    let mut matrix_bytes = Vec::new();
    let mut matrix = [[0; 256]; 16];
    for (s, poly) in matrix.iter_mut().enumerate() {
        let input = [&pk[..32], &[s as u8 % 4, s as u8 / 4]].concat();
        let blocks: Vec<_> = (8 * s..8 * s + 6).collect();
        let bytes = permutations.sponge(&blocks, 168, 0x1f, &input);
        let mut accepted = bytes
            .chunks_exact(3)
            .map(|c| i64::from(u32::from_le_bytes([c[0], c[1], c[2] & 127, 0])))
            .filter(|&x| x < Q);
        for v in poly {
            *v = accepted.next().ok_or("matrix sampler domain")?;
        }
        matrix_bytes.push(bytes);
    }
    let ball_bytes = permutations.sponge(&[permutation_slot(18), permutation_slot(19)], 136, 0x1f, &sig[..32]);
    let signs = u64::from_le_bytes(ball_bytes[..8].try_into().unwrap());
    let mut bytes = ball_bytes[8..].iter().copied();
    let mut cells = vec![[0; 256]];
    let mut ranks = vec![];
    for n in 0..39 {
        let i = 217 + n;
        let j = bytes.find(|&u| usize::from(u) <= i).ok_or("ball sampler domain")?;
        let mut next = cells[n];
        next[i] = next[j as usize];
        next[j as usize] = if signs >> n & 1 == 0 { 1 } else { Q - 1 };
        cells.push(next);
        ranks.push(j);
    }
    let mut polys = [[0; 256]; 13];
    for i in 0..4 {
        for k in 0..256 {
            let z = (1 << 17) - lattice::unpack(&sig[32..2336], i * 256 + k, 18);
            if z.abs() > 130993 {
                return Err("z norm");
            }
            polys[i][k] = z.rem_euclid(Q);
            polys[8 + i][k] = lattice::unpack(&pk[32..], i * 256 + k, 10) << 13;
        }
    }
    polys[12] = cells[39];
    let mut transforms: Vec<_> = polys.into_iter().map(lattice::forward).collect();
    let mut quotients = [[0; 256]; 4];
    let mut digits = vec![0u8; 768];
    for i in 0..4 {
        let y = std::array::from_fn(|k| {
            let sum: i64 = (0..4).map(|j| matrix[4 * i + j][k] * transforms[j][8][k]).sum();
            let diff = sum - transforms[12][8][k] * transforms[8 + i][8][k];
            quotients[i][k] = Q + diff.div_euclid(Q);
            diff.rem_euclid(Q)
        });
        let w = lattice::inverse(y);
        transforms[4 + i] = lattice::forward(w);
        assert_eq!(transforms[4 + i][8], y);
        for k in 0..256 {
            let d = lattice::digit(w[k], hints[i][k]);
            let offset = 6 * (256 * i + k);
            for b in 0..6 {
                digits[(offset + b) / 8] |= ((d >> b & 1) as u8) << ((offset + b) % 8);
            }
        }
    }
    Ok(Position {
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

#[test]
fn dummy_lattice_and_challenge() {
    let r = crate::padding();
    let w = position(r.pk, r.message, &crate::PADDING_RECORD[crate::SIGNATURE_OFFSET..]).unwrap();
    assert_eq!(w.cells[39].iter().filter(|&&x| x != 0).count(), 39);
}

#[cfg(test)]
use mldsa_test_fixtures as fixtures;

#[test]
fn independent_fips_records() {
    for fixture in fixtures::fixtures() {
        let result = position(&fixture.pk, &fixture.message, &fixture.signature);
        let observed = if result.is_ok() { "accept" } else { "reject" };
        let reason = result.err().unwrap_or("checked witness");
        if fixture.expected == "reject" {
            assert_eq!(reason, fixture.reason, "{}", fixture.name);
        }
        fixtures::assert_verdict(fixture.name, fixture.expected, observed, reason, "witness::position");
    }
}
