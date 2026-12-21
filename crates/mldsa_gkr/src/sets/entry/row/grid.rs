//! Quadratic values on {0,1,infinity}. At infinity the product of the two
//! slopes survives. Gate bytes index eight weights and choice bytes index eight positions.
use super::*;
use crate::common::transpose_bits;

#[path = "carryless.rs"]
mod carryless;

struct Nodes {
    // First the Boolean vertices, then the infinity nodes in construction order.
    parents: Vec<(usize, usize)>,
    digits: Vec<usize>,
}

impl Nodes {
    fn new(ell: usize) -> Self {
        let count = 3usize.pow(ell as u32);
        let mut slots = vec![usize::MAX; count];
        let mut digits = Vec::with_capacity(count);
        for vertex in 0..1 << ell {
            let id = (0..ell).rev().fold(0, |v, d| 3 * v + ((vertex >> d) & 1));
            slots[id] = vertex;
            digits.push(id);
        }
        let mut parents = Vec::new();
        for id in 0..count {
            if slots[id] == usize::MAX {
                let step = (0..ell)
                    .map(|k| 3usize.pow(k as u32))
                    .find(|k| (id / k) % 3 == 2)
                    .unwrap();
                parents.push((slots[id - 2 * step], slots[id - step]));
                slots[id] = digits.len();
                digits.push(id);
            }
        }
        Self { parents, digits }
    }
}

fn word(b: &Batch, inst: usize, col: usize, pos: usize, row: usize) -> u64 {
    let t = &b.layout.tables[inst];
    if col < t.views {
        let (src, r) = if inst == SPARSE_CHALLENGE {
            (SAMPLE_INDICES, row / 256)
        } else {
            (HINT_ENDPOINTS, 0)
        };
        return 0u64.wrapping_sub(stack_bit(
            &b.stack,
            b.positions.len(),
            pos,
            b.layout.planes.columns[src][col] + r,
        ) as u64);
    }
    b.stack
        [(b.layout.planes.columns[inst][col - t.views] / 64 + row / 64) * b.positions.len() + pos]
        .0
}

pub(super) fn materialize(b: &Batch, inst: usize, point: &[F192]) -> Grid {
    let t = &b.layout.tables[inst];
    let width = 1 << point.len();
    let groups = (1 << t.rho) / width;
    let maps: Vec<_> = eq_table_serial(point)
        .chunks_exact(8)
        .map(byte_sums)
        .collect();
    parallel::map_collect(groups * b.positions.len(), |i| {
        let row = i % groups * width;
        (0..t.columns)
            .map(|c| {
                if width <= 64 {
                    let bits = word(b, inst, c, i / groups, row) >> (row % 64);
                    maps.iter()
                        .enumerate()
                        .map(|(k, lut)| lut[(bits >> (8 * k)) as u8 as usize])
                        .sum()
                } else {
                    maps.chunks_exact(8)
                        .enumerate()
                        .map(|(block, chunk)| {
                            let bits = word(b, inst, c, i / groups, row + 64 * block);
                            chunk
                                .iter()
                                .zip(bits.to_le_bytes())
                                .map(|(lut, x)| lut[x as usize])
                                .sum::<F192>()
                        })
                        .sum()
                }
            })
            .collect()
    })
}

struct Octet {
    left: [usize; 8],
    right: [usize; 8],
    weight: [F192; 256],
}

// Each bit in a word is a point of the three-coordinate ternary cube.
// XOR extends the remaining coordinates eight gates at a time.
fn low_cube(nodes: &Nodes) -> [u32; 256] {
    std::array::from_fn(|byte| {
        let mut bits = byte as u32;
        for (k, &(a, b)) in nodes.parents.iter().enumerate() {
            bits |= (((bits >> a) ^ (bits >> b)) & 1) << (8 + k);
        }
        bits
    })
}

struct GateWorker {
    forms: Vec<Vec<u64>>,
    left: Vec<[u32; 8]>,
    right: Vec<[u32; 8]>,
    row_sum: Vec<F192>,
    sum: Vec<F192>,
}

fn fill_forms(forms: &mut [u64], b: &Batch, inst: usize, pos: usize, r: usize, plan: &dense::Plan) {
    let t = &b.layout.tables[inst];
    let zero = t.columns + t.public;
    crate::kernels::row::fill_columns(b, inst, pos, r, 64, &mut forms[..zero]);
    forms[zero + 1] = u64::MAX;
    for (i, &(l, r)) in plan.ops.iter().enumerate() {
        forms[zero + 2 + i] = forms[l] ^ forms[r];
    }
}

// At a mixed node each operand is the parity on a subcube of the 128 vertices.
// Sum sparse outer products once, then use the same matrix for every subcube.
fn sparse_grid(
    b: &Batch,
    nodes: &Nodes,
    plan: &dense::Plan,
    weights: &[F192],
    tail: &[F192],
) -> Vec<F192> {
    let t = &b.layout.tables[SPARSE_CHALLENGE];
    let groups = (1 << t.rho) / 128;
    let faces = [1, 2, 4, 8, 16, 32, 64].map(|d| (d, u128::MAX / ((1u128 << d) + 1)));
    let pairs = parallel::map_reduce_with_state(
        tail.len(),
        || std::array::from_fn::<_, 2, _>(|_| vec![0; t.columns + t.public + 2 + plan.ops.len()]),
        || vec![[F192::ZERO; 128]; 128],
        |forms, pairs, suffix| {
            for (block, f) in forms.iter_mut().enumerate() {
                let row = suffix % groups * 128 + 64 * block;
                fill_forms(f, b, SPARSE_CHALLENGE, suffix / groups, row, plan);
            }
            let plane = |id: usize| {
                let x = u128::from(forms[0][id]) | (u128::from(forms[1][id]) << 64);
                // Every mixed subcube has even size, so complementing a plane preserves its parity.
                if x.count_ones() > 64 { !x } else { x }
            };
            for &(l, r, g) in &plan.products {
                let (mut x, y) = (plane(l), plane(r));
                // Each free axis must change both planes somewhere for both parities to be odd.
                if !faces
                    .iter()
                    .any(|&(d, mask)| (x ^ (x >> d)) & mask != 0 && (y ^ (y >> d)) & mask != 0)
                {
                    continue;
                }
                let w = tail[suffix] * weights[g];
                while x != 0 {
                    let row = &mut pairs[x.trailing_zeros() as usize];
                    let mut bits = y;
                    while bits != 0 {
                        row[bits.trailing_zeros() as usize] += w;
                        bits &= bits - 1;
                    }
                    x &= x - 1;
                }
            }
        },
        |mut a, b| {
            for (x, &y) in a.as_flattened_mut().iter_mut().zip(b.as_flattened()) {
                *x += y;
            }
            a
        },
    );
    let mut masks = Vec::with_capacity(nodes.digits.len());
    masks.extend((0..128).map(|i| 1u128 << i));
    for &(a, b) in &nodes.parents {
        masks.push(masks[a] | masks[b]);
    }
    masks[128..]
        .iter()
        .map(|&mask| {
            let mut sum = F192::ZERO;
            let mut x = mask;
            while x != 0 {
                let row = &pairs[x.trailing_zeros() as usize];
                let mut y = mask;
                while y != 0 {
                    sum += row[y.trailing_zeros() as usize];
                    y &= y - 1;
                }
                x &= x - 1;
            }
            sum
        })
        .collect()
}

fn gate_grid(
    b: &Batch,
    inst: usize,
    nodes: &Nodes,
    width: usize,
    plan: &dense::Plan,
    weights: &[F192],
    tail: &[F192],
) -> Vec<F192> {
    let t = &b.layout.tables[inst];
    let zero = t.columns + t.public;
    let octets: Vec<_> = plan
        .products
        .chunks(8)
        .map(|gates| {
            let mut left = [zero; 8];
            let mut right = [zero; 8];
            let mut w = [F192::ZERO; 8];
            for (k, &(l, r, g)) in gates.iter().enumerate() {
                left[k] = l;
                right[k] = r;
                w[k] = weights[g];
            }
            Octet {
                left,
                right,
                weight: byte_sums(&w),
            }
        })
        .collect();
    let groups = (1 << t.rho) / width;
    let low = Nodes::new(3);
    let high = Nodes::new(width.ilog2() as usize - 3);
    let cube = low_cube(&low);
    let blocks = width / 8;
    let n = high.digits.len();
    let count = n * 27;
    let worker = parallel::fold_reduce(
        tail.len(),
        || GateWorker {
            forms: (0..width.div_ceil(64))
                .map(|_| vec![0; zero + 2 + plan.ops.len()])
                .collect(),
            left: vec![[0; 8]; n],
            right: vec![[0; 8]; n],
            row_sum: vec![F192::ZERO; count],
            sum: vec![F192::ZERO; count],
        },
        |work, suffix| {
            let pos = suffix / groups;
            let row = suffix % groups * width;
            for (block, forms) in work.forms.iter_mut().enumerate() {
                let r = row + 64 * block;
                fill_forms(forms, b, inst, pos, r, plan);
            }
            work.row_sum.fill(F192::ZERO);
            for octet in &octets {
                for (block, forms) in work.forms.iter().enumerate() {
                    for (out, ids) in [(&mut work.left, octet.left), (&mut work.right, octet.right)]
                    {
                        let words = ids.map(|id| forms[id]);
                        for (j, row) in out[block * 8..blocks].iter_mut().take(8).enumerate() {
                            *row = words.map(|w| cube[(w >> (j * 8)) as u8 as usize]);
                        }
                    }
                }
                for (k, &(a, b)) in high.parents.iter().enumerate() {
                    work.left[blocks + k] =
                        std::array::from_fn(|g| work.left[a][g] ^ work.left[b][g]);
                    work.right[blocks + k] =
                        std::array::from_fn(|g| work.right[a][g] ^ work.right[b][g]);
                }
                // Two sets of 27 products fit in one word per gate. Transposing
                // the octet makes each output byte a gate-weight table index.
                for k in (0..n).step_by(2) {
                    let other = (k + 1).min(n - 1);
                    let masks = transpose_bits(std::array::from_fn(|g| {
                        let a = work.left[k][g] & work.right[k][g];
                        let b = work.left[other][g] & work.right[other][g];
                        u64::from(a) | (u64::from(b) << 32)
                    }));
                    for side in 0..(n - k).min(2) {
                        let h = k + side;
                        let start = if h < blocks { 8 } else { 0 };
                        let acc = &mut work.row_sum[h * 27..(h + 1) * 27];
                        for j in start..27 {
                            let byte = masks[4 * side + j / 8].to_le_bytes()[j % 8];
                            acc[j] += octet.weight[byte as usize];
                        }
                    }
                }
            }
            for (sum, &v) in work.sum.iter_mut().zip(&work.row_sum) {
                *sum += tail[suffix] * v;
            }
        },
        |mut a, b| {
            for (x, y) in a.sum.iter_mut().zip(b.sum) {
                *x += y;
            }
            a
        },
    );
    let mut grid = vec![F192::ZERO; count];
    for (h, &id) in high.digits.iter().enumerate() {
        for (l, &digit) in low.digits.iter().enumerate() {
            grid[id * 27 + digit] = worker.sum[h * 27 + l];
        }
    }
    nodes.digits[width..].iter().map(|&id| grid[id]).collect()
}

pub(super) struct Accumulator {
    ell: usize,
    pub(super) values: Vec<F192>,
}

impl Accumulator {
    pub(super) fn build(
        b: &Batch,
        inst: usize,
        params: &Params,
        ell: usize,
        plan: &dense::Plan,
    ) -> Self {
        let t = &b.layout.tables[inst];
        let nodes = Nodes::new(ell);
        let width = 1 << ell;
        let tail = eq_table_serial(&[&params.tau[ell..t.rho], &params.tau[params.log..]].concat());
        let weights = &params.alpha[params.indices[inst]..params.indices[inst + 1]];
        let n = nodes.digits.len();
        let coeff = if inst == SPARSE_CHALLENGE && width == 128 {
            sparse_grid(b, &nodes, plan, weights, &tail)
        } else {
            carryless::grid(
                b,
                inst,
                &nodes,
                width,
                plan,
                weights,
                &tail,
                params.alpha[1],
            )
            .unwrap_or_else(|| gate_grid(b, inst, &nodes, width, plan, weights, &tail))
        };
        let mut values = vec![F192::ZERO; n];
        for (&id, value) in nodes.digits[width..].iter().zip(coeff) {
            values[id] = value;
        }
        Self { ell, values }
    }

    pub(super) fn rounds(&self, tau: &[F192], prefix: &[F192]) -> [F192; 5] {
        let j = prefix.len();
        let fixed = eq(&tau[..j], prefix);
        std::array::from_fn(|x| {
            let mut values = self.values.clone();
            for d in 0..self.ell {
                let v = if d < j {
                    prefix[d]
                } else if d == j {
                    field_from_usize(x)
                } else {
                    tau[d]
                };
                // Unbound Boolean suffixes use only the two endpoint values.
                let inf = if d <= j {
                    v * (F192::ONE + v)
                } else {
                    F192::ZERO
                };
                for k in 0..values.len() / 3 {
                    let [a, b, c] = [values[3 * k], values[3 * k + 1], values[3 * k + 2]];
                    values[k] = fold_pair(a, b, v) + inf * c;
                }
                values.truncate(values.len() / 3);
            }
            values[0] * fixed * (F192::ONE + tau[j] + field_from_usize(x))
        })
    }
}

// The product leaves have three multilinear factors. Fold them separately;
// the quadratic infinity grid above accounts only for the row constraints.
pub(super) struct LeafFactors(Vec<[F192; 3]>);
impl LeafFactors {
    pub(super) fn new(b: &Batch, inst: usize, v: &Values, beta: F192, point: &[F192]) -> Self {
        let t = &b.layout.tables[inst];
        let ell = 7.min(t.rho);
        let width = 1 << ell;
        let blocks = (1 << t.rho) / width;
        let (gate, ports): (Option<&str>, &[(&str, usize, usize)]) = match t.name.as_str() {
            "MATRIX_SAMPLING" => (Some("em"), &[("v", 23, 0), ("ord", 8, 23)]),
            "CHALLENGE_SAMPLING" => (Some("eff"), &[("y", 8, 0), ("n", 6, 23)]),
            "HINT_DECODING" => (Some("active"), &[("y", 8, 0), ("poly", 3, 23)]),
            "SAMPLER_OUTPUT" => (None, &[("v", 23, 0)]),
            "SAMPLE_INDICES" => (None, &[("J", 8, 0)]),
            "ROUNDING" => (Some("h"), &[]),
            _ => unreachable!(),
        };
        let gate = gate.map(|port| &t.ports[port][0]);
        let mut planes = Vec::new();
        for &(port, len, start) in ports {
            planes.extend((start..).zip(&t.ports[port][..len]));
        }
        let masks: Vec<_> = v
            .public
            .chunks_exact(width)
            .map(|rows| {
                let mut bits = [0u64; 2];
                for (i, r) in rows.iter().enumerate() {
                    bits[i / 64] |= r[r.len() - 2].c0 << (i % 64);
                }
                bits
            })
            .collect();
        let high = eq_table_serial(&point[ell..]);
        assert_eq!(high.len(), b.positions.len() * blocks);
        // Identical Boolean mask and gate tables have identical multilinear extensions.
        // Sum their third factors at the high-coordinate weights before any low round.
        let tile = high.len().div_ceil(4 * parallel::num_threads()).max(1);
        let factors = parallel::map_collect(high.len().div_ceil(tile), |part| {
            let mut groups = std::collections::HashMap::new();
            let mut columns = [vec![0; t.columns], vec![0; t.columns]];
            for (j, &w) in high[part * tile..].iter().take(tile).enumerate() {
                let i = part * tile + j;
                let pos = i / blocks;
                let row = i % blocks * width;
                let mask = masks[i % blocks];
                if mask == [0; 2] {
                    continue;
                }
                let mut gates = [0; 2];
                for half in 0..width / 64 {
                    let cols = &mut columns[half];
                    for (c, dest) in cols.iter_mut().enumerate() {
                        *dest = word(b, inst, c, pos, row + 64 * half);
                    }
                    gates[half] = gate.map_or(u64::MAX, |g| g.eval(cols));
                }
                if gates == [0; 2] {
                    continue;
                }
                let (common, values) = groups
                    .entry((mask, gates))
                    .or_insert_with(|| (F192::ZERO, vec![F192::ZERO; width]));
                *common += w * (F192::ONE + beta + field_from_usize(pos << 40));
                for (half, chunk) in values.chunks_exact_mut(64).enumerate() {
                    let mut bits = [0; 64];
                    for &(k, form) in &planes {
                        bits[k] = form.eval(&columns[half]);
                    }
                    let private = crate::pack::transpose(bits);
                    let public = &v.public[row + 64 * half..];
                    for ((dst, x), r) in chunk.iter_mut().zip(private).zip(public) {
                        *dst += w.mul_base(primitives::field::F64(x ^ r[r.len() - 1].c0));
                    }
                }
            }
            groups
                .into_iter()
                .map(|((mask, gates), (common, values))| {
                    values
                        .into_iter()
                        .enumerate()
                        .map(|(i, value)| {
                            [
                                field_from_usize((mask[i / 64] >> (i % 64) & 1) as usize),
                                field_from_usize((gates[i / 64] >> (i % 64) & 1) as usize),
                                common + value,
                            ]
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>()
        });
        Self(factors.into_iter().flatten().flatten().collect())
    }

    pub(super) fn from_columns(t: &Table, v: &Values, beta: F192) -> Self {
        Self(parallel::map_collect(v.cols.len(), |i| {
            let n = v.public.len();
            leaf_parts(
                t,
                &v.cols[i],
                &v.public[i % n],
                field_from_usize((i / n) << 40),
                beta,
            )
        }))
    }

    pub(super) fn rounds(&self, params: &Params, k: usize, prefix: &[F192]) -> [F192; 5] {
        let rho = params.rho[k];
        let j = prefix.len();
        let ell = 7.min(rho);
        let active = j < rho || j >= params.log;
        let bound = [&prefix[..j.min(rho)], &prefix[j.min(params.log)..]].concat();
        let point = &params.leaves[k].0;
        let (weights, fixed) = at(if j < ell { &point[..ell] } else { point }, &bound, active);
        let scale = params.alpha[params.g + k]
            * prefix[rho.min(j)..j.min(params.log)]
                .iter()
                .copied()
                .product::<F192>();
        if !active {
            assert_eq!(self.0.len(), weights.len());
            let sum = parallel::map_reduce(
                weights.len(),
                || F192::ZERO,
                |i| {
                    let [m, g, v] = self.0[i];
                    weights[i] * m * g * v
                },
                |a, b| a + b,
            );
            let value = (F192::ONE + sum) * fixed[0] * scale;
            return std::array::from_fn(|i| field_from_usize(i) * value);
        }
        use primitives::field::F192Unreduced;
        let pairs = self.0.as_chunks::<2>().0;
        let tiles = pairs.chunks(128);
        let coefficients = parallel::fold_reduce(
            tiles.len(),
            || [F192Unreduced::ZERO; 4],
            |sum, chunk| {
                let first = 128 * chunk;
                for (j, &[[m, g, v], [n, h, u]]) in pairs[first..].iter().take(128).enumerate() {
                    let w = weights[(first + j) % weights.len()];
                    if m == n {
                        if m == F192::ZERO || (g == F192::ZERO && h == F192::ZERO) {
                            continue;
                        }
                        let w = if m == F192::ONE { w } else { w * m };
                        if g == h {
                            let w = if g == F192::ONE { w } else { w * g };
                            sum[0] ^= w.mul_unreduced(v);
                            sum[1] ^= w.mul_unreduced(u);
                        } else {
                            sum[0] ^= w.mul_unreduced(g * v);
                            sum[1] ^= w.mul_unreduced(h * u);
                            sum[2] ^= w.mul_unreduced((g + h) * (v + u));
                        }
                    } else {
                        let (dm, dg, dv) = (m + n, g + h, v + u);
                        let quadratic = dm * dg;
                        sum[0] ^= w.mul_unreduced(m * g * v);
                        sum[1] ^= w.mul_unreduced(n * h * u);
                        sum[2] ^= w.mul_unreduced(quadratic * v + (m * dg + dm * g) * dv);
                        sum[3] ^= w.mul_unreduced(quadratic * dv);
                    }
                }
            },
            |a, b| std::array::from_fn(|i| a[i] ^ b[i]),
        );
        // Sum of the suffix equality weights is one. Recover the linear term from both endpoints.
        let [v0, v1, quadratic, c3] = coefficients.map(F192Unreduced::reduce);
        let linear = v0 + v1 + quadratic + c3;
        std::array::from_fn(|i| {
            let x = field_from_usize(i);
            (F192::ONE + v0 + x * (linear + x * (quadratic + x * c3))) * fixed[i] * scale
        })
    }
    pub(super) fn fold(&mut self, r: F192) {
        self.0 = parallel::map_collect(self.0.len() / 2, |i| {
            std::array::from_fn(|c| fold_pair(self.0[2 * i][c], self.0[2 * i + 1][c], r))
        });
    }
}
