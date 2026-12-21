// Run as an mldsa_gkr example. Only the leaf position and node block vary by position.
use mldsa_gkr::{
    entry,
    set_linear::{Bit, Map, Word},
    sets::{Set, pack::Layout},
};
use std::{collections::HashMap, fmt::Write, fs, path::PathBuf};

fn circuit(text: &mut String, keys: &mut [u64], order: &[usize]) {
    let mut lookup = [[0; 256]; 6];
    for (i, &var) in order.iter().enumerate() {
        for byte in 0..256 {
            lookup[var / 8][byte] |= (((byte >> (var % 8)) & 1) as u64) << i;
        }
    }
    for key in keys.iter_mut() {
        *key = lookup
            .iter()
            .zip(key.to_le_bytes())
            .map(|(t, b)| t[b as usize])
            .sum();
    }
    keys.sort_unstable();
    let mut level: Vec<_> = keys
        .chunk_by(|a, b| a == b)
        .filter(|c| c.len() % 2 == 1)
        .map(|c| (c[0], 1u32))
        .collect();
    let mut id = 1;
    for var in order {
        let mut nodes = HashMap::new();
        let mut next = Vec::new();
        for group in level.chunk_by(|a, b| a.0 >> 1 == b.0 >> 1) {
            let mut pair = [0; 2];
            for &(key, child) in group {
                pair[(key & 1) as usize] = child;
            }
            let [lo, hi] = pair;
            let child = if lo == hi {
                lo
            } else {
                *nodes.entry(pair).or_insert_with(|| {
                    id += 1;
                    writeln!(text, "{var} {id} {lo} {hi}").unwrap();
                    id
                })
            };
            next.push((group[0].0 >> 1, child));
        }
        level = next;
    }
    let root = match level.as_slice() {
        [] => 0,
        [(0, root)] => *root,
        _ => unreachable!(),
    };
    writeln!(text, "root {root}").unwrap();
}

fn main() {
    let out = PathBuf::from(std::env::args_os().nth(1).unwrap());
    for (id, set) in [(65, Set::Dsa65), (87, Set::Dsa87)] {
        entry::preflight(set, 16).unwrap();
        let layout = Layout::new(set);
        let map = Map::new(set, &layout);
        let mut keys = vec![[Vec::new(), Vec::new()]; 17];
        map.incidences(|f, i, b| match b {
            Bit::Address(a) => keys[f][0].push(((a as u64) << 20) | i as u64),
            Bit::Public(true) => keys[f][1].push(i as u64),
            Bit::Public(false) => (),
        });
        let mut text = String::new();
        let order = fs::read_to_string(format!("tables/{id}/wiring-order.txt")).unwrap();
        assert_eq!(order.lines().count(), keys.len());
        for (f, (line, [mut lhs, mut rhs])) in order.lines().zip(keys).enumerate() {
            let mut vars: Vec<usize> = line
                .split_whitespace()
                .map(|v| v.parse().unwrap())
                .collect();
            let mut sorted = vars.clone();
            sorted.sort_unstable();
            let width = vars.len() - 24;
            assert_eq!(sorted, (0..width).chain(20..44).collect::<Vec<_>>());
            assert!(
                lhs.iter()
                    .all(|k| (k & 0xfffff) < 1 << width && k >> 44 == 0)
            );
            assert!(rhs.iter().all(|&k| k < 1 << width));
            writeln!(text, "family {f} lhs").unwrap();
            circuit(&mut text, &mut lhs, &vars);
            vars.retain(|&v| v < 20);
            writeln!(text, "family {f} rhs").unwrap();
            circuit(&mut text, &mut rhs, &vars);
        }
        fs::write(out.join(format!("bits{id}.txt")), text).unwrap();
        let p = set.params();
        let node = p.k * p.l + 5;
        let mut words = String::new();
        let mut seen = vec![false; 2048 + 32 * p.slots];
        map.words(16, 0, |i, term| {
            let first = !std::mem::replace(&mut seen[i], true);
            // Keep the input side of every head. The two variable blocks are lowered separately.
            if !first && (i / 32 == node || i == 32 * (node - 1) + 1) {
                return;
            }
            match term {
                Word::Address { position, word } => {
                    assert_eq!(position, 0);
                    writeln!(words, "{i} word {word}").unwrap();
                }
                Word::Public(v) => writeln!(words, "{i} constant {v}").unwrap(),
            }
        });
        assert_eq!(
            seen.iter().filter(|&&v| v).count(),
            25 * (node + 1 + p.slots)
        );
        fs::write(out.join(format!("words{id}.txt")), words).unwrap();
    }
}
