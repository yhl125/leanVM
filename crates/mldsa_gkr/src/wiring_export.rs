//! Reproduce the two guest wiring tables from the same route visitors the native verifier uses.
use super::*;
use std::{fmt::Write, fs, path::PathBuf};

struct WordTable(String);

impl WordSink for WordTable {
    type Weight = usize;
    fn word(&mut self, pos: usize, address: usize, index: usize) {
        assert_eq!(pos, 0);
        writeln!(self.0, "{index} word {address}").unwrap();
    }
    fn constant(&mut self, value: u64, index: usize) {
        writeln!(self.0, "{index} constant {value}").unwrap();
    }
}

fn lut(order: &[usize]) -> [[u64; 256]; 6] {
    let mut table = [[0; 256]; 6];
    for (k, &v) in order.iter().enumerate() {
        for byte in 0..256 {
            table[v / 8][byte] |= (((byte >> (v % 8)) & 1) as u64) << k;
        }
    }
    table
}

fn transpose(key: u64, lut: &[[u64; 256]; 6]) -> u64 {
    lut.iter()
        .zip(key.to_le_bytes())
        .map(|(table, b)| table[b as usize])
        .sum()
}

fn reduce(keys: &mut [u64], vars: &[usize], mut emit: impl FnMut(usize, u32, u32, u32)) -> u32 {
    keys.sort_unstable();
    let mut level = Vec::with_capacity(keys.len());
    for chunk in keys.chunk_by(|a, b| a == b) {
        if chunk.len() % 2 != 0 {
            level.push((chunk[0], 1u32));
        }
    }
    let mut next_id = 2;
    for &var in vars {
        let mut intern = HashMap::new();
        let (mut i, mut used) = (0, 0);
        while i < level.len() {
            let parent = level[i].0 >> 1;
            let mut pair = [0; 2];
            while i < level.len() && level[i].0 >> 1 == parent {
                pair[(level[i].0 & 1) as usize] = level[i].1;
                i += 1;
            }
            let [lo, hi] = pair;
            let id = if lo == hi {
                lo
            } else {
                *intern.entry(pair).or_insert_with(|| {
                    let id = next_id;
                    next_id += 1;
                    emit(var, id, lo, hi);
                    id
                })
            };
            level[used] = (parent, id);
            used += 1;
        }
        level.truncate(used);
    }
    match level.as_slice() {
        [] => 0,
        [(0, root)] => *root,
        _ => panic!("incidence coordinate outside its declared cube"),
    }
}

#[test]
#[ignore = "writes the guest wiring tables to MLDSA_WIRING_DIR"]
fn export_guest_wiring() {
    let destination = PathBuf::from(std::env::var_os("MLDSA_WIRING_DIR").expect("output directory"));
    let tables = crate::stack::constraint_tables();
    let layout = Layout::new(&tables);
    let mut words = Block {
        pos: 0,
        n: 16,
        p: 16,
        raw: layout.raw,
        sink: WordTable(String::new()),
    };
    let heads = (0..16)
        .map(|s| 8 * s)
        .chain([0, 10, 11, 18, 20, 31].map(permutation_slot));
    for (h, t) in heads.enumerate() {
        for lane in 0..25 {
            let index = 32 * h + lane;
            words.sink.word(0, iw(t, lane), index);
            if t != permutation_slot(31) && !(t == permutation_slot(20) && lane == 1) {
                words.block(t, lane, index);
            }
        }
    }
    for t in 0..128 {
        for lane in 0..25 {
            words.output(t, lane, 1024 + 32 * t + lane);
        }
    }
    let mut circuits = String::new();
    let orders = include_str!("../tables/wiring-order.txt");
    assert_eq!(orders.lines().count(), 17);
    for (id, line) in orders.lines().enumerate() {
        let vars: Vec<usize> = line.split_whitespace().map(|v| v.parse().unwrap()).collect();
        let mut sorted = vars.clone();
        sorted.sort_unstable();
        assert_eq!(sorted, (0..DIMS[id]).chain(20..44).collect::<Vec<_>>());
        let rhs: Vec<_> = vars.iter().copied().filter(|&v| v < 20).collect();
        let (a, b) = (lut(&vars), lut(&rhs));
        let (mut terms, mut constants) = (Vec::new(), Vec::new());
        if id == 0 || id >= 7 {
            visit_family(id, &tables, &layout, |addr, index| match addr {
                Some(addr) => terms.push(transpose(((addr as u64) << 20) | index as u64, &a)),
                None => constants.push(transpose(index as u64, &b)),
            });
        }
        for (label, mut keys, order) in [("lhs", terms, &vars), ("rhs", constants, &rhs)] {
            writeln!(circuits, "family {id} {label}").unwrap();
            let root = reduce(&mut keys, order, |v, i, l, h| {
                writeln!(circuits, "{v} {i} {l} {h}").unwrap()
            });
            writeln!(circuits, "root {root}").unwrap();
        }
    }
    fs::write(destination.join("word-incidence.txt"), words.sink.0).unwrap();
    fs::write(destination.join("bit-circuits.txt"), circuits).unwrap();
}
