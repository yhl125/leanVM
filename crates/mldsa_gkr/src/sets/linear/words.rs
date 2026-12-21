use super::Map;
use crate::sponge::permutation_slot;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Word {
    Address { position: usize, word: usize },
    Public(u64),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Part {
    All,
    Template,
    Position,
}

fn le(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes.try_into().unwrap())
}

impl Map<'_> {
    pub fn terminal(&self, end: usize, lane: usize) -> usize {
        assert!(end < self.p.k * self.p.l + 6 && lane < 25);
        let j = 25 * end + lane;
        self.p.slots * (50 + j % 14) + j / 14
    }

    pub(super) fn starts(&self) -> [usize; 6] {
        let p = self.p;
        let pk = 32 + 320 * p.k;
        let mu = 1 + pk / 136;
        let ball = mu + 2 + (64 + 128 * p.k) / 136;
        let node = ball + 3 + (16 + pk + 32 + p.prefix) / 136;
        [0, mu, mu + 1, ball, ball + 2, node]
    }

    // Ordered heads followed by slot-major outputs. Each index groups XOR terms.
    pub fn words(&self, n: usize, pos: usize, emit: impl FnMut(usize, Word)) {
        self.word_part(n, pos, Part::All, emit);
    }

    pub(crate) fn word_part(
        &self,
        n: usize,
        pos: usize,
        part: Part,
        mut emit: impl FnMut(usize, Word),
    ) {
        let (size, _) = crate::sets::shape(n).expect("preflight count");
        assert!(pos < size);
        let p = self.p;
        let streams = p.k * p.l;
        let starts = self.starts();
        let raw = self.layout.planes.raw.map(|b| b / 64);
        let pk = 4 + 40 * p.k;
        let prefix = p.prefix / 8;
        let here = |word| Word::Address {
            position: pos,
            word,
        };
        let block =
            |group: usize, j: usize, lane: usize, ix: usize, send: &mut dyn FnMut(usize, Word)| {
                if lane >= 17 {
                    return;
                }
                let offset = j * 17 + lane;
                let mut add = |v| send(ix, v);
                let mut pad = 0;
                let end = match group {
                    0 => {
                        if offset < pk {
                            add(here(raw[0] + offset));
                        }
                        pk
                    }
                    1 => {
                        if lane < 8 {
                            add(here(self.terminal(streams, lane)));
                        }
                        if (8..13).contains(&lane) {
                            add(here(raw[3] + lane - 8));
                        }
                        if lane == 12 {
                            pad = 0x1f << 16;
                        }
                        13
                    }
                    2 => {
                        if offset < 8 {
                            add(here(self.terminal(streams + 1, offset)));
                        } else if offset < 8 + 16 * p.k {
                            add(here(raw[4] + offset - 8));
                        }
                        8 + 16 * p.k
                    }
                    3 => {
                        if j != 0 {
                            return;
                        }
                        if lane < prefix {
                            add(here(raw[2] + lane));
                        }
                        prefix
                    }
                    4 => {
                        match offset {
                            0 => add(Word::Public(le(&[p.stem.as_slice(), b"le"].concat()))),
                            1 => {
                                let tail = if pos < n { b"af/r" } else { b"af/p" };
                                add(Word::Public(
                                    u64::from(u32::from_le_bytes(*tail)) | (pos as u64) << 32,
                                ));
                            }
                            x if x < 2 + pk => add(here(raw[0] + x - 2)),
                            x if x < 6 + pk => add(here(raw[1] + x - 2 - pk)),
                            x if x < 6 + pk + prefix => add(here(raw[2] + x - 6 - pk)),
                            _ => (),
                        }
                        6 + pk + prefix
                    }
                    5 => {
                        if lane < 2 {
                            let tag = if pos == 0 {
                                b"stmt/v1\0\0\0"
                            } else {
                                b"node/v1\0\0\0"
                            };
                            let bytes = [p.stem.as_slice(), tag].concat();
                            add(Word::Public(le(&bytes[8 * lane..8 * lane + 8])));
                        } else if pos == 0 {
                            match lane {
                                2 => add(Word::Public(n as u64 | (size.ilog2() as u64) << 32)),
                                3 => add(Word::Public(1)),
                                4..=7 => add(Word::Address {
                                    position: 1,
                                    word: self.terminal(streams + 5, lane - 4),
                                }),
                                _ => (),
                            }
                        } else if lane < 10 {
                            let child = 2 * pos + (lane - 2) / 4;
                            let e = streams + if child < size { 5 } else { 4 };
                            add(Word::Address {
                                position: child % size,
                                word: self.terminal(e, (lane - 2) % 4),
                            });
                        }
                        if pos == 0 { 8 } else { 10 }
                    }
                    _ => unreachable!(),
                };
                if group != 1 && offset == end {
                    pad = if group >= 4 { 1 } else { 0x1f };
                }
                if j == end / 17 && lane == 16 {
                    pad |= 1 << 63;
                }
                if pad != 0 {
                    add(Word::Public(pad));
                }
            };
        // Only the leaf index and node head can refer to the position or its children.
        let first = if part == Part::Position {
            streams + 4
        } else {
            0
        };
        for h in first..streams + 6 {
            let slot = if h < streams {
                8 * h
            } else {
                permutation_slot(starts[h - streams])
            };
            for lane in 0..25 {
                let varies = h == streams + 5 || (h == streams + 4 && lane == 1);
                if part != Part::All && varies != (part == Part::Position) {
                    continue;
                }
                let ix = 32 * h + lane;
                emit(ix, here(p.slots * lane + slot));
                if h >= streams {
                    block(h - streams, 0, lane, ix, &mut emit);
                } else {
                    match lane {
                        0..=3 => emit(ix, here(raw[0] + lane)),
                        4 => emit(
                            ix,
                            Word::Public(((h % p.l) | ((h / p.l) << 8) | (0x1f << 16)) as u64),
                        ),
                        20 => emit(ix, Word::Public(1 << 63)),
                        _ => (),
                    }
                }
            }
        }
        if part == Part::Position {
            return;
        }
        let mut zero = [0; 25];
        keccak256::keccak_f(&mut zero);
        for t in 0..p.slots {
            let other = 2 * (t / 8) + t % 2;
            for lane in 0..25 {
                let ix = 2048 + 32 * t + lane;
                let input = |slot| here(p.slots * lane + slot);
                if t % 8 < 6 && t / 8 < streams {
                    emit(
                        ix,
                        if t % 8 < 5 {
                            input(t + 1)
                        } else {
                            here(self.terminal(t / 8, lane))
                        },
                    );
                } else if t % 8 >= 6 && other <= starts[5] {
                    let g = starts.partition_point(|&s| s <= other) - 1;
                    if g == 5 || other + 1 == starts[g + 1] {
                        let dest = if g == 2 && lane < prefix {
                            raw[2] + lane
                        } else {
                            self.terminal(streams + g, lane)
                        };
                        emit(ix, here(dest));
                    } else {
                        emit(ix, input(permutation_slot(other + 1)));
                        block(g, other + 1 - starts[g], lane, ix, &mut emit);
                    }
                } else {
                    // Unused slots have no successor. Bind their actual zero-input output.
                    emit(ix, Word::Public(zero[lane]));
                }
            }
        }
    }
}

#[test]
fn templates_and_exceptions_match_direct_words() {
    use crate::sets::{Set, pack::Layout};

    for set in [Set::Dsa65, Set::Dsa87] {
        let layout = Layout::new(set);
        let map = Map::new(set, &layout);
        let mut shared = Vec::new();
        map.word_part(17, 0, Part::Template, |ix, term| shared.push((ix, term)));
        for pos in 0..32 {
            let mut expected = Vec::new();
            map.words(17, pos, |ix, term| expected.push((ix, term)));
            let mut actual: Vec<_> = shared
                .iter()
                .map(|&(ix, term)| {
                    let term = match term {
                        Word::Address { position: 0, word } => Word::Address {
                            position: pos,
                            word,
                        },
                        Word::Public(_) => term,
                        _ => panic!("nonlocal template"),
                    };
                    (ix, term)
                })
                .collect();
            map.word_part(17, pos, Part::Position, |ix, term| actual.push((ix, term)));
            actual.sort_by_key(|&(ix, _)| ix);
            assert_eq!(actual, expected);
        }
    }
}
