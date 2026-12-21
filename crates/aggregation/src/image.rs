//! Private build output. Only the image compiled into this binary is ever read.
//! All integers have fixed widths so the build host and target can differ.
use isa::{BitsDest, CompiledProgram, DerefMode, KeccakFlags, Op, RHint};
use verifier::{E, K};

trait Field: Sized {
    #[cfg_attr(embedded_mldsa, allow(dead_code))]
    fn put(&self, out: &mut Vec<u8>);
    fn get(input: &mut &[u8]) -> Self;
}

macro_rules! integers {
    ($($t:ty),*) => {$(
        impl Field for $t {
            fn put(&self, out: &mut Vec<u8>) { out.extend(self.to_le_bytes()); }
            fn get(input: &mut &[u8]) -> Self {
                let (word, rest) = input.split_first_chunk().unwrap();
                *input = rest;
                Self::from_le_bytes(*word)
            }
        }
    )*};
}
integers!(u8, u32, u64);

impl<T: Field> Field for Vec<T> {
    fn put(&self, out: &mut Vec<u8>) {
        u32::try_from(self.len()).unwrap().put(out);
        for x in self {
            x.put(out);
        }
    }
    fn get(input: &mut &[u8]) -> Self {
        (0..u32::get(input)).map(|_| T::get(input)).collect()
    }
}

impl<const N: usize> Field for [u32; N] {
    fn put(&self, out: &mut Vec<u8>) {
        for x in self {
            x.put(out);
        }
    }
    fn get(input: &mut &[u8]) -> Self {
        std::array::from_fn(|_| u32::get(input))
    }
}

impl Field for String {
    fn put(&self, out: &mut Vec<u8>) {
        u32::try_from(self.len()).unwrap().put(out);
        out.extend(self.as_bytes());
    }
    fn get(input: &mut &[u8]) -> Self {
        Self::from_utf8(Vec::get(input)).unwrap()
    }
}

impl Field for E {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend(self.to_bytes());
    }
    fn get(input: &mut &[u8]) -> Self {
        E::new(u64::get(input), u64::get(input), u64::get(input))
    }
}

impl Field for K {
    fn put(&self, out: &mut Vec<u8>) {
        self.0.put(out);
    }
    fn get(input: &mut &[u8]) -> Self {
        K(u64::get(input))
    }
}

impl Field for KeccakFlags {
    fn put(&self, out: &mut Vec<u8>) {
        let Self {
            in_odd,
            out_odd,
            two,
            state,
            val,
            place,
        } = *self;
        out.extend([in_odd, out_odd, two, state, val].map(u8::from));
        out.push(place.unwrap_or(u8::MAX));
    }
    fn get(input: &mut &[u8]) -> Self {
        let [in_odd, out_odd, two, state, val] = std::array::from_fn(|_| u8::get(input) != 0);
        let offset = u8::get(input);
        Self {
            in_odd,
            out_odd,
            two,
            state,
            val,
            place: (offset != u8::MAX).then_some(offset),
        }
    }
}

// Use one exhaustive list for both directions. New instructions or hints must update it.
macro_rules! variants {
    ($t:ty, $($id:literal => $variant:ident { $($field:ident),* }),*) => {
        impl Field for $t {
            fn put(&self, out: &mut Vec<u8>) {
                match self {
                    $(Self::$variant { $($field),* } => {
                        out.push($id);
                        $($field.put(out);)*
                    }),*
                }
            }
            fn get(input: &mut &[u8]) -> Self {
                match u8::get(input) {
                    $($id => Self::$variant { $($field: Field::get(input)),* },)*
                    _ => panic!("invalid embedded tag"),
                }
            }
        }
    };
}
variants!(
    DerefMode,
    0 => Cell {},
    1 => Pc {},
    2 => Fp {}
);
isa::op_fields!(variants);
variants!(
    RHint,
    0 => FrameAddress { offset },
    1 => AllocFrames { ptr, size, end, start_inverse, tail },
    2 => Alloc { ptr, size },
    3 => AllocDyn { ptr, size },
    4 => AllocArm { ptr, sel, sizes },
    5 => CellAddress { ptr, cell },
    6 => WitnessStack { name, base, len },
    7 => WitnessHeap { name, ptr, lo, len },
    8 => Log2Ceil { bits, dst, nbits, floor },
    9 => BitDecompose { value, bits, nbits },
    10 => BitDecomposeExp { value, bits, nbits },
    11 => DigitDecomposeExp { value, dst, nbits, ndigits, digit_bits, start, start_cell },
    12 => WindowsExp { value, dest, at, start, width, count },
    13 => FieldLimbs { value, base, len },
    14 => Inverse { value, dst },
    15 => Print { label, cell }
);

impl Field for BitsDest {
    fn put(&self, out: &mut Vec<u8>) {
        match self {
            Self::Heap(x) => {
                out.push(0);
                x.put(out);
            }
            Self::Stack(x) => {
                out.push(1);
                x.put(out);
            }
        }
    }
    fn get(input: &mut &[u8]) -> Self {
        match u8::get(input) {
            0 => Self::Heap(u32::get(input)),
            1 => Self::Stack(u32::get(input)),
            _ => unreachable!(),
        }
    }
}

impl Field for Option<u32> {
    fn put(&self, out: &mut Vec<u8>) {
        out.push(self.is_some() as u8);
        if let Some(x) = self {
            x.put(out);
        }
    }
    fn get(input: &mut &[u8]) -> Self {
        (u8::get(input) != 0).then(|| u32::get(input))
    }
}

#[cfg(not(embedded_mldsa))]
pub fn write(name: &str, program: &CompiledProgram) {
    let out = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    std::fs::write(out.join(name), encode(program)).unwrap();
}

#[cfg_attr(embedded_mldsa, allow(dead_code))]
pub fn encode(program: &CompiledProgram) -> Vec<u8> {
    let mut out = Vec::new();
    let CompiledProgram {
        prog,
        hints,
        main_frame,
        fn_ranges,
        src_lines,
    } = program;
    // A program crossing a size boundary can be almost half padding.
    let used = program.code_len();
    u32::try_from(prog.len()).unwrap().put(&mut out);
    u32::try_from(used).unwrap().put(&mut out);
    for op in &prog[..used] {
        op.put(&mut out);
    }
    assert!(
        prog[used..]
            .iter()
            .all(|op| matches!(op, Op::Set { o: 0, k } if *k == E::ZERO))
    );
    main_frame.put(&mut out);
    src_lines.put(&mut out);
    let mut sorted: Vec<_> = hints.iter().collect();
    sorted.sort_unstable_by_key(|&(pc, _)| *pc);
    u32::try_from(sorted.len()).unwrap().put(&mut out);
    for (pc, hs) in sorted {
        pc.put(&mut out);
        hs.put(&mut out);
    }
    for (name, entry, len) in fn_ranges {
        name.put(&mut out);
        entry.put(&mut out);
        len.put(&mut out);
    }
    out
}

pub fn decode(mut bytes: &[u8]) -> CompiledProgram {
    let input = &mut bytes;
    let n = u32::get(input) as usize;
    let mut prog = Vec::with_capacity(n);
    prog.extend((0..u32::get(input)).map(|_| Op::get(input)));
    prog.resize(n, Op::Set { o: 0, k: E::ZERO });
    let main_frame = u32::get(input);
    let src_lines = Vec::get(input);
    let hints = (0..u32::get(input))
        .map(|_| (u32::get(input), Vec::get(input)))
        .collect();
    let mut fn_ranges = Vec::new();
    while !input.is_empty() {
        fn_ranges.push((String::get(input), u32::get(input), u32::get(input)));
    }
    CompiledProgram {
        prog,
        hints,
        main_frame,
        fn_ranges,
        src_lines,
    }
}
