//! Compiling the guest to a fixed point on its own size, and what every prover and verifier derives from it once.

use super::placeholders::placeholder_map;
use fiat_shamir_prover::merkle::hash_to_scalars;
use isa::{CompiledProgram, Program};
use primitives::field::F192;
use std::sync::OnceLock;
use zkdsl_compiler::{compile, parse_with_replacements};

/// The aggregation guest's zkDSL source.
pub(super) const GUEST_SOURCE: &str =
    include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../guests/lean_ethereum.py"));

/// Where the ML-DSA guest's pieces go into the stock source: the stock guest's first function, which follows its
/// global constants, its `main`, and the top-level function after `main`.
const FIRST_FUNCTION: &str = "\n@inline\ndef pack64x2(";
const STOCK_MAIN: &str = "\ndef main():\n";
const AFTER_MAIN: &str = "\ndef aggregate_claims(";

/// Where the line that follows `anchor`'s leading newline starts in the stock source, which holds `anchor` once.
fn cut(anchor: &str) -> usize {
    let mut hits = GUEST_SOURCE.match_indices(anchor).map(|(at, _)| at + 1);
    let at = hits
        .next()
        .unwrap_or_else(|| panic!("guests/lean_ethereum.py lacks the anchor {anchor:?}"));
    assert!(
        hits.next().is_none(),
        "guests/lean_ethereum.py holds the anchor {anchor:?} more than once"
    );
    at
}

/// The stock guest's `main`, up to the next top-level function.
#[cfg(test)]
pub(super) fn stock_main() -> &'static str {
    &GUEST_SOURCE[cut(STOCK_MAIN)..cut(AFTER_MAIN)]
}

/// The ML-DSA guest's zkDSL source: the stock source with the leaf's constants after the stock constants, the leaf's
/// functions before the stock `main`, and `recursion.py`'s `main` in place of the stock one.
pub(super) fn mldsa_source() -> &'static str {
    static SOURCE: OnceLock<String> = OnceLock::new();
    SOURCE.get_or_init(|| {
        let (functions, main, after) = (cut(FIRST_FUNCTION), cut(STOCK_MAIN), cut(AFTER_MAIN));
        assert!(
            functions < main && main < after,
            "the stock guest's anchors are out of order"
        );
        [
            &GUEST_SOURCE[..functions],
            "\n",
            include_str!("../../../guests/mldsa_gkr/leaf_constants.py"),
            "\n",
            &GUEST_SOURCE[functions..main],
            "\n",
            include_str!("../../../guests/mldsa_gkr/leaf_prelude.py"),
            include_str!("../../../guests/mldsa_gkr/record.py"),
            "\n",
            include_str!("../../../guests/mldsa_gkr/row_constraints.py"),
            "\n",
            include_str!("../../../guests/mldsa_gkr/selection.py"),
            include_str!("../../../guests/mldsa_gkr/leaf.py"),
            "\n",
            include_str!("../../../guests/mldsa_gkr/claims.py"),
            "\n",
            include_str!("../../../guests/mldsa_gkr/recursion.py"),
            "\n",
            &GUEST_SOURCE[after..],
        ]
        .concat()
    })
}

/// The aggregation bytecode, compiled to a fixed point on its own size: the one fixed program every node proves, and
/// whose stacked bytecode every node's bytecode claims are about.
///
/// The recursion placeholders are a function of the inner bytecode's log size,
/// and here the inner bytecode is this one, so the size has to agree with
/// itself. The guess converges in one or two rounds because the map's only
/// size-dependent part is a handful of unrolled sumcheck rounds.
pub fn unified_guest() -> &'static Program {
    GuestMode::Stock.program()
}

/// The guest for a tree that permits ML-DSA claims.
pub fn mldsa_guest() -> &'static Program {
    GuestMode::Mldsa.program()
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum GuestMode {
    Stock,
    Mldsa,
}

impl GuestMode {
    pub(super) fn program(self) -> &'static Program {
        static STOCK: OnceLock<Program> = OnceLock::new();
        static MLDSA: OnceLock<Program> = OnceLock::new();
        match self {
            Self::Stock => STOCK.get_or_init(|| Self::compile(GUEST_SOURCE, 19)),
            Self::Mldsa => MLDSA.get_or_init(|| {
                #[cfg(not(leanvm_guest_export))]
                #[cfg(embedded_mldsa)]
                if ["DISASM", "PLACEHOLDERS", "LOWER", "LOOPS"]
                    .iter()
                    .all(|name| std::env::var_os(format!("DBG_{name}")).is_none())
                {
                    return Program::from(super::image::decode(include_bytes!(concat!(
                        env!("OUT_DIR"),
                        "/mldsa.bin"
                    ))));
                }
                Self::compile(mldsa_source(), 20)
            }),
        }
    }

    fn compile(source: &str, mut guess: usize) -> Program {
        // A guess at the guest's own size: right, it compiles once; wrong, one more round.
        for _ in 0..8 {
            let guest = compile_source(source, guess);
            let actual = guest.prog.len().trailing_zeros() as usize;
            if actual == guess {
                return Program::from(guest);
            }
            guess = actual;
        }
        panic!("the aggregation bytecode's self-referential compile did not converge");
    }

    /// The guest's Fiat-Shamir IV as the two words a statement carries.
    pub(super) fn iv(self) -> [F192; 2] {
        hash_to_scalars(&self.program().bytecode().fiat_shamir_iv())
    }

    pub(super) fn bytecode_vars(self) -> usize {
        self.program().stacked_bytecode().len().trailing_zeros() as usize
    }
}

pub(super) fn compile_source(source: &str, kbc: usize) -> CompiledProgram {
    let replacements = placeholder_map(kbc);
    // `DBG_PLACEHOLDERS=path`: dump the baked guest constants, to read alongside
    // a `DBG_PROF_DUMP` profile (the guest's shape is entirely in these).
    if let Ok(path) = std::env::var("DBG_PLACEHOLDERS") {
        let dump: String = replacements.iter().map(|(k, v)| format!("{k} = {v}\n")).collect();
        std::fs::write(&path, dump).expect("write DBG_PLACEHOLDERS");
    }
    let guest =
        compile(&parse_with_replacements(source, &replacements).expect("the repository aggregation guest must parse"));
    // `DBG_DISASM=path`: dump the guest's disassembly, to read alongside a
    // `DBG_PROF_DUMP` per-pc profile. Function boundaries lead the dump, so the
    // pc a failed guest check reports can be resolved to a source function
    // without re-deriving the layout by hand.
    if let Ok(path) = std::env::var("DBG_DISASM") {
        let mut ranges: Vec<_> = guest.fn_ranges.iter().collect();
        ranges.sort_by_key(|(_, entry, _)| *entry);
        let mut dump = String::new();
        for (name, entry, len) in ranges {
            dump += &format!("# fn {entry:>7}..{:<7} {name}\n", entry + len);
        }
        dump += &zkdsl_compiler::disassemble(&guest.prog);
        std::fs::write(&path, dump).expect("write DBG_DISASM");
    }
    guest
}

#[cfg(test)]
#[test]
fn embedded_guest_matches_compiler() {
    let cached = mldsa_guest();
    let rebuilt = GuestMode::compile(mldsa_source(), 19);
    assert_eq!(cached.stacked_bytecode(), rebuilt.stacked_bytecode());
    assert_eq!(cached.bytecode().fiat_shamir_iv(), rebuilt.bytecode().fiat_shamir_iv());
    assert_eq!(cached.export_hints(&[]), rebuilt.export_hints(&[]));
    assert_eq!(cached.fn_ranges, rebuilt.fn_ranges);
    assert_eq!(cached.src_lines, rebuilt.src_lines);
}
