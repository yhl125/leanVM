//! The two benchmarks: one leaf of the aggregation tree (`aggregate`), and an
//! n→1 recursion step over leaves of that size (`recursion`). Aggregation accepts
//! signature counts and a blob count; recursion accepts these counts per leaf.

use crate::mldsa;
use aggregation::{
    AggregateClaims, AggregateProof, CommonProof, OutputClaims, aggregate, aggregate_common,
    multiset::{LocalClaims, Set},
    signers_cache,
};
use bench_harness::{Plan, Timing};
use isa::{Program, Stats, pretty_f64, pretty_integer};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use rand::{Rng, SeedableRng, rngs::StdRng};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};
use std::time::Instant;

fn blobs(n: usize, seed: u64) -> Vec<lean_da::Blob> {
    let mut rng = StdRng::seed_from_u64(seed);
    let symbols: Vec<u128> = (0..n * lean_da::BLOB_SYMBOLS).map(|_| rng.random()).collect();
    symbols.as_chunks().0.to_vec()
}

/// Signatures as the aggregation API takes them, each with its key and message.
type RawLeanXmss = (LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature);
type RawLeanSphincs = (
    lean_sphincs::LeanSphincsPublicKey,
    lean_sphincs::Message,
    lean_sphincs::LeanSphincsSignature,
);

/// Cached signers `[from, to)`, as the aggregation API takes them.
fn signers(from: usize, to: usize) -> Vec<RawLeanXmss> {
    if to == 0 {
        return Vec::new();
    }
    signers_cache::get_signers(to)[from..to].to_vec()
}

/// Each leanSPHINCS signer comes with the message it signed, as the leanXMSS ones do.
fn lean_sphincs_signers(from: usize, to: usize) -> Vec<RawLeanSphincs> {
    if to == 0 {
        return Vec::new();
    }
    signers_cache::get_lean_sphincs_signers(to)[from..to].to_vec()
}

/// Report the shape and cost of one aggregation node.
fn report(label: &str, stats: &Stats, proof_bytes: usize, prove_time: &Timing, program: &Program) {
    println!("{label}");
    println!(
        "  cycles (VM steps)           : {} = {}",
        pretty_integer(stats.cycles),
        crate::report::pow(stats.cycles)
    );
    println!(
        "    details                   : {}",
        crate::report::details(stats, program.code_len())
    );
    crate::report::print_proof_size(proof_bytes);
    // The whole `aggregate` call, not just `cpu::prove`: for a node that also
    // covers replaying each child and batching the deferred claims, which are
    // real per-node costs. `--tracing` breaks it down.
    println!(
        "  proving time                : {} s{}      peak memory {} GiB",
        pretty_f64(prove_time.mean()),
        prove_time.spread(),
        crate::report::peak_gib()
    );
}

/// The blobs' matrix, `None` for no blobs.
fn matrix(blobs: &[lean_da::Blob]) -> Option<lean_da::BlobMatrix> {
    (!blobs.is_empty()).then(|| lean_da::BlobMatrix::build(blobs).expect("at most DA_MAX_ROWS blobs"))
}

/// Format the signature counts included in a leaf.
fn describe(xmss: usize, sphincs: usize, mldsa: usize, set: Set) -> String {
    [(xmss, "leanXMSS"), (sphincs, "leanSPHINCS"), (mldsa, mldsa::name(set))]
        .into_iter()
        .filter(|&(n, _)| n > 0)
        .map(|(n, scheme)| format!("{} {scheme}", pretty_integer(n)))
        .collect::<Vec<_>>()
        .join(" and ")
}

fn guest(mldsa: usize) -> &'static Program {
    if mldsa > 0 {
        aggregation::common_guest()
    } else {
        aggregation::unified_guest()
    }
}

/// Verify the warmup and every measured proof. Keep verification out of proving time.
fn measure<C, P>(
    plan: Plan,
    mut prove: impl FnMut() -> (C, P, Stats, Vec<u8>),
    inner: Option<&mldsa::Inputs>,
    verify: impl Fn(&P, &C) -> bool,
    encode: impl Fn(&P) -> Vec<u8>,
) -> (C, Stats, usize, Timing, Timing) {
    let (((claims, proof, stats, _), _), prove_time) = plan.warm_then_measure_checked(
        |last| {
            let _quiet = (!last).then(bench_harness::suppress_tracing);
            (prove(), last)
        },
        |((claims, proof, _, bytes), last)| {
            let _quiet = bench_harness::suppress_tracing();
            if let Some(inputs) = inner {
                inputs.verify(bytes);
            }
            if !last {
                assert!(verify(proof, claims), "discarded aggregate verifies");
            }
        },
    );
    let (_, verify_time) = Plan::new(plan.repeat, 0).measure_quiet(|last| {
        let _quiet = (!last).then(bench_harness::suppress_tracing);
        assert!(verify(&proof, &claims), "aggregate verifies");
    });
    (claims, stats, encode(&proof).len(), prove_time, verify_time)
}

/// Prove signatures and `n_blobs` blobs in one leaf, then verify it.
///
/// Proving runs one discarded warmup pass followed by `plan.repeat` measured
/// passes; see [`bench_harness`] for why the first pass is not
/// representative and why the cooldown matters.
pub fn run_aggregation(
    n_lean_xmss: usize,
    n_lean_sphincs: usize,
    n_mldsa: usize,
    set: Set,
    n_blobs: usize,
    log_inv_rate: usize,
    plan: Plan,
) {
    mldsa::check_count(set, n_mldsa);
    let signatures = n_lean_xmss + n_lean_sphincs + n_mldsa;
    assert!(signatures > 0 || n_blobs > 0, "a leaf needs signatures or blobs");
    let trace_span = tracing::info_span!(
        "aggregation",
        n_lean_xmss,
        n_lean_sphincs,
        n_mldsa,
        n_blobs,
        log_inv_rate
    )
    .entered();
    let raw_lean_xmss = signers(0, n_lean_xmss);
    let raw_lean_sphincs = lean_sphincs_signers(0, n_lean_sphincs);
    let mldsa = mldsa::Inputs::new(set, 0, n_mldsa);
    let blobs = blobs(n_blobs, 0);
    let mut inner_samples = Timing::default();
    let (stats, proof_bytes, prove_time, verify_time) = if let Some(inputs) = &mldsa {
        let records = inputs.records();
        let (claims, stats, size, prove, verify) = measure(
            plan,
            || {
                let start = Instant::now();
                let inner = inputs.prove();
                inner_samples.push(start.elapsed().as_secs_f64());
                let batch = mldsa::batch(set, &records, &inner);
                let (claims, proof, stats) = aggregate_common(
                    &[],
                    raw_lean_xmss.clone(),
                    raw_lean_sphincs.clone(),
                    Some(batch),
                    matrix(&blobs).as_ref(),
                    None,
                    log_inv_rate,
                )
                .expect("leaf aggregates");
                (claims, proof, stats, inner)
            },
            Some(inputs),
            CommonProof::verify,
            CommonProof::to_bytes,
        );
        assert_eq!(mldsa::count(&claims, set), n_mldsa);
        println!(
            "  verified {} inner and {} leaf proofs (including warmup)",
            plan.repeat + 1,
            plan.repeat + 1
        );
        (stats, size, prove, verify)
    } else {
        let (_, stats, size, prove, verify) = measure(
            plan,
            || {
                let (claims, proof, stats) = aggregate(
                    &[],
                    raw_lean_xmss.clone(),
                    raw_lean_sphincs.clone(),
                    matrix(&blobs).as_ref(),
                    OutputClaims::All,
                    log_inv_rate,
                )
                .expect("leaf aggregates");
                (claims, proof, stats, vec![])
            },
            None,
            AggregateProof::verify,
            AggregateProof::to_bytes,
        );
        (stats, size, prove, verify)
    };
    drop(trace_span);

    let mut inputs = Vec::new();
    if signatures > 0 {
        inputs.push(format!(
            "{} signatures",
            describe(n_lean_xmss, n_lean_sphincs, n_mldsa, set)
        ));
    }
    if n_blobs > 0 {
        inputs.push(format!("{} blobs", pretty_integer(n_blobs)));
    }
    report(
        &format!("\naggregation, {}", inputs.join(", ")),
        &stats,
        proof_bytes,
        &prove_time,
        guest(n_mldsa),
    );
    if n_mldsa > 0 {
        let mut inner = Timing::default();
        let mut leaf = Timing::default();
        for (&total, &sample) in prove_time.samples().iter().zip(&inner_samples.samples()[1..]) {
            inner.push(sample);
            leaf.push(total - sample);
        }
        for (stage, time) in [("inner proof", inner), ("leaf", leaf)] {
            println!("    {stage:<26}: {} s{}", pretty_f64(time.mean()), time.spread());
        }
    }
    if signatures > 0 {
        println!(
            "  per signature               : {} signatures/s",
            pretty_f64(signatures as f64 / prove_time.mean())
        );
    }
    if n_blobs > 0 {
        let payload_mib = size_of_val(blobs.as_slice()) as f64 / (1 << 20) as f64;
        println!(
            "  blob throughput             : {} blobs/s, {} MiB/s",
            pretty_f64(n_blobs as f64 / prove_time.mean()),
            pretty_f64(payload_mib / prove_time.mean())
        );
    }
    println!(
        "  verifying                   : {} ms",
        pretty_f64(verify_time.mean() * 1000.0)
    );
}

/// Prove `n` leaves with signatures and distinct blob payloads at `leaf_log_inv_rate`, then
/// aggregate them in one recursion step at `log_inv_rate` and verify the result. The leaves come
/// from a cache on disk, proved once in a process of their own; only the recursion step is measured.
pub fn run_recursion(
    n: usize,
    per_leaf: usize,
    lean_sphincs_per_leaf: usize,
    mldsa_per_leaf: usize,
    set: Set,
    blobs_per_leaf: usize,
    leaf_log_inv_rate: usize,
    log_inv_rate: usize,
    enable_tracing: bool,
    plan: Plan,
) {
    assert!((1..=aggregation::MAX_RECURSIONS).contains(&n), "invalid child count");
    mldsa::check_count(set, mldsa_per_leaf);
    assert!(
        per_leaf > 0 || lean_sphincs_per_leaf > 0 || mldsa_per_leaf > 0 || blobs_per_leaf > 0,
        "a leaf needs signatures or blobs"
    );
    let started = Instant::now();
    let program = guest(mldsa_per_leaf);
    let guest_instructions = program.code_len();
    let compile_time = started.elapsed();
    let shape = LeafShape {
        per_leaf,
        lean_sphincs_per_leaf,
        mldsa_per_leaf,
        set,
        blobs_per_leaf,
        log_inv_rate: leaf_log_inv_rate,
    };
    let (claims, first_root, stats, proof_bytes, prove_time, verify_time) = if mldsa_per_leaf > 0 {
        let children = shape.leaves(n, |legacy, bytes| {
            let mut claims = LocalClaims {
                legacy,
                ..Default::default()
            };
            mldsa::swap_cache_lane(&mut claims, set);
            let proof = CommonProof::from_bytes(bytes, aggregation::PROTOCOL_VERSION)?;
            proof.verify(&claims).then_some((claims, proof))
        });
        if enable_tracing {
            bench_harness::init_tracing();
        }
        let (claims, stats, size, prove, verify) = measure(
            plan,
            || {
                let (claims, proof, stats) =
                    aggregate_common(&children, vec![], vec![], None, None, None, log_inv_rate)
                        .expect("node aggregates");
                (claims, proof, stats, vec![])
            },
            None,
            CommonProof::verify,
            CommonProof::to_bytes,
        );
        assert_eq!(mldsa::count(&claims, set), n * mldsa_per_leaf);
        println!(
            "  verified {n} leaves and {} parent proofs (including warmup)",
            plan.repeat + 1
        );
        (
            claims.legacy,
            children[0].0.legacy.da_commitment,
            stats,
            size,
            prove,
            verify,
        )
    } else {
        let children = shape.leaves(n, |claims, bytes| {
            let proof = AggregateProof::from_bytes(bytes)?;
            proof.verify(&claims).then_some((claims, proof))
        });
        if enable_tracing {
            bench_harness::init_tracing();
        }
        let (claims, stats, size, prove, verify) = measure(
            plan,
            || {
                let (claims, proof, stats) =
                    aggregate(&children, vec![], vec![], None, OutputClaims::All, log_inv_rate)
                        .expect("node aggregates");
                (claims, proof, stats, vec![])
            },
            None,
            AggregateProof::verify,
            AggregateProof::to_bytes,
        );
        (claims, children[0].0.da_commitment, stats, size, prove, verify)
    };

    println!(
        "aggregation bytecode: {} instructions (2^{} padded), compiled in {} s",
        pretty_integer(guest_instructions),
        program.prog.len().trailing_zeros(),
        pretty_f64(compile_time.as_secs_f64())
    );
    let mut inputs = Vec::new();
    if per_leaf > 0 || lean_sphincs_per_leaf > 0 || mldsa_per_leaf > 0 {
        inputs.push(format!(
            "{} signatures",
            describe(per_leaf, lean_sphincs_per_leaf, mldsa_per_leaf, set)
        ));
    }
    if blobs_per_leaf > 0 {
        inputs.push(format!("{blobs_per_leaf} blobs"));
    }
    if mldsa_per_leaf > 0 || leaf_log_inv_rate != log_inv_rate {
        inputs.push(format!(
            "leaf rate = 1/{}, recursion rate = 1/{}",
            2usize.pow(leaf_log_inv_rate as u32),
            2usize.pow(log_inv_rate as u32)
        ));
    }
    report(
        &format!("\nrecursion {n}\u{2192}1, over leaves of {}", inputs.join(", ")),
        &stats,
        proof_bytes,
        &prove_time,
        program,
    );
    if blobs_per_leaf > 0 {
        assert_eq!(claims.da_commitment, first_root, "the first child's root is passed on");
    }
    println!(
        "  verifying                   : {} ms",
        pretty_f64(verify_time.mean() * 1000.0)
    );
}

/// What the leaves of a recursion step share: each one's signature and blob counts, and its rate.
#[derive(Clone, Copy)]
struct LeafShape {
    per_leaf: usize,
    lean_sphincs_per_leaf: usize,
    mldsa_per_leaf: usize,
    set: Set,
    blobs_per_leaf: usize,
    log_inv_rate: usize,
}

/// Set by [`LeafShape::leaves`] on the process it starts, which proves the leaves the cache lacks.
const PROVE_LEAVES: &str = "LEANVM_PROVE_LEAVES";

impl LeafShape {
    /// Leaf `k`'s file in the cache: its claims after their length, then its proof. One file per guest, signers'
    /// version, shape and leaf, so recursion steps of every width share their leaves.
    fn path(&self, k: usize) -> PathBuf {
        let guest = guest(self.mldsa_per_leaf).bytecode().fiat_shamir_iv();
        let mut hasher = DefaultHasher::new();
        (
            guest,
            signers_cache::VERSION,
            self.per_leaf,
            self.lean_sphincs_per_leaf,
            self.blobs_per_leaf,
            self.log_inv_rate,
            k,
        )
            .hash(&mut hasher);
        if self.mldsa_per_leaf > 0 {
            (self.set as u8, self.mldsa_per_leaf, mldsa::SIGNER_SEED).hash(&mut hasher);
        }
        let name = format!("../target/leaves-cache/leaf_{:016x}.bin", hasher.finish());
        Path::new(env!("CARGO_MANIFEST_DIR")).join(name)
    }

    /// Leaf `k` from the cache, if it is there and verifies: a leaf an earlier protocol proved is proved again.
    fn cached<T>(&self, k: usize, decode: &impl Fn(AggregateClaims, &[u8]) -> Option<T>) -> Option<T> {
        let bytes = std::fs::read(self.path(k)).ok()?;
        let (len, rest) = bytes.split_first_chunk()?;
        let (claims, proof) = rest.split_at_checked(u64::from_le_bytes(*len) as usize)?;
        let claims = AggregateClaims::from_bytes(claims)?;
        if claims.mldsa.len() != self.mldsa_per_leaf {
            return None;
        }
        decode(claims, proof)
    }

    /// The first `n` leaves, from the cache, those it lacks proved first by this same command rerun with
    /// [`PROVE_LEAVES`] set. Peak memory is the process's high-water mark, which proving them here would make a
    /// leaf's.
    fn leaves<T>(&self, n: usize, decode: impl Fn(AggregateClaims, &[u8]) -> Option<T>) -> Vec<T> {
        if std::env::var_os(PROVE_LEAVES).is_some() {
            let missing: Vec<_> = (0..n).filter(|&k| self.cached(k, &decode).is_none()).collect();
            self.prove_missing(n, &missing);
            std::process::exit(0);
        }
        let cached = || (0..n).map(|k| self.cached(k, &decode)).collect::<Option<Vec<_>>>();
        cached().unwrap_or_else(|| {
            let status = std::process::Command::new(std::env::current_exe().expect("this binary's path"))
                .args(std::env::args_os().skip(1))
                .env(PROVE_LEAVES, "1")
                .status()
                .expect("the leaves' process starts");
            assert!(status.success(), "the leaves' process failed");
            cached().expect("every leaf is cached")
        })
    }

    /// Prove those of the first `n` leaves that the cache lacks, each written to its file.
    fn prove_missing(&self, n: usize, missing: &[usize]) {
        let lean_xmss = signers(0, n * self.per_leaf);
        let lean_sphincs = lean_sphincs_signers(0, n * self.lean_sphincs_per_leaf);
        for (done, &k) in missing.iter().enumerate() {
            println!("  proving leaf {}/{}", done + 1, missing.len());
            let mldsa = mldsa::Inputs::new(self.set, k, self.mldsa_per_leaf);
            let xmss = lean_xmss[k * self.per_leaf..][..self.per_leaf].to_vec();
            let sphincs = lean_sphincs[k * self.lean_sphincs_per_leaf..][..self.lean_sphincs_per_leaf].to_vec();
            let matrix = matrix(&blobs(self.blobs_per_leaf, k as u64));
            let (claims, proof) = if let Some(inputs) = mldsa {
                let inner = inputs.prove();
                inputs.verify(&inner);
                let records = inputs.records();
                let batch = mldsa::batch(self.set, &records, &inner);
                let (mut claims, proof, _) = aggregate_common(
                    &[],
                    xmss,
                    sphincs,
                    Some(batch),
                    matrix.as_ref(),
                    None,
                    self.log_inv_rate,
                )
                .expect("leaf aggregates");
                assert!(proof.verify(&claims));
                println!("  verified inner and leaf proofs");
                mldsa::swap_cache_lane(&mut claims, self.set);
                (claims.legacy, proof.to_bytes())
            } else {
                let (claims, proof, _) = aggregate(
                    &[],
                    xmss,
                    sphincs,
                    matrix.as_ref(),
                    OutputClaims::All,
                    self.log_inv_rate,
                )
                .expect("leaf aggregates");
                assert!(proof.verify(&claims));
                (claims, proof.to_bytes())
            };
            let claims = claims.to_bytes();
            let bytes = [&(claims.len() as u64).to_le_bytes()[..], &claims, &proof].concat();
            // Written beside its place, then moved there: a reader never finds half a leaf.
            let path = self.path(k);
            let partial = path.with_extension(format!("{}.partial", std::process::id()));
            std::fs::create_dir_all(path.parent().expect("the cache's directory"))
                .and_then(|()| std::fs::write(&partial, bytes))
                .and_then(|()| std::fs::rename(&partial, &path))
                .expect("the leaf is cached");
        }
    }
}
