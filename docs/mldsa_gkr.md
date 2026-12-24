# ML-DSA aggregation in leanVM

Use one common program for every node of a protocol 11 tree containing ML-DSA-44, ML-DSA-65 or ML-DSA-87. The `mldsa_gkr` crate proves an ordered batch. The guest verifies the inner proof and combines its claims with those of the children. A tree can mix parameter sets, with one direct set per node.

This is unaudited research code. The [resource and model assumptions](multiset-assumptions.md) for 65 and 87 include stack size, sampler limits and proof-of-work fuel. A valid count alone does not guarantee that an execution fits.

All three sets use F192, plain WHIR and leanVM's per-proof 128-bit ROM configuration. FIPS 204 places ML-DSA-65 in category 3 and ML-DSA-87 in category 5. The aggregate does not inherit these categories. Its security is bounded by the proof system's level, which is the same as for 44. As for 44, there is no QROM claim.

## Direct records and claims

Choose a set explicitly with `aggregation::multiset::Set`. Its 32-byte scheme word consists of 31 zero bytes followed by the local byte below. These identifiers have no EIP-8288 allocation. A nonzero prefix or unknown byte fails decoding.

| Set | Local byte | Encoded key bytes | Signature prefix bytes | Record bytes | Maximum direct count |
|---|---|---:|---:|---:|---:|
| ML-DSA-44 | `0x12` | 1,312 | 32 | 1,376 | 2²⁴ = 16,777,216 |
| ML-DSA-65 | `0x13` | 1,952 | 48 | 2,032 | 2²³ = 8,388,608 |
| ML-DSA-87 | `0x14` | 2,592 | 64 | 2,688 | 2²² = 4,194,304 |

Each signer uses pure ML-DSA with empty context. Pass the original 32-byte data hash `M` unchanged. From `pk || M || signature`, `Set::record` takes `pk || M || signature prefix`. Keep every record in input order, including repeats.

The limits apply per inner proof. `Set::preflight` checks the inclusive range from one to the listed maximum before reading the proof. The padded depth is at least four. Depth 23 fails for 87. A count can pass this check and still exceed memory or execution limits.

Compute `H = Keccak-256(pk)` over exactly the encoded key. `local_from_dependencies` uses unsigned byte order. Group dependencies by scheme, sort and deduplicate (H,M) within each lane, then sort (scheme,M,H) on export. Within each scheme, `LocalClaims` stores strictly increasing `(H, M)` pairs. Equal pairs under different tags survive. Every occurrence writes one slot in its own lane. Duplicates and omissions from a requested projection use extra slots. Both padding limbs must be zero in every slot. Each lane commitment covers its declared prefix, even when empty.

For local interchange, `LocalClaims::encode` writes a little-endian 64-bit count and that many 96-byte triples. `LocalClaims::decode` requires strict order and exact length. Export fails if either stock list or a LeanDA root is present. See the [statement specification](../crates/aggregation/src/multiset/SPEC.md) for the hash inputs.

For 44 use `mldsa_gkr::prove` on signed 3,764-byte rows and `mldsa_gkr::verify` on the public records and inner proof. For 65 and 87 use the selected set with `mldsa_gkr::entry`. Pass the available memory budget in bytes.

## Building and verifying a tree

Call `lean_vm::setup(threads)` once. Choose an outer log inverse rate from 1 through 4. Call `aggregation::aggregate_common` with child pairs of `(LocalClaims, CommonProof)`, the two stock inputs, an optional `CommonBatch`, optional blob data, optional requested claims and the outer rate. It returns the claims, proof and statistics.

Supply the selected set, record slices, inner proof and available byte budget in the batch. A node accepts at most one direct set. Mixed direct batches and selected empty batches fail. Pass `None` for a merge with no direct ML-DSA input. Children may contribute several sets. By default the parent publishes the union.

Select protocol 11 and the compiled `common_guest()` externally. Its bytecode IV is `c4e082515893bdc2b5e4dc1fda91baffe348580b9d57292bef7e981d9ed5f958`. The envelope starts with 25 deferred coordinates and one value (624 bytes total), followed by the VM proof. `CommonProof::from_bytes(bytes, version)` only splits the envelope. Always call `verify` with the expected claims. A split can succeed under the wrong image. The parent checks each child against its claims, proof and deferred data. There is no automatic image selection or fallback.

In the Rust binding, call `lean_pq::Aggregate::aggregate_common(version, children, batch, available_bytes)`. Each child supplies its dependencies and proof bytes. Use `Some((scheme_word, records, inner_proof))` for a direct batch or `None` for a merge. The call returns `(dependencies, proof)`. Check the result with `lean_pq::Aggregate::verify_common(version, &dependencies, &proof)`.

## Build and test

Run from the workspace root with the committed tables.

```sh
cargo build --release --locked
cargo test --release --locked -p mldsa_gkr -- --test-threads=1
cargo test --release --locked -p aggregation --test common -- --test-threads=1
cargo test --release --locked -p aggregation --lib common_guest_identity -- --test-threads=1
```

## Benchmarks

Run from the workspace root. Each command discards one warmup and then
runs the requested number of measured passes in the same process.

```sh
cargo leanvm-bench aggregate --mldsa 1 --mldsa-set 44 --repeat 1
cargo leanvm-bench aggregate --mldsa 1 --mldsa-set 65 --repeat 1
cargo leanvm-bench aggregate --mldsa 1 --mldsa-set 87 --repeat 1
cargo leanvm-bench recursion --n 2 --mldsa-per-leaf 1 --mldsa-set 65 --repeat 1
```

Choose 44 (the default), 65 or 87 with `--mldsa-set`. Counts apply per
leaf. For mixed inputs add `--xmss` and `--sphincs` to aggregation or
`--xmss-per-leaf` and `--sphincs-per-leaf` to recursion. Each option takes
a count. With ML-DSA enabled both stock counts default to zero.

The benchmark signs in process with RustCrypto `ml-dsa` 0.1.1. It uses
distinct deterministic test keys, 32-byte messages and an empty context.
Use these keys only for benchmarks. Aggregation reports the inner proof
and leaf times separately. Recursion uses verified cached leaves and
measures the parent. Every new inner and outer proof is verified,
including the warmup.

## Results

Table 4 reports medians over ten paired rounds at 1,024 signatures per batch. We rotated the four rows each round on a shared Apple M4 Max (36 GiB, 14 logical CPUs, macOS 27.3.1, Rust 1.97.1). We used the CPU with 13 prover threads and one verifier thread, leanVM protocol 11, the 128-bit ROM configuration per proof and rate 1/2 for leaves and merges.

| Program | Set | Resident (ms/sig) | Cold (ms/sig) | Parent proof (KiB) | Parent verifier call (ms) |
| --- | --- | ---: | ---: | ---: | ---: |
| Multi | ML-DSA-44 | 2.207 | 3.799 | 307.8 | 16.45 |
| Multi | ML-DSA-65 | 3.816 | 5.535 | 307.6 | 15.86 |
| Multi | ML-DSA-87 | 5.047 | 6.877 | 307.9 | 16.54 |
| 44-only | ML-DSA-44 | 2.171 | 2.992 | 302.5 | 13.57 |

Each round used fresh prevalidated batches and independent siblings with distinct keys, random 32-byte messages and empty context. Both modes shared inputs, as did the two ML-DSA-44 programs. Each launch required at least 16 GiB available (free, inactive and speculative pages), no monitored builds and a five-second time-weighted average of at most 100% CPU outside the harness process tree (one logical CPU). Across 880 launches including preparation, one-minute load ranged from 1.812 to 10.213. The minimum available memory was 16.013 GiB.

Each batch pays for one inner proof, one leaf and one full merge. We summed these times within rounds and excluded launch waits, sibling preparation and verification. Resident times include reads and synchronized writes (`fsync`) and exclude setup and one warm-up per server. Cold times include startup and I/O through exit. Parent sizes use cold proofs. The one-thread call uses a resident proof in a fresh process after loading and decoding the proof and claims.

### Source revisions

The measured multi-parameter commit is not on a public branch. Its measurement harness is outside this branch. The published sources have the same guest image and formal sources. The multi-parameter program used the sparse verifier. The [44-only program](https://github.com/yhl125/leanVM/blob/feat/mldsa44-gkr/docs/mldsa_gkr.md) used its original verifier.

| Source | Commit | Tree |
| --- | --- | --- |
| Multi-parameter measurement | `5a0839e730da2bf5a4dde53326445dfb6480f29f` | `b2420512ec02435f0eb8b2313c8f599c1546cc5c` |
| Published multi-parameter sources | `2da69b4ba2199176b1c1d4579ca0e018eae8692d` | `4b1a6382a68145d7eaf5bcccd46bb34c0fffebfa` |
| Release, protocol 11, ML-DSA-44 | `346c1d9b95d29aa259d1903c20bcfd36ee436b45` | `60159c0f1dc74877c029b63c564f0657cda47734` |

## Formal model

Run `(cd formal/Proofs/mldsa_gkr && lake build ArkLibLintPlugin:shared)` and `(cd formal && bash check-all.sh mldsa_gkr)` with Lean 4.36.0. The gate checks the axiom dependencies of 83 declarations, including the shared 44 results. The fixed tables cover counts 1 through 4,096 at the correct depth.

The model trusts the FIPS transcription. The 65 and 87 direct-leaf calculation assumes the rejection premise, native and leaf correspondence, the written bridge, signing access in the deployed-hash assumption, exact decoding, the classical split and random-permutation models and their query budgets. The combined calculation assumes a reduction to three events. Its 126-bit floor applies only to the linear ROM coefficient. Native correspondence, full recursive security and extractor running time remain unproved.

## Regenerating the shared 44 tables

The canonical inputs in `crates/mldsa_gkr/tables` are the butterfly and pointwise netlists, `forward.json` and `schedule.json`. After changing any of them, regenerate the tables from the workspace root. This needs Python 3.12 or newer and the workspace's rustfmt.

```sh
set -eu
mkdir -p target
out=$(mktemp -d "$PWD/target/tables.XXXXXX")
python3.14 -EB crates/mldsa_gkr/tables/generate_rows.py "$out"
python3.14 -EB crates/mldsa_gkr/tables/generate_tables.py "$out"
for f in "$out/"*; do cmp "$f" "crates/mldsa_gkr/generated/$(basename "$f")"; done
```

To check the guest wiring and reproduce the shared 44 leaf in separate directories, run the following commands from the workspace root.

```sh
set -eu
mkdir -p target
out=$(mktemp -d "$PWD/target/leaf.XXXXXX")
mkdir "$out/wiring"
MLDSA_WIRING_DIR="$out/wiring" cargo test --release --locked -p mldsa_gkr export_guest_wiring -- --ignored
for f in word-incidence.txt bit-circuits.txt; do cmp "$out/wiring/$f" "guests/mldsa_gkr/generator/$f"; done
python3.14 -EB guests/mldsa_gkr/generator/generate.py --output "$out/leaf"
for f in leaf.py leaf_constants.py leaf_prelude.py selection.py; do cmp "$out/leaf/$f" "guests/mldsa_gkr/$f"; done
cmp "$out/leaf/leaf_profile.rs" crates/aggregation/src/leaf_profile.rs
```

The guest generator walks the same ordered wiring. When the guest is compiled, the shared leaf prelude and suffix are joined with the record, row-constraint and selection templates.

## Regenerating the 65 and 87 tables and leaves

Run in a clean clone. The temporary export example uses a separate copy of
the committed sources. Compare source tables, generated tables, the layout
from `tables.manifest` and all leaf outputs.

```sh
set -eu
out=$(mktemp -d "$PWD/target/sets.XXXXXX")
for s in 65 87; do
  mkdir "$out/$s" "$out/src$s"
  for gen in generate_rows generate_tables; do
    python3.14 -IB "crates/mldsa_gkr/tables/$gen.py" "$out/src$s" --set "$s" --sources
    python3.14 -IB "crates/mldsa_gkr/tables/$gen.py" "$out/$s" --set "$s"
  done
  python3.14 -IB - "$s" > "$out/$s/layout.json" <<'PY'
import json, sys
sys.path.insert(0, "guests/mldsa_gkr/generator")
import tables
print(json.dumps(tables.manifest(int(sys.argv[1])), indent=2))
PY
  for f in "$out/src$s/"*; do cmp "$f" "crates/mldsa_gkr/tables/$s/$(basename "$f")"; done
  for f in "$out/$s/"*; do cmp "$f" "crates/mldsa_gkr/generated/$s/$(basename "$f")"; done
done
mkdir "$out/routes" "$out/work"
git archive HEAD | tar -xf - -C "$out/work"
mkdir -p "$out/work/crates/mldsa_gkr/examples"
cp crates/aggregation/src/set_profiles/export.rs "$out/work/crates/mldsa_gkr/examples/"
(cd "$out/work/crates/mldsa_gkr" && cargo run --release --locked -j4 -p mldsa_gkr --example export -- "$out/routes")
python3.14 -IB guests/mldsa_gkr/generator/generate.py --sets "$out/routes" --output "$out/profiles"
for f in "$out/profiles/"*; do cmp "$f" "crates/aggregation/src/set_profiles/$(basename "$f")"; done
```

## Checking derived profiles and certificates

Run the [generator](../tools/mldsa/regenerate.py) from the repository root
after the comparisons above. It writes nine files to a fresh directory,
compares each byte string with the tracked file and prints its SHA-256.
Stop on any difference. Each later stage reads the checked repository
inputs, including the schedules it just reproduced.

```sh
set -eu
mkdir -p target
out=$(mktemp -d "$PWD/target/derived.XXXXXX")
python3.14 -IB tools/mldsa/regenerate.py "$out/files"
```

The two base-17 profiles use the shared ladder at total logs 21 through
30 and reconstruct the remaining rows through log 40 by integer search,
checking them against the shared schedule. The fixed inputs in
[budget.json](../tools/mldsa/budget.json) supply the allocation, reference
front budget, constraint counts and layer widths. Depths 4 through 23
describe the tables. Runtime admission also enforces the Keccak instance
limit, so 87 stops at depth 22.

The native and Lean emitters read these schedules and layouts. The circuit
exporter rebuilds the pointwise graphs and adder certificates. The verifier
exporter derives the gates and transcript runs. The codec examples keep
two [signed 44 rows](../tools/mldsa/records44.txt), the first two accepted
rows in each larger set's records.tsv and the 44 padding hex as fixed
corpus inputs. Matching bytes checks generation only.
