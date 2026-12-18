//! Trusted local benchmark server for the inner proof.

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

use mldsa_gkr::{RECORD_BYTES, Record, SIGNED_RECORD_BYTES};
use mldsa_resident::{Result, count_ns, read_rows, serve, write};
use serde_json::{Value, json};
use std::fs;
use std::time::Instant;

fn inner(args: &[String], budget: usize) -> Result<Value> {
    let [action, input, path] = args else {
        return Err("expected prove|verify INPUT PROOF".into());
    };
    let wire = fs::read(input)?;
    match action.as_str() {
        "prove" => {
            let rows = read_rows::<SIGNED_RECORD_BYTES>(&wire)?;
            let start = Instant::now();
            let proof = mldsa_gkr::prove(rows, budget)?;
            let total = count_ns(start);
            write(path, &proof)?;
            Ok(json!({"n": rows.len(), "proof_bytes": proof.len(), "internal_ns": {"total": total}}))
        }
        "verify" => {
            let rows = read_rows::<RECORD_BYTES>(&wire)?
                .iter()
                .map(Record::from)
                .collect::<Vec<_>>();
            let proof = fs::read(path)?;
            let start = Instant::now();
            mldsa_gkr::verify(&rows, &proof, budget)?;
            Ok(json!({"verify_ns": count_ns(start), "n": rows.len()}))
        }
        _ => Err("unknown inner command".into()),
    }
}

fn main() -> Result<()> {
    serve(
        |mode| match mode {
            "inner" => Ok(()),
            _ => Err("expected server inner".into()),
        },
        |_, args, budget| inner(args, budget),
    )
}
