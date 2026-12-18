//! Set LEANVM_THREADS to the number of proving threads (default 1).
//! Local benchmark server. Run with `server mldsa` or `server stock`.
//! Only accept JSON lines from a trusted caller with access to the named files.

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

use aggregation::{
    AggregateClaims, AggregateProof, MldsaBatch, OutputClaims, aggregate, aggregate_mldsa, mldsa_guest, unified_guest,
};
use mldsa_resident::{Result, count_ns, read_rows, serve, write};
use serde_json::{Value, json};
use std::fs;
use std::time::Instant;

fn match_node(proof_base: &str, claims_base: &str, stock: bool) -> Result<(AggregateClaims, AggregateProof)> {
    let wire = fs::read(format!("{proof_base}.proof"))?;
    let proof = if stock {
        AggregateProof::from_bytes(&wire)
    } else {
        AggregateProof::from_mldsa_bytes(&wire)
    }
    .ok_or("invalid outer proof encoding")?;
    let claims = AggregateClaims::from_bytes(&fs::read(format!("{claims_base}.claims"))?)
        .ok_or("invalid outer claims encoding")?;
    Ok((claims, proof))
}

type Xmss = (
    lean_xmss::LeanXmssPublicKey,
    lean_xmss::Message,
    lean_xmss::LeanXmssSignature,
);
type Sphincs = (
    lean_sphincs::LeanSphincsPublicKey,
    lean_sphincs::Message,
    lean_sphincs::LeanSphincsSignature,
);

fn stock_leaf(kind: &str, path: &str, start: usize) -> Result<(Vec<Xmss>, Vec<Sphincs>)> {
    let bytes = fs::read(path)?;
    let end = start.checked_add(256).ok_or("stock record span")?;
    match kind {
        "paper-xmss" => {
            let slice = read_rows::<{ 80 + lean_xmss::SIG_SIZE }>(&bytes)?
                .get(start..end)
                .ok_or("XMSS record span")?;
            let rows = slice
                .iter()
                .map(|r| {
                    (
                        lean_xmss::LeanXmssPublicKey::from_bytes(r[..40].try_into().unwrap()),
                        r[40..80].try_into().unwrap(),
                        lean_xmss::LeanXmssSignature::from_bytes(r[80..].try_into().unwrap()),
                    )
                })
                .collect();
            Ok((rows, vec![]))
        }
        "paper-sphincs" => {
            let slice = read_rows::<{ 80 + lean_sphincs::SIG_SIZE }>(&bytes)?
                .get(start..end)
                .ok_or("SPHINCS record span")?;
            let rows = slice
                .iter()
                .map(|r| {
                    (
                        lean_sphincs::LeanSphincsPublicKey::from_bytes(r[..40].try_into().unwrap()),
                        r[40..80].try_into().unwrap(),
                        lean_sphincs::LeanSphincsSignature::from_bytes(r[80..].try_into().unwrap()),
                    )
                })
                .collect();
            Ok((vec![], rows))
        }
        _ => Err("unknown stock scheme".into()),
    }
}

fn node(args: &[String], stock: bool) -> Result<Value> {
    if let [action, proof_base, claims_base] = args
        && action == "verify"
    {
        let (claims, proof) = match_node(proof_base, claims_base, stock)?;
        let start = Instant::now();
        if !proof.verify(&claims) {
            return Err("checked aggregate verifier rejected".into());
        }
        return Ok(json!({"verify_ns": count_ns(start), "claim_count": claims.num_signature_claims()}));
    }
    let [action, base, rate, rest @ ..] = args else {
        return Err("expected leaf|paper-xmss|paper-sphincs|merge BASE RATE INPUTS".into());
    };
    let rate = rate.parse::<usize>()?;
    let mut children = Vec::new();
    let mut xmss = Vec::new();
    let mut sphincs = Vec::new();
    let records;
    let inner_proof;
    let batch = match (action.as_str(), rest) {
        ("leaf" | "mixed", [public, proof, stock_inputs @ ..]) if !stock => {
            let mixed = action == "mixed";
            if mixed != (stock_inputs.len() == 2) || (!mixed && !stock_inputs.is_empty()) {
                return Err("mixed leaf requires XMSS and SPHINCS fixture files".into());
            }
            if mixed {
                (xmss, _) = stock_leaf("paper-xmss", &stock_inputs[0], 0)?;
                (_, sphincs) = stock_leaf("paper-sphincs", &stock_inputs[1], 0)?;
                xmss.truncate(1);
                sphincs.truncate(1);
            }
            records = fs::read(public)?;
            inner_proof = fs::read(proof)?;
            Some(MldsaBatch {
                records: read_rows(&records)?,
                proof: &inner_proof,
            })
        }
        ("paper-xmss" | "paper-sphincs", [path, start]) => {
            (xmss, sphincs) = stock_leaf(action, path, start.parse()?)?;
            None
        }
        ("merge", inputs) if (1..=aggregation::MAX_RECURSIONS).contains(&inputs.len()) => {
            for input in inputs {
                children.push(match_node(input, input, stock)?);
            }
            None
        }
        _ => return Err("invalid node arguments".into()),
    };
    let start = Instant::now();
    let (claims, proof, stats) = if stock {
        aggregate(&children, xmss, sphincs, None, OutputClaims::All, rate)?
    } else {
        aggregate_mldsa(&children, xmss, sphincs, batch, None, OutputClaims::All, rate)?
    };
    let total = count_ns(start);
    let proof = proof.to_bytes();
    write(format!("{base}.proof"), &proof)?;
    write(format!("{base}.claims"), &claims.to_bytes())?;
    Ok(
        json!({"internal_ns": {"total": total}, "steps": stats.cycles, "log_inv_rate": rate, "table_heights": stats.table_heights, "proof_bytes": proof.len(), "claim_count": claims.num_signature_claims()}),
    )
}

fn main() -> Result<()> {
    serve(
        |mode| {
            match mode {
                "mldsa" => mldsa_guest(),
                "stock" => unified_guest(),
                _ => return Err("unknown server mode".into()),
            };
            Ok(())
        },
        |mode, args, _| node(args, mode == "stock"),
    )
}
