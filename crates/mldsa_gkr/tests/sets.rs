use mldsa_gkr::{
    Error, Record,
    entry::{Signed, prove, verify},
    sets::Set,
};
use mldsa_test_fixtures::assert_verdict;

const MEMORY: usize = 3 << 30;

fn decode(hex: &str) -> Vec<u8> {
    assert!(hex.len().is_multiple_of(2));
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

fn replay(set: Set, id: &str, data: &str) {
    let rows: Vec<_> = data
        .lines()
        .map(|line| {
            let fields: Vec<_> = line.split('\t').collect();
            assert_eq!(fields.len(), 6);
            assert_eq!(fields[4].len(), 64);
            (
                fields[0],
                fields[1],
                fields[2],
                decode(&fields[3..].concat()),
            )
        })
        .collect();
    let filler = Signed::parse(set, &rows[0].3).unwrap();
    assert_eq!(rows[0].1, "accept");
    for (name, expected, refusal, bytes) in &rows {
        for count in [1, 17] {
            let case = format!("{id}/{name}/{count}");
            let mut batch = vec![filler; count - 1];
            let result = Signed::parse(set, bytes).and_then(|last| {
                batch.push(last);
                prove(&batch, MEMORY)
            });
            match result {
                Ok(proof) => {
                    let public: Vec<_> = batch.iter().map(|s| s.record()).collect();
                    verify(&public, &proof, MEMORY).unwrap();
                    assert_verdict(&case, expected, "accept", "verified", "verify");
                    assert_eq!(*refusal, "-");
                }
                Err(Error::Record(reason)) => {
                    let stage = if batch.len() == count {
                        "prove"
                    } else {
                        "parse"
                    };
                    assert_verdict(&case, expected, "reject", reason, stage);
                    assert_eq!(reason, *refusal, "{case}");
                }
                Err(err) => panic!("{case}: {err}"),
            }
        }
    }

    let public = filler.record();
    for (mode, record) in [
        (
            "context",
            Record {
                context: &[1],
                ..public
            },
        ),
        (
            "length",
            Record {
                message: &public.message[..31],
                ..public
            },
        ),
    ] {
        let err = verify(&[record], &[], MEMORY).unwrap_err();
        assert_eq!(err, Error::Record("statement domain"), "{id}/{mode}");
    }
}

#[test]
fn pure_signatures() {
    replay(
        Set::Dsa65,
        "65",
        include_str!("fixtures/sets/65/records.tsv"),
    );
    replay(
        Set::Dsa87,
        "87",
        include_str!("fixtures/sets/87/records.tsv"),
    );
}
