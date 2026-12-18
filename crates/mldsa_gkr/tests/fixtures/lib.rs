use mldsa_gkr::{Record, SIGNED_RECORD_BYTES};

pub struct Fixture<'a> {
    pub name: &'a str,
    pub expected: &'a str,
    pub reason: &'a str,
    pub pk: Vec<u8>,
    pub message: Vec<u8>,
    pub signature: Vec<u8>,
}

pub fn fixtures() -> Vec<Fixture<'static>> {
    include_str!("records.tsv")
        .lines()
        .map(|line| {
            let fields: Vec<_> = line.split('\t').collect();
            assert_eq!(fields.len(), 6);
            let decode = |text: &str| {
                assert!(text.len().is_multiple_of(2));
                (0..text.len())
                    .step_by(2)
                    .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
                    .collect()
            };
            Fixture {
                name: fields[0],
                expected: fields[1],
                reason: fields[2],
                pk: decode(fields[3]),
                message: decode(fields[4]),
                signature: decode(fields[5]),
            }
        })
        .collect()
}

pub fn accepted() -> Vec<[u8; SIGNED_RECORD_BYTES]> {
    fixtures()
        .into_iter()
        .filter(|f| f.expected == "accept")
        .map(|f| {
            assert!(!f.name.is_empty());
            assert_eq!(f.reason, "-");
            [f.pk, f.message, f.signature].concat().try_into().unwrap()
        })
        .collect()
}

pub fn public(rows: &[[u8; SIGNED_RECORD_BYTES]]) -> Vec<Record<'_>> {
    rows.iter().map(Record::from).collect()
}

pub fn assert_verdict(name: &str, expected: &str, observed: &str, reason: &str, entry: &str) {
    println!("verdict\t{name}\t{expected}\t{observed}\t{entry}\t{reason}");
    assert_eq!(observed, expected, "{name} ({entry}): {reason}");
}
