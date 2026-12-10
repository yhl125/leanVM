use std::collections::HashMap;

#[derive(Debug)]
pub struct Form {
    pub bit: bool,
    // Committed columns first, then public columns.
    pub columns: Vec<usize>,
}

impl Form {
    pub fn eval(&self, columns: &[u64]) -> u64 {
        self.columns
            .iter()
            .fold(if self.bit { u64::MAX } else { 0 }, |acc, &column| {
                acc ^ columns[column]
            })
    }
}

pub struct Selection {
    pub choices: Vec<Form>,
    pub bits: Vec<Form>,
}

pub struct Table {
    pub name: String,
    pub rho: usize,
    pub columns: usize,
    pub views: usize,
    pub public: usize,
    pub ports: HashMap<String, Vec<Form>>,
    pub gates: Vec<(usize, Form, Form)>,
    pub select: Vec<Selection>,
    pub zeros: Vec<Form>,
    pub products: Vec<(Form, Form)>,
}

struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn number(&mut self) -> i32 {
        i32::from_le_bytes(self.0.split_off(..4).unwrap().try_into().unwrap())
    }

    fn list<T>(&mut self, mut read: impl FnMut(&mut Self) -> T) -> Vec<T> {
        let len = self.number();
        (0..len).map(|_| read(self)).collect()
    }

    fn label(&mut self) -> String {
        let len = self.number() as usize;
        String::from_utf8(self.0.split_off(..len).unwrap().to_vec()).unwrap()
    }

    fn form(&mut self, n: usize) -> Form {
        let bit = self.number() == 1;
        let columns = self.list(|reader| {
            let c = reader.number();
            if c < 0 { n + (!c) as usize } else { c as usize }
        });
        Form { bit, columns }
    }

    fn table(&mut self, rho: usize) -> Table {
        let name = self.label();
        let columns = self.number() as usize;
        let views = self.number() as usize;
        let public = self.number() as usize;
        let form = |r: &mut Self| r.form(columns);
        let ports = self.list(|r| (r.label(), r.list(form))).into_iter().collect();
        let gates = self.list(|r| (r.number() as usize, form(r), form(r)));
        let select = self.list(|r| Selection {
            choices: r.list(form),
            bits: (0..23).map(|_| form(r)).collect(),
        });
        let zeros = self.list(form);
        let products = self.list(|r| (form(r), form(r)));
        Table {
            name,
            rho,
            columns,
            views,
            public,
            ports,
            gates,
            select,
            zeros,
            products,
        }
    }
}

pub fn tables() -> Vec<Table> {
    let mut r = Reader(include_bytes!("../generated/templates.bin"));
    let tables = [10, 10, 10, 10, 13, 9, 6, 14, 7, 0, 12].map(|rho| r.table(rho));
    assert!(r.0.is_empty());
    tables.into()
}

impl Table {
    pub fn constraints(&self) -> usize {
        self.gates.len() + self.select.len() * 23 + self.zeros.len() + self.products.len()
    }

    // One bit per row of a group of up to 64 rows.
    pub fn complete(&self, vals: &mut [u64], mask: u64) -> Result<(), &'static str> {
        for (id, left, right) in &self.gates {
            vals[*id] = left.eval(vals) & right.eval(vals);
        }
        if self.zeros.iter().any(|f| f.eval(vals) & mask != 0)
            || self
                .products
                .iter()
                .any(|(l, r)| l.eval(vals) & r.eval(vals) & mask != 0)
        {
            return Err("row constraint");
        }
        Ok(())
    }
}

#[test]
fn census() {
    let totals: Vec<_> = tables()
        .iter()
        .map(|t| (t.columns - t.views, t.constraints()))
        .collect();
    assert_eq!(
        totals,
        [
            (552, 506),
            (5817, 5588),
            (189, 167),
            (118, 102),
            (65, 33),
            (41, 27),
            (11, 0),
            (13, 13),
            (81, 74),
            (63, 35),
            (23, 0)
        ]
    );
}
