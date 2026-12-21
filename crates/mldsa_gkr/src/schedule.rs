use crate::Error;
pub use crate::entry::preflight as preflight_set;

const SCALAR_BYTES: usize = size_of::<primitives::field::F192>();

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Level {
    pub columns: usize,
    pub rate: usize,
    pub folds: usize,
    pub agreement: u64,
    pub queries: usize,
    pub slack: u64,
    pub sqrt_lower: u64,
}

impl Level {
    pub const fn tree_height(self) -> usize {
        self.columns + self.rate
    }

    pub const fn draws(self) -> usize {
        self.queries.div_ceil(192 / self.tree_height())
    }
}

include!("../generated/schedule.rs");

pub const MAX_COUNT: usize = 1 << MAX_DEPTH;

const _: () = {
    assert!(FOLD_GRIND == 0 && OUT_OF_DOMAIN_GRIND == 0 && RING_GRIND == 0);
    assert!(QUERY_GRIND == verifier::QUERY_GRINDING_BITS as usize);
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Preflight {
    pub count: usize,
    pub depth: usize,
    pub padded: usize,
    pub stack_log: usize,
    pub levels: &'static [Level],
}

pub fn preflight(count: usize) -> Result<Preflight, Error> {
    let shape = checked_size(count)?;
    // checked_size selects immutable geometry by depth. Count and memory remain per request.
    use std::sync::OnceLock;
    static CHECKS: [OnceLock<Result<(), Error>>; SCHEDULES.len()] = [const { OnceLock::new() }; SCHEDULES.len()];
    CHECKS[shape.depth - MIN_DEPTH]
        .get_or_init(|| shape.validate_levels())
        .clone()?;
    Ok(shape)
}

fn checked_size(count: usize) -> Result<Preflight, Error> {
    if !(1..=MAX_COUNT).contains(&count) {
        return Err(Error::BatchSize(count));
    }
    let depth = count.next_power_of_two().ilog2().max(MIN_DEPTH as u32) as usize;
    Ok(Preflight {
        count,
        depth,
        padded: 1 << depth,
        stack_log: STACK_BASE + depth,
        levels: SCHEDULES[depth - MIN_DEPTH],
    })
}

impl Preflight {
    pub fn validate(self) -> Result<(), Error> {
        if self != preflight(self.count)? {
            return Err(Error::Proof("noncanonical schedule".into()));
        }
        Ok(())
    }

    fn validate_levels(self) -> Result<(), Error> {
        let mut cols = self.stack_log;
        let mut rate = 1;
        for (i, level) in self.levels.iter().enumerate() {
            let folds = if i == 0 { 6 } else { 4 };
            if level.folds != folds
                || cols.checked_sub(folds) != Some(level.columns)
                || rate != level.rate
                || !(1..=63).contains(&level.tree_height())
                || !(1..=256).contains(&level.queries)
                || level.slack == 0
                || level.sqrt_lower == 0
                || level.queries != QUERY_COUNTS[self.depth - MIN_DEPTH][i]
                || (level.columns <= 5) != (i + 1 == self.levels.len())
            {
                return Err(Error::Proof("schedule geometry".into()));
            }
            cols = level.columns;
            rate += folds
                - if i == 0 {
                    INITIAL_REDUCTION
                } else {
                    SUBSEQUENT_REDUCTION
                };
        }
        if self.stack_log <= verifier::MAX_STACKED_LOG
            && verifier::whir_queries(self.stack_log, 1) != Some(QUERY_COUNTS[self.depth - MIN_DEPTH])
        {
            return Err(Error::Proof("stock query schedule".into()));
        }
        if self.levels.is_empty() {
            return Err(Error::Proof("empty schedule".into()));
        }
        Ok(())
    }

    pub fn check_prover_memory(self, available: usize) -> Result<(), Error> {
        self.validate()?;
        if self.prover_working_bytes(isize::MAX as usize)? > available {
            return Err(Error::Resource("insufficient memory for the prover working set"));
        }
        Ok(())
    }

    pub fn check_verifier_memory(self, available: usize) -> Result<(), Error> {
        self.validate()?;
        // Keep the conservative address-width guard for the full Keccak block.
        if allocation_bytes((self.depth + 13) as u32, SCALAR_BYTES, isize::MAX as usize).is_none() {
            return Err(Error::Resource("verifier buffers exceed host address width"));
        }
        // Per-position wiring maps coexist with fixed constraint tables.
        let working_bytes = self
            .padded
            .checked_mul(1024 * 1024)
            .and_then(|bytes| bytes.checked_add(512 * 1024 * 1024))
            .ok_or(Error::Resource("verifier working set size overflow"))?;
        if working_bytes > available {
            return Err(Error::Resource("insufficient memory for the verifier working set"));
        }
        Ok(())
    }

    fn prover_working_bytes(self, max_allocation: usize) -> Result<usize, Error> {
        let bytes = |log, stride| {
            allocation_bytes(log, stride, max_allocation)
                .ok_or(Error::Resource("prover buffers exceed host address width"))
        };
        bytes(self.stack_log as u32, 8)?;
        bytes((self.depth + 13) as u32, SCALAR_BYTES)?;
        for (index, level) in self.levels.iter().enumerate() {
            let row_words = if index == 0 { 1 << level.folds } else { 3 << level.folds };
            bytes(level.tree_height() as u32, 8 * row_words)?;
        }
        // The committed stack and several prover work buffers can coexist.
        self.padded
            .checked_mul(4 * 1024 * 1024)
            .ok_or(Error::Resource("prover working set size overflow"))
    }

    pub(crate) fn whir_config(self) -> verifier::WhirConfig {
        if self.stack_log == 17 + self.depth {
            return crate::entry::config(self);
        }
        verifier::WhirConfig {
            folds: self.levels.iter().map(|level| level.folds).collect(),
            log_inv_rates: self.levels.iter().map(|level| level.rate).collect(),
            queries: QUERY_COUNTS[self.depth - MIN_DEPTH],
        }
    }
}

fn allocation_bytes(log: u32, stride: usize, max: usize) -> Option<usize> {
    1usize.checked_shl(log)?.checked_mul(stride).filter(|&size| size <= max)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preflight_checks_transitions_and_resources() {
        for depth in MIN_DEPTH..=MAX_DEPTH {
            let padded = 1 << depth;
            for count in [padded / 2 + 1, padded - 1, padded] {
                let shape = preflight(count).unwrap();
                assert_eq!((shape.depth, shape.padded), (depth, padded));
                shape.validate().unwrap();
                let config = shape.whir_config();
                for (index, &level) in shape.levels.iter().enumerate() {
                    assert_eq!(config.queries[index], level.queries);
                    assert_eq!(config.folds[index], level.folds);
                    assert_eq!(config.log_inv_rates[index], level.rate);
                    assert_eq!(level.draws(), level.queries.div_ceil(192 / level.tree_height()));
                }
            }
        }
        assert_eq!(preflight(1).unwrap().padded, 16);

        for count in [0, MAX_COUNT + 1, usize::MAX] {
            assert_eq!(preflight(count), Err(Error::BatchSize(count)));
        }
        let above_cap = preflight(4097).unwrap();
        let max = preflight(MAX_COUNT).unwrap();
        assert_eq!(max.levels[0].tree_height(), 35);
        assert_eq!(allocation_bytes(usize::BITS, 1, usize::MAX), None);
        assert_eq!(allocation_bytes(usize::BITS - 1, 2, usize::MAX), None);
        assert_eq!(allocation_bytes(31, 1, i32::MAX as usize), None);
        assert!(matches!(above_cap.check_verifier_memory(1), Err(Error::Resource(_))));
        assert_eq!(above_cap.check_verifier_memory(usize::MAX), Ok(()));
        assert!(matches!(
            max.prover_working_bytes(i32::MAX as usize),
            Err(Error::Resource(_))
        ));
        assert!(matches!(above_cap.prover_working_bytes(1), Err(Error::Resource(_))));
        let bytes = above_cap.prover_working_bytes(isize::MAX as usize).unwrap();
        assert!(matches!(
            above_cap.check_prover_memory(bytes - 1),
            Err(Error::Resource(_))
        ));
        assert_eq!(above_cap.check_prover_memory(bytes), Ok(()));
    }
}
