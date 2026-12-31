//! Exit codes.

/// What the process reports. Ordered by precedence: when several apply, the greatest wins, so
/// invalid source outranks a failed check.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Exit {
    /// The requested check passed, or the request was carried out. That methods can finish may have
    /// been searched only within a bound; the report then states it (`checks.feasibility_bound`).
    Pass = 0,
    /// A failed acceptance check, an unsupported obligation, failed or unavailable evidence, an empty
    /// design, or an absent requested witness.
    Fail = 1,
    /// The source is invalid.
    InvalidSource = 2,
    /// Wrong usage, a missing file or tool, or an analysis this build lacks.
    Environment = 3,
    /// A defect in `pudding`.
    Internal = 4,
}

impl Exit {
    pub const ALL: [Exit; 5] = [Exit::Pass, Exit::Fail, Exit::InvalidSource, Exit::Environment, Exit::Internal];

    pub fn code(self) -> i32 {
        self as i32
    }

    pub fn from_code(code: i64) -> Option<Exit> {
        Exit::ALL.into_iter().find(|e| i64::from(e.code()) == code)
    }

    /// Combine the outcomes of two parts of one request.
    pub fn and(self, other: Exit) -> Exit {
        self.max(other)
    }
}

/// Make every panic print one short message and exit 4.
pub fn install_panic_hook() {
    std::panic::set_hook(Box::new(|info| {
        use std::io::Write;
        // The verifier catches this one and reports it as a limitation.
        if pudding_verify::is_shielded() {
            return;
        }
        let message = info
            .payload()
            .downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| info.payload().downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "unknown error".into());
        let place = info.location().map(|l| format!(" ({}:{})", l.file(), l.line())).unwrap_or_default();
        // A failed write must not panic again.
        let _ = writeln!(std::io::stderr(), "pudding: internal error: {message}{place}");
        std::process::exit(Exit::Internal.code());
    }));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn precedence() {
        use Exit::*;
        assert_eq!(InvalidSource.and(Fail), InvalidSource);
        assert_eq!(Fail.and(InvalidSource), InvalidSource);
        assert_eq!(Pass.and(Fail), Fail);
        assert_eq!(Environment.and(InvalidSource), Environment);
        assert_eq!(Internal.and(Environment), Internal);
        assert_eq!(Exit::ALL.map(Exit::code), [0, 1, 2, 3, 4]);
        assert_eq!(Exit::ALL.map(|e| Exit::from_code(e.code().into())), Exit::ALL.map(Some));
        assert_eq!(Exit::from_code(5), None);
    }
}
