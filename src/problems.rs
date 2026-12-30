use std::{
    error::Error,
    fmt::{self, Debug, Display},
};

pub const MAX_ERRORS: usize = 50;

pub const MAX_WARNINGS: usize = 50;

#[derive(Debug, PartialEq, Eq)]
pub struct Problems<E>(pub Vec<E>);

impl<E: Display> Problems<E> {
    pub fn joined(&self, separator: &str) -> String {
        let problems: Vec<_> = self.0.iter().map(ToString::to_string).collect();
        problems.join(separator)
    }
}

impl<E: Display> Display for Problems<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (at, problem) in self.0.iter().enumerate() {
            if at > 0 {
                f.write_str("\n")?;
            }
            problem.fmt(f)?;
        }
        Ok(())
    }
}

impl<E: Debug + Display> Error for Problems<E> {}
