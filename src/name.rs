use std::{
    fmt::{self, Write},
    str::FromStr,
    sync::Arc,
};

use thiserror::Error;

#[derive(Debug, Error, PartialEq, Eq)]
pub enum NameError {
    #[error("'{0}' is not a valid name")]
    Invalid(String),
    #[error("'{0}' is longer than {1} bytes")]
    TooLong(String, usize),
    #[error("'{0}' is reserved")]
    Reserved(String),
}

pub const MAX_NAMESPACE_BYTES: usize = 256;

pub const MAX_RELATION_BYTES: usize = 64;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NamespaceName(Arc<str>);

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RelationName(Arc<str>);

macro_rules! name_type {
    ($name:ident, $check:ident) => {
        impl $name {
            pub fn new_unchecked(name: impl Into<Arc<str>>) -> Self {
                Self(name.into())
            }

            pub fn as_str(&self) -> &str {
                &self.0
            }
        }

        impl FromStr for $name {
            type Err = NameError;

            fn from_str(text: &str) -> Result<Self, NameError> {
                $check(text)?;
                Ok(Self(text.into()))
            }
        }

        impl TryFrom<&str> for $name {
            type Error = NameError;

            fn try_from(text: &str) -> Result<Self, NameError> {
                text.parse()
            }
        }

        impl AsRef<str> for $name {
            fn as_ref(&self) -> &str {
                &self.0
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(&self.0)
            }
        }
    };
}

name_type!(NamespaceName, check_namespace_name);
name_type!(RelationName, check_relation_name);

fn check_namespace_name(text: &str) -> Result<(), NameError> {
    if text.len() > MAX_NAMESPACE_BYTES {
        Err(NameError::TooLong(quote(text), MAX_NAMESPACE_BYTES))
    } else if !text.split('.').all(is_name) {
        Err(NameError::Invalid(quote(text)))
    } else if text
        .split('.')
        .any(|segment| segment.eq_ignore_ascii_case("this"))
    {
        Err(NameError::Reserved(quote(text)))
    } else {
        Ok(())
    }
}

fn check_relation_name(text: &str) -> Result<(), NameError> {
    if text.len() > MAX_RELATION_BYTES {
        Err(NameError::TooLong(quote(text), MAX_RELATION_BYTES))
    } else if !is_name(text) {
        Err(NameError::Invalid(quote(text)))
    } else if is_reserved(text) {
        Err(NameError::Reserved(quote(text)))
    } else {
        Ok(())
    }
}

fn is_name(text: &str) -> bool {
    let mut chars = text.chars();
    chars
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_reserved(name: &str) -> bool {
    ["this", "namespace", "theory"]
        .iter()
        .any(|reserved| name.eq_ignore_ascii_case(reserved))
}

pub const MAX_QUOTE_BYTES: usize = 64;

const CUT_MARK: &str = "...";

pub fn quote(text: &str) -> String {
    let mut quoted = String::new();
    let mut written = String::new();
    let mut length_before_cut = 0;
    for c in text.chars() {
        written.clear();
        if is_hidden(c) {
            let _ = write!(written, "\\u{{{:04x}}}", u32::from(c));
        } else {
            written.push(c);
        }
        if quoted.len() + written.len() > MAX_QUOTE_BYTES {
            quoted.truncate(length_before_cut);
            quoted.push_str(CUT_MARK);
            break;
        }
        quoted.push_str(&written);
        if quoted.len() + CUT_MARK.len() <= MAX_QUOTE_BYTES {
            length_before_cut = quoted.len();
        }
    }
    quoted
}

fn is_hidden(c: char) -> bool {
    c.is_control()
        || matches!(
            u32::from(c),
            0xAD | 0x34F
                | 0x61C
                | 0x115F..=0x1160
                | 0x17B4..=0x17B5
                | 0x180B..=0x180F
                | 0x200B..=0x200F
                | 0x2028..=0x202E
                | 0x2060..=0x206F
                | 0x3164
                | 0xFE00..=0xFE0F
                | 0xFEFF
                | 0xFFA0
                | 0xFFF0..=0xFFFB
                | 0x1BCA0..=0x1BCA3
                | 0x1D173..=0x1D17A
                | 0xE0000..=0xE0FFF
        )
}
