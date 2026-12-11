use super::{schema::Declaration, simd};
use crate::error::{Error, Result};
use std::io::BufRead;

pub fn read(
    input: impl BufRead,
    line_offset: usize,
) -> impl Iterator<Item = Result<(usize, Declaration)>> {
    input
        .split(b'\n')
        .enumerate()
        .filter_map(move |(index, line)| {
            let number = line_offset + index + 1;
            match line {
                Ok(bytes) if bytes.iter().all(u8::is_ascii_whitespace) => None,
                Ok(bytes) => Some(
                    simd::parse(&bytes)
                        .map(|decl| (number, decl))
                        .map_err(|err| Error::new(format!("line {number}: {err}"))),
                ),
                Err(err) => Some(Err(Error::new(format!("line {number}: {err}")))),
            }
        })
}
