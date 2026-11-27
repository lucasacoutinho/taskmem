//! Check each newline-delimited request before rmcp buffers and parses it.
//!
//! rmcp drops a line it cannot parse without replying, so a request it would
//! reject for size or nesting ends the session with a diagnostic instead of
//! leaving the client waiting.
use std::{
    fmt, io,
    pin::Pin,
    sync::{Arc, OnceLock},
    task::{Context, Poll, ready},
};
use tokio::io::{AsyncRead, ReadBuf};

/// Default cap: room for a legal 128 × 64,000-character `verify` in escaped JSON.
pub const DEFAULT_MAX_FRAME_BYTES: u64 = 256 * 1024 * 1024;

/// Deepest container nesting, counting the request object, that rmcp's serde_json parser accepts.
pub const MAX_FRAME_DEPTH: u32 = 127;

/// Why the input side ended the session.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rejection {
    TooLong(u64),
    TooDeep,
}

impl fmt::Display for Rejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooLong(cap) => write!(f, "MCP request exceeds {cap} bytes"),
            Self::TooDeep => write!(f, "MCP request nests deeper than {MAX_FRAME_DEPTH} levels"),
        }
    }
}

/// Tracks one line: its byte count and JSON container depth outside strings.
#[derive(Default)]
struct Line {
    bytes: u64,
    depth: u32,
    in_string: bool,
    escaped: bool,
}

impl Line {
    fn push(&mut self, b: u8, cap: u64) -> Option<Rejection> {
        if b == b'\n' {
            *self = Self::default();
            return None;
        }
        self.bytes += 1;
        if self.bytes > cap {
            return Some(Rejection::TooLong(cap));
        }
        if self.in_string {
            match (self.escaped, b) {
                (true, _) => self.escaped = false,
                (false, b'\\') => self.escaped = true,
                (false, b'"') => self.in_string = false,
                _ => {}
            }
            return None;
        }
        match b {
            b'"' => self.in_string = true,
            b'[' | b'{' => {
                self.depth += 1;
                if self.depth > MAX_FRAME_DEPTH {
                    return Some(Rejection::TooDeep);
                }
            }
            b']' | b'}' => self.depth = self.depth.saturating_sub(1),
            _ => {}
        }
        None
    }
}

pub(super) struct Input<R> {
    inner: R,
    cap: u64,
    line: Line,
    rejected: Arc<OnceLock<Rejection>>,
}

impl<R> Input<R> {
    /// rmcp ends the session quietly on a read error, so `serve` reads the reason from the handle.
    pub(super) fn new(inner: R, cap: u64) -> (Self, Arc<OnceLock<Rejection>>) {
        let rejected = Arc::new(OnceLock::new());
        let input = Self {
            inner,
            cap,
            line: Line::default(),
            rejected: rejected.clone(),
        };
        (input, rejected)
    }
}

fn error(rejection: Rejection) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, rejection.to_string())
}

impl<R: AsyncRead + Unpin> AsyncRead for Input<R> {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        if let Some(&rejection) = self.rejected.get() {
            return Poll::Ready(Err(error(rejection)));
        }
        let start = buf.filled().len();
        ready!(Pin::new(&mut self.inner).poll_read(cx, buf))?;
        let this = &mut *self;
        let mut found = None;
        for (at, &b) in buf.filled()[start..].iter().enumerate() {
            if let Some(rejection) = this.line.push(b, this.cap) {
                found = Some((at, rejection));
                break;
            }
        }
        if let Some((at, rejection)) = found {
            let _ = this.rejected.set(rejection);
            // Deliver only complete earlier frames from this read; fail on the next poll.
            let keep = buf.filled()[start..start + at]
                .iter()
                .rposition(|&b| b == b'\n')
                .map_or(0, |i| i + 1);
            buf.set_filled(start + keep);
            if keep == 0 {
                return Poll::Ready(Err(error(rejection)));
            }
        }
        Poll::Ready(Ok(()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scan(text: &str, cap: u64) -> Option<Rejection> {
        let mut line = Line::default();
        text.bytes().find_map(|b| line.push(b, cap))
    }

    #[test]
    fn depth_ignores_brackets_in_strings_and_escapes() {
        let deep = |n: usize| format!("{}{}", "[".repeat(n), "]".repeat(n));
        assert_eq!(scan(&deep(127), u64::MAX), None);
        assert_eq!(scan(&deep(128), u64::MAX), Some(Rejection::TooDeep));
        let quoted = format!(r#"{{"a":"{}\"[{{","b":[]}}"#, "[".repeat(300));
        assert_eq!(scan(&quoted, u64::MAX), None);
        // A newline resets depth for the next frame.
        let two = format!("{}\n{}", "[".repeat(100), deep(100));
        assert_eq!(scan(&two, u64::MAX), None);
    }

    #[test]
    fn byte_cap_counts_bytes_before_the_newline() {
        assert_eq!(scan("abcd\nabcd", 4), None);
        assert_eq!(scan("abcde", 4), Some(Rejection::TooLong(4)));
    }
}
