//! Notify the session if stdout makes no progress, including during the first write or flush.
use std::{
    future::Future,
    io,
    pin::Pin,
    task::{Context, Poll},
    time::Duration,
};
use tokio::{io::AsyncWrite, sync::oneshot, time::Sleep};

pub(super) struct Output<W> {
    inner: W,
    timer: Option<Pin<Box<Sleep>>>,
    closed: Option<oneshot::Sender<io::ErrorKind>>,
}

impl<W> Output<W> {
    pub(super) fn new(inner: W) -> (Self, oneshot::Receiver<io::ErrorKind>) {
        let (tx, rx) = oneshot::channel();
        (
            Self {
                inner,
                timer: None,
                closed: Some(tx),
            },
            rx,
        )
    }

    fn progress<T>(
        &mut self,
        cx: &mut Context<'_>,
        polled: Poll<io::Result<T>>,
    ) -> Poll<io::Result<T>> {
        let error = match polled {
            Poll::Ready(Ok(_)) => {
                self.timer = None;
                return polled;
            }
            Poll::Ready(Err(error)) => error,
            Poll::Pending => {
                let timer = self
                    .timer
                    .get_or_insert_with(|| Box::pin(tokio::time::sleep(Duration::from_secs(15))));
                if timer.as_mut().poll(cx).is_pending() {
                    return Poll::Pending;
                }
                io::Error::new(
                    io::ErrorKind::TimedOut,
                    "MCP stdout made no progress for 15 seconds",
                )
            }
        };
        if let Some(closed) = self.closed.take() {
            let _ = closed.send(error.kind());
        }
        Poll::Ready(Err(error))
    }
}

impl<W: AsyncWrite + Unpin> AsyncWrite for Output<W> {
    fn poll_write(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        // Limit each underlying blocking stdio write so a draining pipe reports progress.
        let chunk = &buf[..buf.len().min(4096)];
        let poll = Pin::new(&mut self.inner).poll_write(cx, chunk);
        self.progress(cx, poll)
    }
    fn poll_flush(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        let poll = Pin::new(&mut self.inner).poll_flush(cx);
        self.progress(cx, poll)
    }
    fn poll_shutdown(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        let poll = Pin::new(&mut self.inner).poll_shutdown(cx);
        self.progress(cx, poll)
    }
}
