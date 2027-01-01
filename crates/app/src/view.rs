// SPDX-License-Identifier: MPL-2.0
//! Whether the display is open (docs/specs/quote-path.md «Слова», «Команды»), and who is told.

/// Why the display is closed: no command gives content of a source.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Closed {
    /// The first pass over the steps of the start has not ended. This is no refusal.
    Starting,
    /// The clock is behind the watermark (S11).
    Clock,
    /// Another process has the database open: Idris is already running.
    Busy,
    /// The database did not open for any other reason.
    Database,
    /// `closed` of the contract: the policy of the app was not accepted, or a cleanup has
    /// failed.
    Unchecked,
}

impl Closed {
    /// The name for the interface, as [`crate::Unavailable::name`].
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Closed::Starting => "starting",
            Closed::Clock => "clock",
            Closed::Busy => "busy",
            Closed::Database => "database",
            Closed::Unchecked => "closed",
        }
    }
}

/// What a watcher is told. There is never content in it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Notice {
    Open,
    Closed(Closed),
    /// The display is open as before, but a cleanup has deleted a text or units: what is on
    /// the screen has to be asked for again. A new policy needs no notice of its own: it is
    /// published only while the display is closed.
    Changed,
}

type Watcher = Box<dyn FnMut(Notice) + Send>;

/// The state of the display and its watcher.
pub(crate) struct View {
    /// `None` if the display is open.
    closed: Option<Closed>,
    watcher: Option<Watcher>,
}

impl View {
    pub(crate) fn new() -> View {
        View {
            closed: Some(Closed::Starting),
            watcher: None,
        }
    }

    /// Why the display is closed, `None` if it is open.
    pub(crate) fn closed(&self) -> Option<Closed> {
        self.closed
    }

    /// See [`crate::App::watch`].
    pub(crate) fn watch(&mut self, mut watcher: Watcher) {
        watcher(self.state());
        self.watcher = Some(watcher);
    }

    /// Open the display, or close it for the reason `closed`, and tell the watcher if that is
    /// news. `deleted`: whether a text or units were deleted; it is told only if the display
    /// was open and stays so, for otherwise nothing is on the screen.
    pub(crate) fn set(&mut self, closed: Option<Closed>, deleted: bool) {
        let before = self.state();
        self.closed = closed;
        let now = self.state();
        let notice = if now != before {
            now
        } else if deleted && now == Notice::Open {
            Notice::Changed
        } else {
            return;
        };
        if let Some(watcher) = &mut self.watcher {
            watcher(notice);
        }
    }

    fn state(&self) -> Notice {
        self.closed.map_or(Notice::Open, Notice::Closed)
    }
}
