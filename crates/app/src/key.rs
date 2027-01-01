// SPDX-License-Identifier: MPL-2.0
//! The command `replace_key` (docs/specs/quote-path.md «Команды»).

use idris_signer::replace_key;

use crate::start::Core;
use crate::{Answer, Unavailable};

impl Core {
    /// See [`crate::App::replace_key`].
    pub(crate) fn replace_key(&self, mut send: impl FnMut(Answer)) {
        send(match self.replace_lost_key() {
            Ok(()) => Answer::Done,
            Err(why) => Answer::Unavailable(why),
        });
    }

    fn replace_lost_key(&self) -> Result<(), Unavailable> {
        self.opened()?;
        Ok(replace_key(self.database()?, &*self.keys, &self.clock)?)
    }
}
