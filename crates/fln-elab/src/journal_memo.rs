//! Tables decoded from environment journals, kept between the commands of a file.
//!
//! A command that asks for a table such as "every registered structure" used to decode and
//! validate the whole journal, imported modules included, although a command rarely adds a row.
use fln_core::name::Name;
use fln_env::environment::Environment;
use std::collections::BTreeSet;

/// The last table decoded, the environment it was decoded in, and the names its rows mention
/// that were not visible there.
///
/// The table holds in every environment that only adds declarations to that one, leaves
/// `journals` alone and still declares none of the hidden names: a row was validated against
/// admitted declarations, and an admitted declaration never changes. The anchor stays where it
/// was, so abandoned branches and re-elaborated suffixes of a file find it too.
pub(crate) struct JournalMemo<T> {
    cached: Option<(Environment, BTreeSet<Name>, T)>,
}

impl<T: Clone> JournalMemo<T> {
    pub(crate) const fn new() -> Self {
        Self { cached: None }
    }

    pub(crate) fn get(&self, env: &Environment, journals: &[&Name]) -> Option<T> {
        let (anchor, hidden, table) = self.cached.as_ref()?;
        (env.preserves_extensions_from(anchor, journals)
            && env.hidden_names_still_absent(anchor, hidden))
        .then(|| table.clone())
    }

    pub(crate) fn set(&mut self, env: &Environment, hidden: BTreeSet<Name>, table: T) {
        self.cached = Some((env.clone(), hidden, table));
    }
}
