pub mod expr;
pub(crate) mod intern;
pub mod interner;
pub mod level;
pub mod lit;
pub mod name;

/// This thread's name, level, and literal tables, frozen so that other threads
/// can layer theirs over them and read the handles in shared expressions.
#[derive(Clone)]
pub struct SharedTables {
    names: std::sync::Arc<intern::Interner<str>>,
    levels: level::FrozenLevels,
    lits: lit::FrozenLits,
}

impl SharedTables {
    pub fn freeze() -> Self {
        Self {
            names: name::freeze_names(),
            levels: level::freeze_levels(),
            lits: lit::freeze_lits(),
        }
    }

    pub fn adopt(&self) {
        name::adopt_names(self.names.clone());
        level::adopt_levels(self.levels.clone());
        lit::adopt_lits(self.lits.clone());
    }
}
