pub(crate) mod copies;
pub mod expr;
pub(crate) mod intern;
pub mod interner;
pub mod level;
pub mod lit;
pub mod name;
pub(crate) mod packed;

/// This thread's name, level, and literal tables, frozen so that other threads
/// can layer theirs over them and read the handles in shared expressions.
#[derive(Clone)]
pub struct SharedTables {
    pub(crate) names: std::sync::Arc<intern::StrInterner>,
    params: std::sync::Arc<name::ParamListTable>,
    levels: level::FrozenLevels,
    lits: lit::FrozenLits,
}

impl SharedTables {
    pub fn freeze() -> Self {
        Self {
            names: name::freeze_names(),
            params: name::freeze_params(),
            levels: level::freeze_levels(),
            lits: lit::freeze_lits(),
        }
    }

    pub fn adopt(&self) {
        name::adopt_names(self.names.clone());
        name::adopt_params(self.params.clone());
        level::adopt_levels(self.levels.clone());
        lit::adopt_lits(self.lits.clone());
    }
}
