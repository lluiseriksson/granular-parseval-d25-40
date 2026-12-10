import Lake
open Lake DSL

package «GranularParseval48» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «GranularParseval48» where
  roots := #[`GranularParseval48, `AuditAxioms]
