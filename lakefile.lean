module
import Lake
open Lake DSL
package "PalomarPaper1V2" where
  leanOptions := #[⟨`pp.unicode.fun, true⟩]
require "leanprover-community" / "mathlib" @ git "56a005855ea17e0b0958f73ec801ae140b0a1679"
@[default_target]
lean_lib SteklovLean where
  roots := #[`SteklovLean.Palomar.Paper1.SolutionV2]
  globs := #[.submodules `SteklovLean]
