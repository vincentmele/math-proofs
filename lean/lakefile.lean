import Lake
open Lake DSL

-- Lean v4.33.1 (lean-toolchain), Mathlib 0df444a (the Prove2Me environment), autoImplicit off as on Prove2Me.
package «math_proofs» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

-- The vendored Prove2Me closure keeps the platform's module names (Theorems.Thm_*, Definitions.Def_*), so every
-- published statement imports its dependencies unchanged.
-- These libraries have no root file, so `globs` names their modules (`lake build Statements` builds every
-- Statements/*.lean file).
lean_lib «P2MRelease» where
  srcDir := "vendor"
  globs := #[.submodules `P2MRelease]
lean_lib «Definitions» where
  srcDir := "vendor"
  globs := #[.submodules `Definitions]
lean_lib «Proofs» where
  srcDir := "vendor"
  globs := #[.submodules `Proofs]
lean_lib «Theorems» where
  srcDir := "vendor"
  globs := #[.submodules `Theorems]
lean_lib «MathProofs» where
lean_lib «Statements» where
  globs := #[.submodules `Statements]
@[default_target]
lean_lib «Check» where
