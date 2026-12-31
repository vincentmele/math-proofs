/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.LeanLabBV.PNTPort.DirichletZF.one_exceptional`, Prove2Me theorem bac35582-3aba-5aa7-80d6-9a278cb316b2
  https://prove2.me/theorems/bac35582-3aba-5aa7-80d6-9a278cb316b2
Statement by vincentmele, published 2026-12-22 13:33 UTC.
Proof used: accepted submission ea6de4e3-20f7-4b30-851a-f9fa6a296b04 by vincentmele,
  submitted 2026-12-22 13:35 UTC, accepted 2026-12-22 13:36 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_one_exceptional.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 13:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_one_exceptional`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Page
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_ZeroFreeReal
import Batteries.Tactic.Lemma
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_one_exceptional

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric Classical

open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

theorem HughesCSP.LeanLabBV.PNTPort.DirichletZF.one_exceptional : ∃ c₅ : ℝ, 0 < c₅ ∧ c₅ ≤ 1 / 31 ∧ ∀ (N : ℕ) [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N), χ₁ ≠ 1 → χ₂ ≠ 1 → ∀ ρ₁ ρ₂ : ℂ,
      DirichletCharacter.LFunction χ₁ ρ₁ = 0 → DirichletCharacter.LFunction χ₂ ρ₂ = 0 →
      1 - c₅ / Real.log (Bt N 0) ≤ ρ₁.re → |ρ₁.im| ≤ c₅ / Real.log (Bt N 0) →
      1 - c₅ / Real.log (Bt N 0) ≤ ρ₂.re → |ρ₂.im| ≤ c₅ / Real.log (Bt N 0) → χ₁ = χ₂ := by p2m_close @P2MRelease.sol_HughesCSP_LeanLabBV_PNTPort_DirichletZF_one_exceptional
