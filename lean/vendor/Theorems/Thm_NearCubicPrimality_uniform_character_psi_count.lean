/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `NearCubicPrimality.uniform_character_psi_count`, Prove2Me theorem 32cd1166-e673-5ebd-8d39-cf847ad6113c
  https://prove2.me/theorems/32cd1166-e673-5ebd-8d39-cf847ad6113c
Statement by Chengu Wang, published 2026-12-20 07:37 UTC.
Proof used: accepted submission 4667c851-bc0b-4c4a-b986-16369f6885be by Chengu Wang,
  submitted 2026-12-20 07:47 UTC, accepted 2026-12-20 07:48 UTC;
  its module is `vendor/Proofs/Sol_NearCubicPrimality_uniform_character_psi_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-20 07:37 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_NearCubicPrimality_uniform_character_psi_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_NearCubicPrimality_Parameters
import P2MRelease.Close
import Proofs.Sol_NearCubicPrimality_uniform_character_psi_count

open NearCubicPrimality

theorem NearCubicPrimality.uniform_character_psi_count (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (x : ℝ), 2 ≤ x →
      ‖(∑ r ∈ Finset.Icc 0 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt r:ℝ):ℂ) * χ (r:ZMod M)) -
        (if χ = 1 then (x:ℂ) else 0)‖ ≤ C * Real.sqrt x * Real.log x * Real.log ((M:ℝ)*x) := by p2m_close @P2MRelease.sol_NearCubicPrimality_uniform_character_psi_count
