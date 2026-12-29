/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `NearCubicPrimality.uniform_character_theta_count`, Prove2Me theorem fbb945c5-ae43-5afa-a6e0-cd20c846f16a
  https://prove2.me/theorems/fbb945c5-ae43-5afa-a6e0-cd20c846f16a
Statement by Chengu Wang, published 2026-12-20 07:37 UTC.
Proof used: accepted submission fda0df16-e28b-4d00-a0a4-6cbd008d44c6 by Chengu Wang,
  submitted 2026-12-20 07:43 UTC, accepted 2026-12-20 07:48 UTC;
  its module is `vendor/Proofs/Sol_NearCubicPrimality_uniform_character_theta_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-20 07:37 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_NearCubicPrimality_uniform_character_theta_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_NearCubicPrimality_Parameters
import P2MRelease.Close
import Proofs.Sol_NearCubicPrimality_uniform_character_theta_count

open NearCubicPrimality

theorem NearCubicPrimality.uniform_character_theta_count (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (x : ℝ), 2 ≤ x →
      ‖(∑ r ∈ Finset.Icc 0 ⌊x⌋₊, if Nat.Prime r then ((Real.log r:ℝ):ℂ) * χ (r:ZMod M) else 0) -
        (if χ = 1 then (x:ℂ) else 0)‖ ≤ C * Real.sqrt x * Real.log x * Real.log ((M:ℝ)*x) := by p2m_close @P2MRelease.sol_NearCubicPrimality_uniform_character_theta_count
