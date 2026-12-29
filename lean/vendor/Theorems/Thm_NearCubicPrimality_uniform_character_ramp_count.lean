/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `NearCubicPrimality.uniform_character_ramp_count`, Prove2Me theorem bb20b93d-e13d-56e1-891d-b172028fd26b
  https://prove2.me/theorems/bb20b93d-e13d-56e1-891d-b172028fd26b
Statement by Chengu Wang, published 2026-12-20 07:40 UTC.
Proof used: accepted submission c1fbad35-ecf2-4d76-863e-23c150ac1063 by Chengu Wang,
  submitted 2026-12-20 07:43 UTC, accepted 2026-12-20 07:47 UTC;
  its module is `vendor/Proofs/Sol_NearCubicPrimality_uniform_character_ramp_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-20 07:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_NearCubicPrimality_uniform_character_ramp_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_NearCubicPrimality_Parameters
import P2MRelease.Close
import Proofs.Sol_NearCubicPrimality_uniform_character_ramp_count

theorem NearCubicPrimality.uniform_character_ramp_count (hGRH : NearCubicPrimality.DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (J : ℕ) (y : ℝ), 1 < y →
      let ramp (z : ℝ) : ℂ := ∑ n ∈ Finset.range (⌊z⌋₊+1),
        ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*χ (n:ZMod q)*((max (z/(n:ℝ)-1) 0:ℝ):ℂ)
      ‖ramp ((1+((2:ℝ)^J)⁻¹)*y) - ((1+((2:ℝ)^J)⁻¹:ℝ):ℂ)*ramp y‖ ≤
        C*((2:ℝ)^J)⁻¹*Real.sqrt y*((J:ℝ)+1)*(Real.log (56*q)+((J:ℝ)+1)) := by p2m_close @P2MRelease.sol_NearCubicPrimality_uniform_character_ramp_count
