/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.l22_twisted_trivial`, Prove2Me theorem d36ee46c-2249-5faf-af25-2140f7d06aa4
  https://prove2.me/theorems/d36ee46c-2249-5faf-af25-2140f7d06aa4
Statement by vincentmele, published 2026-12-23 05:19 UTC.
Proof used: accepted submission 1398da70-ce41-41bf-abb3-e437ee3b78de by vincentmele,
  submitted 2026-12-23 06:24 UTC, accepted 2026-12-23 06:26 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_l22_twisted_trivial.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 05:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_l22_twisted_trivial`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_l22_twisted_trivial
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem l22_twisted_trivial (hGRH : ABCarmichael.GRHStatement)
    (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u)
    (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) -
        (Y : ℂ) * ∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * (1 + |Δ|)) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_l22_twisted_trivial

end CarmichaelShort
