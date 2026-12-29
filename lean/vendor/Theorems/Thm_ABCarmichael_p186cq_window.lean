/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cq_window`, Prove2Me theorem 33884a50-dff5-5f38-96b5-e706bf76a760
  https://prove2.me/theorems/33884a50-dff5-5f38-96b5-e706bf76a760
Statement by vincentmele, published 2026-12-23 05:15 UTC.
Proof used: accepted submission 16b092d5-d04c-492f-94f8-d7ba1f66ad02 by vincentmele,
  submitted 2026-12-23 05:18 UTC, accepted 2026-12-23 05:19 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cq_window.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 05:15 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cq_window`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cq_window
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cq_window  (C : ℝ) (hC : 0 ≤ C) {M : ℕ} [NeZero M] (ξ : DirichletCharacter ℂ M)
    (hdy : ∀ x : ℝ, 4 ≤ x →
      ‖∑ r ∈ (Finset.range (⌊x⌋₊ + 1)).filter
          (fun r : ℕ => Nat.Prime r ∧ x / 2 < (r : ℝ) ∧ (r : ℝ) ≤ x), ξ (r : ZMod M) -
        (if ξ = 1 then ((∫ v in x / 2..x, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt x * Real.log ((M : ℝ) * x))
    (X : ℝ) (hX : 10 ≤ X) :
    ‖∑ q ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X), ξ (q : ZMod M) -
        (if ξ = 1 then ((∫ v in 0.55 * X..0.95 * X, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
      (40 + 8 * C) * Real.sqrt X * Real.log ((M : ℝ) * X) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cq_window

end ABCarmichael
