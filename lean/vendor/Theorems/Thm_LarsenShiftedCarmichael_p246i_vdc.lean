/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_vdc`, Prove2Me theorem 0cafc22d-ada3-5725-9baf-069a57ec5059
  https://prove2.me/theorems/0cafc22d-ada3-5725-9baf-069a57ec5059
Statement by vincentmele, published 2026-12-30 09:07 UTC.
Proof used: accepted submission a2645445-f51b-495e-9dab-ed4f9c1eeba7 by vincentmele,
  submitted 2026-12-30 09:40 UTC, accepted 2026-12-30 09:42 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_vdc.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 09:07 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_vdc`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_vdc

namespace LarsenShiftedCarmichael

theorem p246i_vdc (n : ℕ) (hn : 1 ≤ n) (lam a b t₁ T : ℝ) (ht₁ : 1 ≤ t₁) (hT : t₁ ≤ T) (h h' : ℝ → ℂ)
    (hd : ∀ t ∈ Set.Icc t₁ T, HasDerivAt h (h' t) t) (hc : ContinuousOn h' (Set.Icc t₁ T))
    (ha : ∀ t ∈ Set.Icc t₁ T, ‖h t‖ ≤ a * t ^ (-(1 / 2 : ℝ)))
    (hb : ∀ t ∈ Set.Icc t₁ T, ‖h' t‖ ≤ b * t ^ (-(3 / 2 : ℝ))) :
    ‖∫ t in t₁..T, Complex.exp ((((lam * t - (n : ℝ) * (t * Real.log t - t)) : ℝ) : ℂ) * Complex.I) * h t‖ ≤
      1000 * (a + b) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_vdc

end LarsenShiftedCarmichael
