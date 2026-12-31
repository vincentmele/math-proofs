/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246x_lemma14`, Prove2Me theorem 9e5ce060-4afa-5583-9456-47b0f1aedbc6
  https://prove2.me/theorems/9e5ce060-4afa-5583-9456-47b0f1aedbc6
Statement by vincentmele, published 2026-12-30 00:31 UTC.
Proof used: accepted submission 135d574b-c455-41e3-8389-08f89481c883 by vincentmele,
  submitted 2026-12-30 00:35 UTC, accepted 2026-12-30 00:37 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246x_lemma14.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_lemma14`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246x_lemma14

namespace LarsenShiftedCarmichael

open Classical in
theorem p246x_lemma14 (z : ℝ) (hz : 1 < z) (K B : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k ∧ Even k ∧ ∀ p : ℕ, p.Prime → p ∣ k / 2 → z < p)
    (Bb : ℝ) (hB : ∀ b ∈ B, 0 < b ∧ (b : ℝ) < Bb) :
    ∑ k ∈ K, ∑ a ∈ Finset.range k, (((B.filter fun b => b % k = a).card : ℕ) : ℝ) ^ 2 ≤
      (K.card : ℝ) * B.card + Bb ^ (Real.log 2 / Real.log z) * (B.card : ℝ) ^ 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_lemma14

end LarsenShiftedCarmichael
