/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ACarmichael.correction_selection`, Prove2Me theorem e3ec2f8a-6273-5ca2-8443-9ac3a44750f0
  https://prove2.me/theorems/e3ec2f8a-6273-5ca2-8443-9ac3a44750f0
Statement by vincentmele, published 2026-12-22 15:43 UTC.
Proof used: accepted submission fdb8d09e-7bf7-416b-874e-613194410545 by vincentmele,
  submitted 2026-12-22 16:01 UTC, accepted 2026-12-22 16:02 UTC;
  its module is `vendor/Proofs/Sol_ACarmichael_correction_selection.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 15:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ACarmichael_correction_selection`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_correction_selection
open Real Filter
open scoped Topology

namespace ACarmichael

theorem correction_selection (A : Finset ℕ) (hA : 0 < A.card) (𝒳 : Finset (ℕ → ℂ)) (s : ℤ)
    (c : ℝ) (k : ℕ)
    (hc : ∀ f ∈ 𝒳, ∑ q ∈ A, ‖(1 + f q) / 2‖ ^ 2 ≤ c * A.card)
    (hk : 8 * (𝒳.card : ℝ) * Real.sqrt c ^ k + 2 * (k : ℝ) ^ 2 / A.card < 1) :
    ∃ Q : Finset ℕ, Q ⊆ A ∧ Q.card = k ∧
      (∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → (q : ℤ) ≠ q' + s) ∧
      ∑ f ∈ 𝒳, ∏ q ∈ Q, ‖(1 + f q) / 2‖ < 1 / 8 := by
  p2m_close @P2MRelease.sol_ACarmichael_correction_selection

end ACarmichael
