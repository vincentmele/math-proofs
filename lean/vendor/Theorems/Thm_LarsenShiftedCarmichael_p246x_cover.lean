/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246x_cover`, Prove2Me theorem 41b730dd-c1e0-50cc-a87b-32e036529402
  https://prove2.me/theorems/41b730dd-c1e0-50cc-a87b-32e036529402
Statement by vincentmele, published 2026-12-30 00:32 UTC.
Proof used: accepted submission a339737e-6df9-4e91-b6cc-4cf7020bc612 by vincentmele,
  submitted 2026-12-30 00:38 UTC, accepted 2026-12-30 00:40 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246x_cover.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:32 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_cover`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246x_cover

namespace LarsenShiftedCarmichael

open Classical in
theorem p246x_cover (z : ℝ) (hz : 1 < z) (K B : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k ∧ Even k ∧ ∀ p : ℕ, p.Prime → p ∣ k / 2 → z < p)
    (Bb : ℝ) (hB : ∀ b ∈ B, 0 < b ∧ (b : ℝ) < Bb) (x R η : ℝ) (hx : 0 ≤ x)
    (hKx : ∀ k ∈ K, (k : ℝ) ≤ x) (hR : 0 < R) (hη : 0 < η) :
    ((K.filter fun k => ∃ S ⊆ Finset.range k, R * (S.card : ℝ) ≤ k ∧
        η * (B.card : ℝ) ≤ ((B.filter fun b => b % k ∈ S).card : ℝ)).card : ℝ) *
        (η ^ 2 * (B.card : ℝ) ^ 2 * R) ≤
      x * ((K.card : ℝ) * B.card + Bb ^ (Real.log 2 / Real.log z) * (B.card : ℝ) ^ 2) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_cover

end LarsenShiftedCarmichael
