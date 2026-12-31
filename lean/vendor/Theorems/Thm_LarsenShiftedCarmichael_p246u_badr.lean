/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_badr`, Prove2Me theorem c56d8c81-eab4-5b43-ae7c-66c71780379d
  https://prove2.me/theorems/c56d8c81-eab4-5b43-ae7c-66c71780379d
Statement by vincentmele, published 2026-12-30 02:16 UTC.
Proof used: accepted submission b19cf063-9eb3-47ad-ac16-33dbc457126b by vincentmele,
  submitted 2026-12-30 02:50 UTC, accepted 2026-12-30 02:53 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_badr.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:16 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_badr`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_badr

namespace LarsenShiftedCarmichael

open Classical in
theorem p246u_badr (a : ℤ) (ha : a = 1 ∨ a = -1) (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ d r : ℕ, 0 < d → 1 ≤ r → (r : ℝ) ≤ x ^ (ι / 2) →
      (((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
          ¬ (k / 2).Prime ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
          ∃ ℓ ∈ k.primeFactors, ℓ ≠ 2 ∧ r ∣ ℓ - 1).card : ℝ) ≤
        C * (∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) * x /
          (Nat.totient r * Real.log x ^ 2) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_badr

end LarsenShiftedCarmichael
