/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_ncsmall`, Prove2Me theorem 82c8776c-6e74-50be-b349-52828d80ab82
  https://prove2.me/theorems/82c8776c-6e74-50be-b349-52828d80ab82
Statement by vincentmele, published 2026-12-30 04:11 UTC.
Proof used: accepted submission c812c513-3401-40a2-9f46-81aa39a065ac by vincentmele,
  submitted 2026-12-30 04:27 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_ncsmall.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:11 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_ncsmall`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_ncsmall

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_ncsmall (ι c C : ℝ) (hι : 0 < ι) (hc : 0 < c) :
    ∀ ε > 0, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ P K : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x ^ C) → x ^ c ≤ (P.card : ℝ) →
      (∀ k ∈ K, 0 < k ∧ (k : ℝ) ≤ x ∧ Even k ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → x ^ ι < ℓ) →
      ((K.filter fun k => ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ (r : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 ∧
          ∃ χ : DirichletCharacter ℂ k, χ ≠ 1 ∧ χ ^ r = 1 ∧ ∃ z : ℂ,
            Real.log x * ((P.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ) < P.card).card : ℝ) ≤
        ε * x / Real.log x ^ 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_ncsmall

end LarsenShiftedCarmichael
