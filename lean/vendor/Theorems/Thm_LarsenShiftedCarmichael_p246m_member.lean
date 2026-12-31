/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246m_member`, Prove2Me theorem 631e5019-794c-5963-96af-6746dcfc90f9
  https://prove2.me/theorems/631e5019-794c-5963-96af-6746dcfc90f9
Statement by vincentmele, published 2026-12-29 17:45 UTC.
Proof used: accepted submission f77e83b5-1a4e-4054-add7-eb0fbb338226 by vincentmele,
  submitted 2026-12-29 17:52 UTC, accepted 2026-12-29 17:53 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246m_member.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:45 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_member`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246m_member

namespace LarsenShiftedCarmichael

theorem p246m_member (K : ℕ) (c : ℤ) (hc4 : c % 4 = 3) (y ι : ℝ) (p k : ℕ) (hp : p.Prime)
    (hk1 : 1 < k) (hpk : ¬ p ∣ k) (hsq : Squarefree k) (hpr : (2 * p * k + 1).Prime)
    (hcong : ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)])
    (hy : ((2 * p * k + 1 : ℕ) : ℝ) ≤ y) (hpW : y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ))
    (hkW : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k → y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ)) :
    (2 * p * k + 1).Prime ∧ ((2 * p * k + 1 : ℕ) : ℝ) ≤ y ∧
      ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)] ∧
      Odd ((2 * p * k + 1 - 1) / 2) ∧ Squarefree ((2 * p * k + 1 - 1) / 2) ∧
      2 ≤ ((2 * p * k + 1 - 1) / 2).primeFactors.card ∧
      ∀ ℓ ∈ ((2 * p * k + 1 - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_member

end LarsenShiftedCarmichael
