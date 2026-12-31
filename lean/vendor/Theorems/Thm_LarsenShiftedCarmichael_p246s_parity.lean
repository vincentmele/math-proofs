/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246s_parity`, Prove2Me theorem 8646dead-a56f-54f8-82da-180b616c11a7
  https://prove2.me/theorems/8646dead-a56f-54f8-82da-180b616c11a7
Statement by vincentmele, published 2026-12-29 23:12 UTC.
Proof used: accepted submission fac6f40f-0ca1-4b69-85f1-1e5d03458303 by vincentmele,
  submitted 2026-12-29 23:20 UTC, accepted 2026-12-29 23:21 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246s_parity.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:12 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_parity`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246s_parity

namespace LarsenShiftedCarmichael

theorem p246s_parity (v : ℤ) (W c : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) (hc4 : c % 4 = 3)
    (hcW : Nat.Coprime ((c - 1) / 2) (W / 2)) (hJ : jacobiSym v ((c - 1) / 2) = 1)
    (z : ℝ) (p : ℕ) (hp : p.Prime) (hpc : p ≡ c [MOD W]) (hz : (((p - 1) / 2 : ℕ) : ℝ) < z ^ 3)
    (hsift : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p - 1) / 2 → ¬ ℓ ∣ W → jacobiSym v ℓ = -1 → z ≤ (ℓ : ℝ)) :
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p - 1) / 2 → jacobiSym v ℓ = 1) ∨
    (∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ^ 2 ∣ (p - 1) / 2) ∨
    (∃ s ℓ₁ ℓ₂ : ℕ, (∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1) ∧ ℓ₁.Prime ∧ ℓ₂.Prime ∧
      z ≤ (ℓ₁ : ℝ) ∧ ℓ₁ < ℓ₂ ∧ (p - 1) / 2 = s * ℓ₁ * ℓ₂) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_parity

end LarsenShiftedCarmichael
