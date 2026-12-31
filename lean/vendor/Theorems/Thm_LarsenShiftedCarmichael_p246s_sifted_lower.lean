/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246s_sifted_lower`, Prove2Me theorem ebe99bba-96e5-5f87-97af-b9536f008a7f
  https://prove2.me/theorems/ebe99bba-96e5-5f87-97af-b9536f008a7f
Statement by vincentmele, published 2026-12-29 23:15 UTC.
Proof used: accepted submission ad2c7128-f7bf-4146-88f8-c4aa9e9e5527 by vincentmele,
  submitted 2026-12-29 23:31 UTC, accepted 2026-12-29 23:32 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246s_sifted_lower.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:15 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_sifted_lower`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246s_sifted_lower

namespace LarsenShiftedCarmichael

theorem p246s_sifted_lower (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 6 → ∃ x₀ : ℝ, ∀ c : ℕ, Nat.Coprime c W → ∀ x : ℝ, x₀ ≤ x →
      c₁ * Real.sqrt η * x / Real.log x ^ ((3 : ℝ) / 2) ≤
        ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p - 1) / 2 → ¬ ℓ ∣ W →
          jacobiSym v ℓ = -1 → x ^ (1 / 2 - η) ≤ (ℓ : ℝ)}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_sifted_lower

end LarsenShiftedCarmichael
