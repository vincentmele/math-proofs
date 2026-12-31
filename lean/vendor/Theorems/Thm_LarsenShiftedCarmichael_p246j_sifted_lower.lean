/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246j_sifted_lower`, Prove2Me theorem 4546de97-1afa-5bb9-87d1-d4f0094290d6
  https://prove2.me/theorems/4546de97-1afa-5bb9-87d1-d4f0094290d6
Statement by vincentmele, published 2026-12-30 18:04 UTC.
Proof used: accepted submission f4d5e8b0-62bc-48f3-abf6-36d6e2ffb3f3 by vincentmele,
  submitted 2026-12-30 18:14 UTC, accepted 2026-12-30 18:16 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246j_sifted_lower.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_sifted_lower`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246j_sifted_lower

namespace LarsenShiftedCarmichael

theorem p246j_sifted_lower (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 6 → ∃ x₀ : ℝ, ∀ c : ℕ, Nat.Coprime c W → ∀ x : ℝ, x₀ ≤ x →
      c₁ * Real.sqrt η * x / Real.log x ^ ((3 : ℝ) / 2) ≤
        ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → ¬ ℓ ∣ W →
          jacobiSym v ℓ = -1 → x ^ (1 / 2 - η) ≤ (ℓ : ℝ)}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_sifted_lower

end LarsenShiftedCarmichael
