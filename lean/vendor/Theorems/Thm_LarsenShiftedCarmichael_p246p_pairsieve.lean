/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246p_pairsieve`, Prove2Me theorem bf5a002d-70ed-51dd-bdb9-2d31a35b891d
  https://prove2.me/theorems/bf5a002d-70ed-51dd-bdb9-2d31a35b891d
Statement by vincentmele, published 2026-12-29 18:24 UTC.
Proof used: accepted submission 5343f239-6914-45c8-a3eb-a97dd090e471 by vincentmele,
  submitted 2026-12-29 18:30 UTC, accepted 2026-12-29 18:32 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246p_pairsieve.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_pairsieve`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246p_pairsieve

namespace LarsenShiftedCarmichael

theorem p246p_pairsieve :
    ∃ B : ℝ, 0 < B ∧ ∀ (h M : ℕ) (a r : ℤ) (K₁ K₂ : ℕ) (z : ℝ),
      0 < h → 0 < M → (a = 1 ∨ a = -1) → K₁ ≤ K₂ →
      3 ≤ ((K₂ : ℝ) - K₁) / M → 2 ≤ z → z ≤ ((K₂ : ℝ) - K₁) / M →
      ({x : ℕ | K₁ ≤ x ∧ x < K₂ ∧ (x : ℤ) ≡ r [ZMOD M] ∧
          ∀ q : ℕ, q.Prime → (q : ℝ) < z → q ∉ (2 * h * M).primeFactors →
            ¬ (q : ℤ) ∣ (x : ℤ) * (h * x + a)}.ncard : ℝ) ≤
        B * (((K₂ : ℝ) - K₁) / M) *
          ∏ q ∈ (Finset.range ⌈z⌉₊).filter
              (fun q : ℕ => q.Prime ∧ (q : ℝ) < z ∧ q ∉ (2 * h * M).primeFactors),
            (1 - 2 / (q : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_pairsieve

end LarsenShiftedCarmichael
