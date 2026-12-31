/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246c_pair_data`, Prove2Me theorem 3377e8b2-394d-53c2-8439-5eabb62dcd06
  https://prove2.me/theorems/3377e8b2-394d-53c2-8439-5eabb62dcd06
Statement by vincentmele, published 2026-12-28 01:09 UTC.
Proof used: accepted submission ed51e525-d4dd-4da4-91ac-6316ed7660e1 by vincentmele,
  submitted 2026-12-28 01:28 UTC, accepted 2026-12-28 01:31 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246c_pair_data.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-28 01:09 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_data`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246c_pair_data

namespace LarsenShiftedCarmichael

theorem p246c_pair_data (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b ≠ 0) (T n₂ n₃ : ℕ)
    (hn₂ : 2 ^ 100 < n₂) (hbn : (b.natAbs : ℝ) < (n₂ : ℝ) ^ ((1 : ℝ) / 100))
    (hn₃ : (2 * n₂ : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100)) (p₂ p₃ : ℕ)
    (hp₂ : p₂ ∈ P2set a T n₂) (hp₃ : p₃ ∈ P3set a b T n₂ n₃) :
    p₂.Prime ∧ p₃.Prime ∧ p₂ < p₃ ∧ 3 ≤ p₂ ∧ b.natAbs < p₂ ∧
      (p₂ : ℤ) = 2 * (halfShift a p₂ : ℤ) + a ∧ (p₃ : ℤ) = 2 * (halfShift a p₃ : ℤ) + a ∧
      Odd (halfShift a p₂) ∧ Odd (halfShift a p₃) ∧ halfShift a p₂ < p₃ ∧
      (∀ ℓ ∈ (halfShift a p₂).primeFactors, b.natAbs < ℓ) ∧ (∀ ℓ ∈ (halfShift a p₃).primeFactors, p₂ < ℓ) ∧
      Nat.Coprime (halfShift a p₂) p₂ ∧ Nat.Coprime (halfShift a p₃) p₃ := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_data

end LarsenShiftedCarmichael
