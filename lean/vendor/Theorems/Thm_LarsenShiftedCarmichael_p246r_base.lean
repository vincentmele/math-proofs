/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_base`, Prove2Me theorem a1f1df83-98b7-5d9e-94f0-3771a93b4c02
  https://prove2.me/theorems/a1f1df83-98b7-5d9e-94f0-3771a93b4c02
Statement by vincentmele, published 2026-12-30 00:50 UTC.
Proof used: accepted submission 39bae5f3-762e-46f8-ac53-cf8c80a36ecd by vincentmele,
  submitted 2026-12-30 01:04 UTC, accepted 2026-12-30 01:07 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_base.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_base`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_base

namespace LarsenShiftedCarmichael

theorem p246r_base (t : ℤ) (ht : Odd t) (htE : ¬ InE t) (c : ℤ) (hc4 : c % 4 = 3)
    (hcK : ∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1)
    (hct : ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → jacobiSym t q = 1)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∃ (ℓ : ℕ) (Q₀ : Finset ℕ), 2 ≤ ℓ ∧ ℓ ≤ 6 ∧
      C * y / Real.log y ^ 3 ≤ (Q₀.card : ℝ) ∧
      ∀ q ∈ Q₀, q.Prime ∧ y / Real.log y ^ 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧
        (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] ∧ Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧
        ((q - 1) / 2).primeFactors.card = ℓ ∧
        ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_base

end LarsenShiftedCarmichael
