/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_3_2_moduli`, Prove2Me theorem 1519f1ab-aad0-54a3-8057-c30be4333fd4
  https://prove2.me/theorems/1519f1ab-aad0-54a3-8057-c30be4333fd4
Statement by vincentmele, published 2026-12-26 22:02 UTC.
Proof used: accepted submission b4acc55b-1180-4ed6-89ad-d9c67e11eef4 by vincentmele,
  submitted 2026-12-29 18:04 UTC, accepted 2026-12-29 18:06 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_3_2_moduli.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 22:02 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_3_2_moduli`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_3_2_moduli

namespace LarsenShiftedCarmichael

theorem lemma_3_2_moduli (t : ℤ) (ht : Odd t) (htE : ¬ InE t) (c : ℤ) (hc4 : c % 4 = 3)
    (hcK : ∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1)
    (hct : ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → jacobiSym t q = 1)
    (ι : ℝ) (hι : 0 < ι) :
    (∃ C : ℝ, 0 < C ∧ ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
      C * y / Real.log y ^ 3 ≤
        ({q : ℕ | q.Prime ∧ (q : ℝ) ≤ y ∧ (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] ∧
          Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ 2 ≤ ((q - 1) / 2).primeFactors.card ∧
          ∀ ℓ ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ)}.ncard : ℝ)) ∧
    ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] →
      jacobiSym t q = 1 ∧ Odd (orderOf (t : ZMod q)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_3_2_moduli

end LarsenShiftedCarmichael
