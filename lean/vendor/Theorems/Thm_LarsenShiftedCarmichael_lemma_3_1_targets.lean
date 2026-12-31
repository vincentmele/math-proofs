/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_3_1_targets`, Prove2Me theorem bb6032b7-6249-59e6-a6a7-d3c273d3f722
  https://prove2.me/theorems/bb6032b7-6249-59e6-a6a7-d3c273d3f722
Statement by vincentmele, published 2026-12-26 21:59 UTC.
Proof used: accepted submission 19e51f94-cad9-4ce4-bff1-125315baf70e by vincentmele,
  submitted 2026-12-28 01:16 UTC, accepted 2026-12-28 01:17 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_3_1_targets.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:59 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_3_1_targets`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_3_1_targets

namespace LarsenShiftedCarmichael

theorem lemma_3_1_targets (t : ℤ) (ht : Odd t) :
    (∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ (q : ℤ) ∣ t →
      (Odd (orderOf (t : ZMod q)) ↔ jacobiSym t q = 1) ∧
      jacobiSym t q =
        Int.sign t * ∏ ℓ ∈ (sqf t).primeFactors, (-1 : ℤ) ^ ((ℓ - 1) / 2) * jacobiSym q ℓ ∧
      (q % 3 = 2 →
        (InE t → jacobiSym t q = -1) ∧ ((∃ s : ℤ, t = s ^ 2 ∨ t = 3 * s ^ 2) → jacobiSym t q = 1))) ∧
    (¬ InE t → ∃ c : ℤ, c % 4 = 3 ∧
      (∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1) ∧
      ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → jacobiSym t q = 1) ∧
    (InE t → ∀ q : ℕ, q.Prime → q % 4 = 3 → q % 3 = 2 → ¬ (q : ℤ) ∣ t →
      ¬ Odd (orderOf (t : ZMod q))) ∧
    (¬ InE t → ∃ c : ℤ, c % 4 = 3 ∧
      (∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1) ∧
      ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → Odd (orderOf (t : ZMod q))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_3_1_targets

end LarsenShiftedCarmichael
