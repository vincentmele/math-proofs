/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_9_9_from_prop1`, Prove2Me theorem 03bd68cd-6833-5e3d-8275-e97af9f3b863
  https://prove2.me/theorems/03bd68cd-6833-5e3d-8275-e97af9f3b863
Statement by vincentmele, published 2026-12-29 18:28 UTC.
Proof used: accepted submission c4ff33dc-24f1-4f20-8189-1a9dc30b5ff5 by vincentmele,
  submitted 2026-12-29 20:11 UTC, accepted 2026-12-29 20:13 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_9_9_from_prop1.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_9_from_prop1`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_9_9_from_prop1

namespace LarsenShiftedCarmichael

theorem lemma_9_9_from_prop1 (m : ℕ) (hm : 0 < m) (r : ℤ) (M : ℕ) :
    (Prop1Holds (1 / 108) → OddOrderWitness r m M →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ)) ∧
    (Prop1HoldsAllL0 (1 / 108) → SquareWitness r m M →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_9_from_prop1

end LarsenShiftedCarmichael
