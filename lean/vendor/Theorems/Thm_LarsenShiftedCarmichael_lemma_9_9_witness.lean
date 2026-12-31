/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_9_9_witness`, Prove2Me theorem b9b2cbc4-c7f9-57e3-b5e6-ef612d3a1722
  https://prove2.me/theorems/b9b2cbc4-c7f9-57e3-b5e6-ef612d3a1722
Statement by vincentmele, published 2026-12-29 18:28 UTC.
Proof used: accepted submission b7fed4f1-14ac-49bb-9553-464e62822738 by vincentmele,
  submitted 2026-12-30 05:52 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_9_9_witness.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_9_witness`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_9_9_witness

namespace LarsenShiftedCarmichael

theorem lemma_9_9_witness (m : ℕ) (hm : 0 < m) (r : ℤ) (M : ℕ) :
    (OddOrderWitness r m M →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ)) ∧
    (SquareWitness r m M →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_9_witness

end LarsenShiftedCarmichael
