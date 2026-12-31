/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lc_witness`, Prove2Me theorem d2771023-ae18-5fe6-8b2e-0d8adbbe4625
  https://prove2.me/theorems/d2771023-ae18-5fe6-8b2e-0d8adbbe4625
Statement by vincentmele, published 2026-12-30 18:57 UTC.
Proof used: accepted submission aeb2e647-dbb7-480c-a47b-fb39f147d6b0 by vincentmele,
  submitted 2026-12-30 19:33 UTC, accepted 2026-12-30 19:34 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lc_witness.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lc_witness`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lc_witness

namespace LarsenShiftedCarmichael

theorem lc_witness (m : ℕ) (hm : 0 < m) (r : ℤ) (M : ℕ) :
    (LCOddOrderWitness r m M →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧
            (n : ℝ) ≤ x}.ncard : ℝ)) ∧
    (LCSquareWitness r m M →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧
            (n : ℝ) ≤ x}.ncard : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lc_witness

end LarsenShiftedCarmichael
