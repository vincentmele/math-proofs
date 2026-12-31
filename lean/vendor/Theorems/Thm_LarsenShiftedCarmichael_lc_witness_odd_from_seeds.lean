/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lc_witness_odd_from_seeds`, Prove2Me theorem 61440cb6-606c-57c3-a108-d6f74749563c
  https://prove2.me/theorems/61440cb6-606c-57c3-a108-d6f74749563c
Statement by vincentmele, published 2026-12-30 18:58 UTC.
Proof used: accepted submission e7fc6ad4-6441-4d59-b07f-daddf75e9663 by vincentmele,
  submitted 2026-12-30 19:31 UTC, accepted 2026-12-30 19:33 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lc_witness_odd_from_seeds.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:58 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lc_witness_odd_from_seeds`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lc_witness_odd_from_seeds

namespace LarsenShiftedCarmichael

theorem lc_witness_odd_from_seeds (hS : SeedProperty (1 / 108)) (m : ℕ) (hm : 0 < m) (r : ℤ) (M : ℕ)
    (hW : LCOddOrderWitness r m M) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧
          (n : ℝ) ≤ x}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lc_witness_odd_from_seeds

end LarsenShiftedCarmichael
