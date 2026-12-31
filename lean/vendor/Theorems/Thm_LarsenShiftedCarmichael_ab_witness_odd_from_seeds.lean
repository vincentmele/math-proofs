/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.ab_witness_odd_from_seeds`, Prove2Me theorem 9cd379f8-f992-5777-9c1f-bc074c63b518
  https://prove2.me/theorems/9cd379f8-f992-5777-9c1f-bc074c63b518
Statement by vincentmele, published 2026-12-31 02:14 UTC.
Proof used: accepted submission 6271ec8d-c029-4497-aadb-335367bb6252 by vincentmele,
  submitted 2026-12-31 02:41 UTC, accepted 2026-12-31 02:43 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_ab_witness_odd_from_seeds.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:14 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_witness_odd_from_seeds`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_ab_witness_odd_from_seeds

namespace LarsenShiftedCarmichael

theorem ab_witness_odd_from_seeds (hS : SeedProperty (1 / 108)) (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (m : ℕ) (hm : 0 < m) (r : ℤ) (M : ℕ) (hW : ABOddOrderWitness a b r m M) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n (2 * b).natAbs ∧
          (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_witness_odd_from_seeds

end LarsenShiftedCarmichael
