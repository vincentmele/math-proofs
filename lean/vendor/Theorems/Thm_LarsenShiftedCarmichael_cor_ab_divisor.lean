/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.cor_ab_divisor`, Prove2Me theorem 0b2296a9-550f-5d69-813d-62de91f3ed55
  https://prove2.me/theorems/0b2296a9-550f-5d69-813d-62de91f3ed55
Statement by vincentmele, published 2026-12-31 02:23 UTC.
Proof used: accepted submission 0c1b55d7-8275-4944-b83b-05bdf5c815b4 by vincentmele,
  submitted 2026-12-31 03:00 UTC, accepted 2026-12-31 03:10 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_cor_ab_divisor.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_ab_divisor`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_cor_ab_divisor

namespace LarsenShiftedCarmichael

theorem cor_ab_divisor (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (d : ℕ) (hd : 0 < d) :
    (Odd d ∧ Squarefree d ∧ Int.gcd b d = 1 ∧ Nat.Coprime d (lambdaA a d) ∧ Int.gcd b (lambdaA a d) = 1) ↔
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b 0 d x : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_ab_divisor

end LarsenShiftedCarmichael
