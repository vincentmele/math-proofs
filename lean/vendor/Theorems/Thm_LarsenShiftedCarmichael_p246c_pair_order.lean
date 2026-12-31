/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246c_pair_order`, Prove2Me theorem 877b7f7f-ffb8-58a9-a752-222db167521e
  https://prove2.me/theorems/877b7f7f-ffb8-58a9-a752-222db167521e
Statement by vincentmele, published 2026-12-28 01:09 UTC.
Proof used: accepted submission 8c2691e9-3523-402f-9ea3-1e50843a62c8 by vincentmele,
  submitted 2026-12-28 01:42 UTC, accepted 2026-12-28 01:43 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246c_pair_order.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-28 01:09 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_order`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246c_pair_order

namespace LarsenShiftedCarmichael

theorem p246c_pair_order (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b ≠ 0) (T n₂ n₃ : ℕ)
    (hn₂ : 2 ^ 100 < n₂) (hbn : (b.natAbs : ℝ) < (n₂ : ℝ) ^ ((1 : ℝ) / 100))
    (hn₃ : (2 * n₂ : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100)) (p₂ p₃ : ℕ)
    (hp₂ : p₂ ∈ P2set a T n₂) (hp₃ : p₃ ∈ P3set a b T n₂ n₃)
    (hord : Odd (orderOf (((a * b : ℤ) : ZMod (halfShift a p₃))⁻¹ * (p₂ : ZMod (halfShift a p₃))))) :
    Odd (orderOf ((b : ZMod (multModulus a (p₂ * p₃))) *
      ((p₂ * p₃ : ℕ) : ZMod (multModulus a (p₂ * p₃)))⁻¹)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_order

end LarsenShiftedCarmichael
