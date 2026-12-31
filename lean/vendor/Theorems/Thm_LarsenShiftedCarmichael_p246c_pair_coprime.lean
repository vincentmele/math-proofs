/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246c_pair_coprime`, Prove2Me theorem 07214552-dfd8-5a19-aced-f48bc33f6cad
  https://prove2.me/theorems/07214552-dfd8-5a19-aced-f48bc33f6cad
Statement by vincentmele, published 2026-12-28 01:08 UTC.
Proof used: accepted submission 48a63663-fc45-48f0-bc89-9c154fe2e1e9 by vincentmele,
  submitted 2026-12-28 01:38 UTC, accepted 2026-12-28 01:39 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246c_pair_coprime.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-28 01:08 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_coprime`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246c_pair_coprime

namespace LarsenShiftedCarmichael

theorem p246c_pair_coprime (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b ≠ 0) (T n₂ n₃ : ℕ)
    (hn₂ : 2 ^ 100 < n₂) (hbn : (b.natAbs : ℝ) < (n₂ : ℝ) ^ ((1 : ℝ) / 100))
    (hn₃ : (2 * n₂ : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100)) (p₂ p₃ : ℕ)
    (hp₂ : p₂ ∈ P2set a T n₂) (hp₃ : p₃ ∈ P3set a b T n₂ n₃) :
    Nat.Coprime (multModulus a (p₂ * p₃)) (b.natAbs * (p₂ * p₃)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_coprime

end LarsenShiftedCarmichael
