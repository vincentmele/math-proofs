/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246c_sum_chars`, Prove2Me theorem 958d508f-4802-592f-bd86-2c96efa4fbbb
  https://prove2.me/theorems/958d508f-4802-592f-bd86-2c96efa4fbbb
Statement by vincentmele, published 2026-12-28 01:08 UTC.
Proof used: accepted submission 3ab2fb1e-f825-4213-bab1-8a8d3c1493db by vincentmele,
  submitted 2026-12-28 01:14 UTC, accepted 2026-12-28 01:15 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246c_sum_chars.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-28 01:08 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_sum_chars`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246c_sum_chars

namespace LarsenShiftedCarmichael

theorem p246c_sum_chars (T q : ℕ) (hq : Odd q) (hT : ∀ ℓ ∈ q.primeFactors, ¬ ℓ ≡ 1 [MOD 2 ^ T])
    (g : ZMod q) (hg : IsUnit g) (hord : Even (orderOf g)) :
    ∑ χ ∈ chars2T T q, χ g = -1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_sum_chars

end LarsenShiftedCarmichael
