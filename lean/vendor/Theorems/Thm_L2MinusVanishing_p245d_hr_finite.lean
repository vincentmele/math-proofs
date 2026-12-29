/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245d_hr_finite`, Prove2Me theorem 3fa9c2bf-9654-5cd9-84b6-f580df9137c0
  https://prove2.me/theorems/3fa9c2bf-9654-5cd9-84b6-f580df9137c0
Statement by vincentmele, published 2026-12-27 01:30 UTC.
Proof used: accepted submission 0e99b431-9b62-4dfb-b253-1e0ae1cbf8fc by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:57 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245d_hr_finite.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:30 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245d_hr_finite`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245d_hr_finite

namespace L2MinusVanishing

theorem p245d_hr_finite (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b < 128) :
    ∑ p ∈ (Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ a ≤ p), Real.log p / p ≤
      Real.log b - Real.log a + 3 / 5 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245d_hr_finite

end L2MinusVanishing
