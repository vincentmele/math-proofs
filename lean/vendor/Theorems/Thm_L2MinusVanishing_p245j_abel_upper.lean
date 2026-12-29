/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245j_abel_upper`, Prove2Me theorem b7c50742-a7bd-591d-bbac-a6e9784d6a4f
  https://prove2.me/theorems/b7c50742-a7bd-591d-bbac-a6e9784d6a4f
Statement by vincentmele, published 2026-12-27 03:06 UTC.
Proof used: accepted submission 622f55d9-fb10-409f-a89b-17458e48d326 by vincentmele,
  submitted 2026-12-27 03:15 UTC, accepted 2026-12-27 03:17 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245j_abel_upper.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_abel_upper`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245j_abel_upper

namespace L2MinusVanishing

theorem p245j_abel_upper (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (K a v : ℝ) (hK : 0 ≤ K) (ha : 3 ≤ a)
    (hav : a ≤ v)
    (hcF : ∀ t : ℝ, a ≤ t → t ≤ v → ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k ≤ K * t / Real.log t) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊v⌋₊, c k / (k : ℝ) ≤
      K / Real.log v + K * (Real.log (Real.log v) - Real.log (Real.log a)) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_abel_upper

end L2MinusVanishing
