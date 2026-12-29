/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245k_smooth_sum`, Prove2Me theorem 10000e4b-f180-50e2-9097-bc59e889a79c
  https://prove2.me/theorems/10000e4b-f180-50e2-9097-bc59e889a79c
Statement by vincentmele, published 2026-12-27 03:07 UTC.
Proof used: accepted submission 1e602cb3-976b-4d70-980e-328f3e7cd226 by vincentmele,
  submitted 2026-12-27 03:19 UTC, accepted 2026-12-27 03:20 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245k_smooth_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:07 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245k_smooth_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245k_smooth_sum

namespace L2MinusVanishing

open Classical in
theorem p245k_smooth_sum (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ∈ T), (1 : ℝ) / n ≤
      ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245k_smooth_sum

end L2MinusVanishing
