/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245h_rankin_ratio`, Prove2Me theorem 8fe83b05-b005-5481-8d22-540fc5f3c1ce
  https://prove2.me/theorems/8fe83b05-b005-5481-8d22-540fc5f3c1ce
Statement by vincentmele, published 2026-12-27 03:06 UTC.
Proof used: accepted submission 710e1d8d-e3dd-41e2-9146-fe8cb1522a33 by vincentmele,
  submitted 2026-12-27 03:16 UTC, accepted 2026-12-27 03:17 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245h_rankin_ratio.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245h_rankin_ratio`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245h_rankin_ratio

namespace L2MinusVanishing

theorem p245h_rankin_ratio (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (v σ : ℝ) (hv : ∀ p ∈ s, (p : ℝ) ≤ v)
    (hσ0 : 0 < σ) (hσv : σ * Real.log v ≤ 1) (hσ5 : σ * Real.log 5 ≤ 1 / 10) :
    ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹ ≤
      Real.exp (4 * σ * ∑ p ∈ s, Real.log p / p) * ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245h_rankin_ratio

end L2MinusVanishing
