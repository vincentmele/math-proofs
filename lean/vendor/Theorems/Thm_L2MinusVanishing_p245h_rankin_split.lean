/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245h_rankin_split`, Prove2Me theorem cc7e0a00-7998-57b1-bc02-b76f4124bc12
  https://prove2.me/theorems/cc7e0a00-7998-57b1-bc02-b76f4124bc12
Statement by vincentmele, published 2026-12-27 03:06 UTC.
Proof used: accepted submission 42c50093-468d-49f4-8743-c6a235ac68ee by vincentmele,
  submitted 2026-12-27 03:19 UTC, accepted 2026-12-27 03:20 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245h_rankin_split.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245h_rankin_split`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245h_rankin_split

namespace L2MinusVanishing

theorem p245h_rankin_split (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (σ y : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hy : 0 < y) :
    (∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ ≤
      ∑ m ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun m : ℕ => m.primeFactors ⊆ s), (1 : ℝ) / m +
        y ^ (-σ) * ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹) ∧
    ∀ N : ℕ, ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => m.primeFactors ⊆ s ∧ y < (m : ℝ)), (1 : ℝ) / m ≤
      y ^ (-σ) * ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹ := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245h_rankin_split

end L2MinusVanishing
