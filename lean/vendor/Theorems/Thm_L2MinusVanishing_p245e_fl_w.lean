/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_fl_w`, Prove2Me theorem 247c7867-7d33-59be-955c-cd574b75e91f
  https://prove2.me/theorems/247c7867-7d33-59be-955c-cd574b75e91f
Statement by vincentmele, published 2026-12-27 01:42 UTC.
Proof used: accepted submission 4b6b18e4-7dfb-4b9e-bcab-9929bc1d7ac6 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_fl_w.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_w`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_fl_w

namespace L2MinusVanishing

theorem p245e_fl_w (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) :
    ∃ (K : ℕ → ℝ) (κ₁ cW : ℝ), 0 ≤ κ₁ ∧ 0 < cW ∧ ∀ ω : ℕ → ℝ, Omega1 ω A₁ → Omega2 ω κ A₂ →
      (∀ (b : ℕ) (z' z : ℝ), 2 ≤ z' → z' ≤ z → z ≤ z' ^ b → sieveW ω z' ≤ K b * sieveW ω z) ∧
      (∀ z : ℝ, 2 ≤ z → cW * Real.log z ^ (-κ₁) ≤ sieveW ω z) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_w

end L2MinusVanishing
