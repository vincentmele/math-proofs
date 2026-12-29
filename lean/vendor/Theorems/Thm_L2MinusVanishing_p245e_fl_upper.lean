/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_fl_upper`, Prove2Me theorem 452beff1-7e5f-51d5-92eb-bc5ad5b535e7
  https://prove2.me/theorems/452beff1-7e5f-51d5-92eb-bc5ad5b535e7
Statement by vincentmele, published 2026-12-27 01:35 UTC.
Proof used: accepted submission 210f3606-6250-40b5-bf24-355e12b5dd09 by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:10 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_fl_upper.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:35 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_upper`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_fl_upper

namespace L2MinusVanishing

theorem p245e_fl_upper (κ α A₁ A₂ A₀' U : ℝ) (C₀ K : ℝ → ℝ)
    (hκ : 0 < κ) (hα : 0 < α) (hα1 : α ≤ 1) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA₀' : 1 ≤ A₀')
    (hU : 1 ≤ U) :
    ∃ B : ℝ, ∀ (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L : ℝ),
      1 < X → 1 ≤ L → VanishesOff P ω → Omega1 ω A₁ → Omega2 ω κ A₂ → CondR0 A P ω X L A₀' →
      (∀ U' : ℝ, 1 ≤ U' → 0 < C₀ U' ∧ CondR1 A P ω X κ α U' (C₀ U') (K U')) →
      ∀ z : ℝ, 2 ≤ z → z ≤ X →
        (siftedCount A P z : ℝ) ≤ B * (X * sieveW ω z) * (1 + L * Real.log X ^ (-U)) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_upper

end L2MinusVanishing
