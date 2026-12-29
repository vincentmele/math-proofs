/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_fl_core`, Prove2Me theorem 691cccfb-e2a7-52b3-b813-d88c7fd5e2c3
  https://prove2.me/theorems/691cccfb-e2a7-52b3-b813-d88c7fd5e2c3
Statement by vincentmele, published 2026-12-27 01:30 UTC.
Proof used: accepted submission b312a871-e992-4a2d-b697-5bada479740d by vincentmele,
  submitted 2026-12-27 02:12 UTC, accepted 2026-12-27 02:17 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_fl_core.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:30 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_core`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_fl_core

namespace L2MinusVanishing

theorem p245e_fl_core (κ α A₁ A₂ A₀' U : ℝ) (C₀ K : ℝ → ℝ)
    (hκ : 0 < κ) (hα : 0 < α) (hα1 : α ≤ 1) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA₀' : 1 ≤ A₀')
    (hU : 1 ≤ U) :
    ∃ u₀ C : ℝ, ∀ (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L : ℝ),
      1 < X → 1 ≤ L → VanishesOff P ω → Omega1 ω A₁ → Omega2 ω κ A₂ → CondR0 A P ω X L A₀' →
      (∀ U' : ℝ, 1 ≤ U' → 0 < C₀ U' ∧ CondR1 A P ω X κ α U' (C₀ U') (K U')) →
      ∀ z : ℝ, 2 ≤ z → z ≤ X → u₀ ≤ Real.log X / Real.log z →
        |(siftedCount A P z : ℝ) - X * sieveW ω z| ≤
          C * (X * sieveW ω z) *
            (Real.exp (-α * (Real.log X / Real.log z) *
                (Real.log (Real.log X / Real.log z) -
                  Real.log (Real.log (3 * (Real.log X / Real.log z))) - Real.log (κ / α) - 2)) +
              L * Real.log X ^ (-U)) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_core

end L2MinusVanishing
