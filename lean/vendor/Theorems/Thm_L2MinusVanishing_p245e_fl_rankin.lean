/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_fl_rankin`, Prove2Me theorem 708462d5-deab-5bae-8ec5-9ce3e35b8804
  https://prove2.me/theorems/708462d5-deab-5bae-8ec5-9ce3e35b8804
Statement by vincentmele, published 2026-12-27 01:39 UTC.
Proof used: accepted submission ceb13663-ecf3-4f14-b4f7-3ea5cb36691a by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_fl_rankin.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:39 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_rankin`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_fl_rankin

namespace L2MinusVanishing

theorem p245e_fl_rankin (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ ω : ℕ → ℝ, Omega1 ω A₁ → Omega2 ω κ A₂ → ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime) → ∀ z y : ℝ, 2 ≤ z → (∀ p ∈ Q, (p : ℝ) < z) → z ^ Y ≤ y →
      (1 / 2 : ℝ) * ∏ p ∈ Q, (1 - ω p / p)⁻¹ ≤
        ∑ l ∈ (∏ p ∈ Q, p).divisors,
          if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, ω p / ((p : ℝ) - ω p) else 0 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_rankin

end L2MinusVanishing
