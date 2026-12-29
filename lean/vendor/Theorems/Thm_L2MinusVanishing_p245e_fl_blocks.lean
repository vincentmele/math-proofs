/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_fl_blocks`, Prove2Me theorem efe6035b-f37a-5612-9133-6a350a53a878
  https://prove2.me/theorems/efe6035b-f37a-5612-9133-6a350a53a878
Statement by vincentmele, published 2026-12-27 01:35 UTC.
Proof used: accepted submission 1296a104-ba48-4eb4-8ac6-4202d02fdaba by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_fl_blocks.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:35 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_blocks`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_fl_blocks

namespace L2MinusVanishing

theorem p245e_fl_blocks (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (ω : ℕ → ℝ)
    (hΩ1 : Omega1 ω A₁) (hΩ2 : Omega2 ω κ A₂) (z : ℝ) (hz : 2 ≤ z) (k : ℕ) (hk : 0 < k) :
    let ℓ : ℕ → ℕ := fun p => ⌊Real.logb 2 (Real.log z / Real.log p)⌋₊
    (∀ p : ℕ, p.Prime → (p : ℝ) < z →
      ℓ p / k < ⌊Real.logb 2 (Real.log z / Real.log 2)⌋₊ / k + 1) ∧
    (∀ p : ℕ, p.Prime → (p : ℝ) < z → (p : ℝ) ≤ Real.exp (Real.log z / 2 ^ (k * (ℓ p / k)))) ∧
    (∀ (j : ℕ) (Q : Finset ℕ), (∀ p ∈ Q, p.Prime ∧ (p : ℝ) < z ∧ ℓ p / k = j) →
      ∑ p ∈ Q, ω p / p ≤ k * (2 * κ + A₂ / Real.log 2)) ∧
    (((⌊Real.logb 2 (Real.log z / Real.log 2)⌋₊ / k + 1 : ℕ) : ℝ) ≤ 3 * Real.log z + 1) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_blocks

end L2MinusVanishing
