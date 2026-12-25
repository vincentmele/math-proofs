import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cu_zsum
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cu_zsum (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2)
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁)) (β : ℝ) (hβ0 : 0 < β) :
    ∃ κ Cd C₁ : ℝ, 0 < κ ∧ 0 ≤ Cd ∧ 0 ≤ C₁ ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
        |(∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, hWeight c a k₁ r m) - κ * Real.log 2| ≤ δ) ∧
      ∀ σ : ℝ, 0 < σ → σ < 1 / 2 - η → ∀ᶠ x : ℝ in atTop, ∀ ℓ : ℕ, ℓ.Prime → x ^ β < ℓ →
        ∑ n ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + η + σ)⌋₊).filter (fun n : ℕ => ℓ ∣ n),
          (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun s : ℕ => (n : ℤ) * ⌊M x⌋₊ < (c : ℤ) * s - a ∧
          (c : ℤ) * s - a ≤ (n : ℤ) * ⌊2 * M x⌋₊)).card : ℕ) : ℝ) + x ^ (1 - σ)) * hWeight c a k₁ r n ≤
        1 / ((ℓ : ℝ) - 1) * ((x + 1) * (if (ℓ : ℝ) ≤ x ^ (1 / 2 + η - σ) then κ * Real.log 2 + σ else Cd) +
          x ^ (1 - σ) * (C₁ * Real.log x)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cu_zsum

end ABCarmichael
