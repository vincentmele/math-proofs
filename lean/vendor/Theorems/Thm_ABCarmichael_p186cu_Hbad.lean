import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cu_Hbad
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cu_Hbad (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2)
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁))
    (β : ℝ) (hβ0 : 0 < β) (hβη : β + η < 1 / 2) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
        |(∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, hWeight c a k₁ r m) - κ * Real.log 2| ≤ δ) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
        ∑ m ∈ (Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter (fun m : ℕ => ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ),
          hWeight c a k₁ r m ≤ (Real.log ((1 / 2 - η) / β) + δ) * (κ * Real.log 2)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cu_Hbad

end ABCarmichael
