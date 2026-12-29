import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

open Classical in
theorem p245f_n2_sums (c : ℝ) (h0 : 0 ≤ c) (h1 : c < 1) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    x * (∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (1 / (ℓ : ℝ)) * ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), 1 / (p : ℝ)) +
    ∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (((Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).card : ℝ) ≤
      x * Real.exp (-c * lam x) := by
  sorry

end L2MinusVanishing
