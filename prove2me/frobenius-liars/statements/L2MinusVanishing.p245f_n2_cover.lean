import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

open Classical in
theorem p245f_n2_cover (x : ℝ) (hx : 1 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∃ p ℓ : ℕ, p ∈ Qset x ∧ ℓ.Prime ∧ Bpar x ≤ ℓ ∧
      p ∣ n ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1)).card : ℝ) ≤
    x * ∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (1 / (ℓ : ℝ)) * ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), 1 / (p : ℝ) +
    ∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (((Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).card : ℝ) := by
  sorry

end L2MinusVanishing
