import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_qrand (ι ρ C y : ℝ) (κ : ℕ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1 / 18 - 3 * ι) (hC : 0 < C) (hy1 : 1 ≤ y) (hL : 2 ≤ Real.log y)
    (H2 : y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 ≤ 40 * C * Real.log y ^ κ)
    (H3 : 64 * (1 + Real.log y) * Real.log y ^ 3 ≤ 40 * C * Real.log y ^ κ)
    (H4 : 7 * (⌈2 * Real.log y⌉₊ : ℝ) + (7 * (⌈2 * Real.log y⌉₊ : ℝ)) ^ 6 * (1 + Real.log y) * y ^ ρ *
      Real.log y ^ 3 / (40 * C * Real.log y ^ κ) ≤ Real.exp (-1) * y ^ ρ)
    (H5 : (y + 1) * Real.exp (-(⌈2 * Real.log y⌉₊ : ℝ)) ≤ 1 / 6)
    (H6 : 16 * (y ^ ρ) ^ 2 * Real.log y ^ 6 *
      (y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ)) ≤ C ^ 2 / 2880)
    (H7 : 16 * (y ^ ρ) ^ 2 ≤ C * y / Real.log y ^ 3)
    (H8 : (y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) *
      Real.exp (-(y ^ (1 / 6 - 2 * ι) / (16 * y ^ ρ * Real.log y ^ (κ + 7)))) ≤ 1 / 6)
    (H10 : 7680 * Real.pi ^ 2 * (Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1) ^ 2 ≤ Real.log y ^ 3)
    (H11 : Real.log y ^ 7 * y ^ ρ ≤ 5 * y ^ 2)
    (H12 : ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ y ^ ((1 : ℝ) / 7) < (p : ℝ)),
      (1 : ℝ) / p ≤ 5 / 2)
    (ℓ : ℕ) (hℓ2 : 2 ≤ ℓ) (hℓ6 : ℓ ≤ 6) (Q₀ : Finset ℕ)
    (hQ₀ : ∀ q ∈ Q₀, q.Prime ∧ y / Real.log y ^ 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧ Odd ((q - 1) / 2) ∧
      Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card = ℓ ∧
      ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ))
    (hcard : C * y / Real.log y ^ 3 ≤ (Q₀.card : ℝ)) :
    ∃ Q ⊆ Q₀,
      y ^ (1 / 6 - 2 * ι + ρ) / (40 * Real.log y ^ κ) < (Q.card : ℝ) ∧
      (Q.card : ℝ) < y ^ (1 / 6 - 2 * ι + ρ) / (2 * Real.log y ^ κ) + 1 ∧
      ((Q.biUnion fun q => ((q - 1) / 2).primeFactors).card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι) ∧
      (∀ p, (Q.filter fun q => p ∈ ((q - 1) / 2).primeFactors).card ≤ ⌊y ^ ρ⌋₊) ∧
      ∀ T ⊆ Q, T.Nonempty → (T.card : ℝ) ≤ y ^ ρ →
        ∀ χ₁ : DirichletCharacter ℂ (∏ q ∈ T, q), χ₁.IsPrimitive → ∀ k : ℕ, k < ⌈y⌉₊ →
          ∃ (η : ℝ) (F : Finset ℕ), 2 / (⌈y⌉₊ : ℝ) ≤ η ∧ F ⊆ Q ∧
            (∀ q ∈ F, η ≤ distNearestInt (Complex.arg (χ₁ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) -
              k / (⌈y⌉₊ : ℝ))) ∧
            y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8) ≤ (F.card : ℝ) ∧
            y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8) ≤ η ^ 2 * (F.card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
