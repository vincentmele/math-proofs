import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246m_goodp (β : ℝ) (hβ : 0 < β) (hβ' : β < 3 / 5) :
    ∃ c₀ y₀ : ℝ, 0 < c₀ ∧ ∀ y : ℝ, y₀ ≤ y → ∃ G : Finset ℕ,
      c₀ * y ^ ((1 : ℝ) / 6) / Real.log y ≤ (G.card : ℝ) ∧
        ∀ p ∈ G, p.Prime ∧ y ^ ((1 : ℝ) / 6) / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ^ ((1 : ℝ) / 6) ∧
          ∑ q ∈ (Finset.Icc 1 ⌊((y - 1) / (2 * (p : ℝ))) ^ β⌋₊).filter (fun q => 2 * p ∣ q),
              apError (((2 * p : ℕ) : ℝ) * ((y - 1) / (2 * (p : ℝ)))) q ≤
            ((y - 1) / (2 * (p : ℝ))) / Real.log ((y - 1) / (2 * (p : ℝ))) ^ 5 := by
  sorry

end LarsenShiftedCarmichael
