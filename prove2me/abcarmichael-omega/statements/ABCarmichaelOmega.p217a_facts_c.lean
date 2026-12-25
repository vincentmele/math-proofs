import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217a_facts_c (η e₁ : ℝ) (he₁ : 0 < e₁) (he₁η : e₁ ≤ η / 2) (he₁8 : e₁ ≤ 1 / 32) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (4 * x ^ (1 - η) ≤ x ^ (1 - e₁) / 2 ∧
      16 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) * x ^ (1 - η) ≤
        0.09 * x ^ (1 - e₁)) := by
  sorry

end ABCarmichaelOmega
