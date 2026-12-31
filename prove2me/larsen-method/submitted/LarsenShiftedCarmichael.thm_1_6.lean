import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_6_a_from_prop_4_1
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_6_b_from_prop_4_1
import Theorems.Thm_LarsenShiftedCarmichael_prop_4_1_seeds

open LarsenShiftedCarmichael

theorem solution (m : ℕ) (hm : 1 ≤ m) (r : ℤ) (hr : Int.gcd r m = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x}.ncard : ℝ) ∧
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x}.ncard : ℝ) := by
  obtain ⟨x₁, h₁⟩ := thm_1_6_a_from_prop_4_1 prop_4_1_seeds m hm r hr ε hε
  obtain ⟨x₂, h₂⟩ := thm_1_6_b_from_prop_4_1 prop_4_1_seeds m hm r hr ε hε
  exact ⟨max x₁ x₂, fun x hx => ⟨h₁ x (le_of_max_le_left hx), h₂ x (le_of_max_le_right hx)⟩⟩
