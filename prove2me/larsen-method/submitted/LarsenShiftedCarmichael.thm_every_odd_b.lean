import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import Theorems.Thm_LarsenShiftedCarmichael_square_multiplier_E
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_3_sq

open LarsenShiftedCarmichael

theorem p246j_sqm_one (a b : ℤ) (hE : ¬ InE b) : SquareMultiplier a b 1 := by
  have h1 : multModulus a 1 = 1 := by simp [multModulus, lambdaA]
  refine ⟨one_pos, squarefree_one, odd_one, by simp, ?_, ?_, ?_⟩
  · rw [h1]; simp
  · rw [h1]
    exact ⟨0, Subsingleton.elim _ _⟩
  · simpa using hE

theorem solution (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x := by
  by_cases hE : InE b
  · exact thm_1_3_sq a b ha hb (square_multiplier_E a b ha hE) ε hε
  · exact thm_1_3_sq a b ha hb ⟨1, p246j_sqm_one a b hE⟩ ε hε
