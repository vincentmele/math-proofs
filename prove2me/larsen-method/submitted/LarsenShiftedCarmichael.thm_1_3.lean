import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_3_from_prop_4_1
import Theorems.Thm_LarsenShiftedCarmichael_prop_4_1_seeds

open LarsenShiftedCarmichael

theorem solution (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hP : ∃ P : ℕ, AdmissibleMultiplier a b P) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x :=
  thm_1_3_from_prop_4_1 prop_4_1_seeds a b ha hb hP ε hε
