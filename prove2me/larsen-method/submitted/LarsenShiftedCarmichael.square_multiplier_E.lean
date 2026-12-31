import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import Theorems.Thm_LarsenShiftedCarmichael_p246j_sqmult_a
import Theorems.Thm_LarsenShiftedCarmichael_p246j_sqmult_b
import Theorems.Thm_LarsenShiftedCarmichael_p246j_sqmult_c
import Theorems.Thm_LarsenShiftedCarmichael_p246j_sqmult_d

open LarsenShiftedCarmichael

theorem solution (a b : ℤ) (ha : a = 1 ∨ a = -1) (hbE : InE b) :
    ∃ P : ℕ, SquareMultiplier a b P := by
  obtain ⟨s, hs, h | h⟩ := hbE
  · rcases ha with rfl | rfl
    · obtain ⟨P, -, hP⟩ := p246j_sqmult_b s hs
      exact ⟨P, h ▸ hP⟩
    · obtain ⟨P, -, hP⟩ := p246j_sqmult_a s hs
      exact ⟨P, h ▸ hP⟩
  · rcases ha with rfl | rfl
    · obtain ⟨p₁, p₂, -, -, -, hP⟩ := p246j_sqmult_d s hs
      exact ⟨p₁ * p₂, h ▸ hP⟩
    · obtain ⟨P, -, hP⟩ := p246j_sqmult_c s hs
      exact ⟨P, h ▸ hP⟩
