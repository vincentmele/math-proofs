import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246z_quad_mean (𝔅 : Finset ℕ) (h𝔅 : ∀ B ∈ 𝔅, Odd B ∧ Squarefree B) (M : ℕ) (hM : ∀ B ∈ 𝔅, B ≤ M)
    (w : ℕ → ℝ) (hw : ∀ B ∈ 𝔅, 0 ≤ w B) (Q : ℕ) :
    ∑ n ∈ (Finset.range (Q + 1)).filter Odd, (∑ B ∈ 𝔅, w B * (jacobiSym (B : ℤ) n : ℝ)) ^ 2 ≤
      ((Q : ℝ) + 1) * ∑ B ∈ 𝔅, w B ^ 2 + 4 * (M : ℝ) ^ 2 * (∑ B ∈ 𝔅, w B) ^ 2 := by
  sorry

end LarsenShiftedCarmichael
