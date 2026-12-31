import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_lemma_11 (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (m : ℝ) (hm : 0 < m)
    (hmq : ∀ q ∈ S, m ≤ (q : ℝ)) :
    (1 - (S.card : ℝ) / m) * ((∏ q ∈ S, q : ℕ) : ℝ) ≤ (((∏ q ∈ S, q).totient : ℕ) : ℝ) := by
  sorry

end LarsenShiftedCarmichael
