import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246z_jacobi_sum (B B' : ℕ) (hB : Odd B) (hB' : Odd B') (hsB : Squarefree B) (hsB' : Squarefree B')
    (hne : B ≠ B') (N : ℕ) :
    |∑ n ∈ (Finset.range (N + 1)).filter Odd, (jacobiSym ((B * B' : ℕ) : ℤ) n : ℝ)| ≤ 4 * B * B' := by
  sorry

end LarsenShiftedCarmichael
