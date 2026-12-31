import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Theorems.Thm_LarsenShiftedCarmichael_thm_lc_compat

open LarsenShiftedCarmichael in
theorem solution (d : ℕ) (hd : 0 < d) (hsq : Squarefree d)
    (hcop : Nat.Coprime d (2 * lambdaA (-1) d)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP 0 d x : ℝ) := by
  have hg : Int.gcd 0 (d : ℤ) = d := by simp
  have hc : IsLCCompatible 0 d := by
    unfold IsLCCompatible
    rw [hg]
    refine ⟨hsq, hcop, ?_, ?_⟩
    · have h1 : Nat.Coprime d (lambdaA (-1) d) := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) hcop
      have : Nat.gcd (lambdaA (-1) d) d = 1 := Nat.Coprime.symm h1
      rw [this]; simp
    · intro h3 h9
      exfalso
      have : 3 * 3 ∣ d := by simpa using h9
      exact absurd (hsq 3 this) (by norm_num)
  exact thm_lc_compat d hd 0 hc ε hε
