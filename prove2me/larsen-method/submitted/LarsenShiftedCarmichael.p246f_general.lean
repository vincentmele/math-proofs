import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246f_count
import Theorems.Thm_LarsenShiftedCarmichael_p246f_expchoice

/-! Proposition 4.1 for every `ℓ₀`. Given `ε > 0`, take `ι = min (1/1000) (ε/2)` and `η = ε/2`. By
`p246f_expchoice`, `E(ι) ≥ 1/108 − ι ≥ 1/108 − ε/2`, so `E(ι) − η ≥ 1/108 − ε`; `p246f_count` gives `X₁` with
`X^{E(ι) − η} < seedCount X` for `X ≥ X₁`, and for `x ≥ max X₁ 1` the power `x^{1/108 − ε}` is at most
`x^{E(ι) − η}`. -/

open LarsenShiftedCarmichael

theorem solution (a b : ℤ) (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hm : 0 < m) (hmo : Odd m) (hms : Squarefree m) (hbm : Int.gcd b m = 1) (hE : ¬ InE (b * m))
    (hq₀ : 0 < q₀) (hq₀e : Even q₀) (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2)
    (hℓ₀ : 0 < ℓ₀) (hpar : a = -1 → Even ℓ₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (seedCount a b m q₀ a₀ ℓ₀ x : ℝ) := by
  set ι : ℝ := min (1 / 1000) (ε / 2) with hιdef
  have hι : 0 < ι := lt_min (by norm_num) (by linarith)
  have hι' : ι ≤ 1 / 1000 := min_le_left _ _
  have hιε : ι ≤ ε / 2 := min_le_right _ _
  have hη : 0 < ε / 2 := by linarith
  obtain ⟨X₁, hX₁⟩ := LarsenShiftedCarmichael.p246f_count a b m q₀ a₀ ℓ₀ ha hb hm hmo hms hbm hE hq₀ hq₀e
    ha₀ ha₀' hℓ₀ hpar ι hι hι' (ε / 2) hη
  have hexp := LarsenShiftedCarmichael.p246f_expchoice ι hι hι'
  refine ⟨max X₁ 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X₁ ≤ x := le_trans (le_max_left _ _) hx
  refine lt_of_le_of_lt ?_ (hX₁ x hxX)
  apply Real.rpow_le_rpow_of_exponent_le hx1
  linarith
