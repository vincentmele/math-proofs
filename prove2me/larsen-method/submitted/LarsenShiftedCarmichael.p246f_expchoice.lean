import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

/-! The exponent inequality. The two denominators `1 + 2ι` and `6/5 − 5ι` are positive; after clearing them the
difference of the two sides is `ι · h(ι)` with
`h(ι) = 163/540 + 2168/135 ι − 6697/90 ι² + 3454/45 ι³ − 30 ι⁴`, and `h(ι) > 0` for `0 < ι ≤ 1/1000` because
`ι⁴ ≤ ι² ≤ 10⁻⁶`. -/

theorem solution (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) :
    (1 : ℝ) / 108 - ι ≤ (1 - 2 * ι) / (1 + 2 * ι) * (1 - ι) * ((1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι)) := by
  have h1 : 0 < 1 + 2 * ι := by linarith
  have h2 : 0 < 6 / 5 - 5 * ι := by linarith
  have e : (1 - 2 * ι) / (1 + 2 * ι) * (1 - ι) *
      ((1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι)) =
      ((1 - 2 * ι) * (1 - ι) ^ 2 * (1 / 18 - 3 * ι) * (1 / 5 - 5 * ι)) /
        ((1 + 2 * ι) * (6 / 5 - 5 * ι)) := by
    field_simp
  rw [e, le_div_iff₀ (mul_pos h1 h2)]
  have hsq : ι ^ 2 ≤ 1 / 1000000 := by nlinarith
  have hsq1 : ι ^ 2 ≤ 1 := by linarith
  have h4 : ι ^ 4 ≤ ι ^ 2 := by
    have : ι ^ 4 = ι ^ 2 * ι ^ 2 := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hsq1
  have h3 : 0 ≤ ι ^ 3 := by positivity
  have hh : 0 ≤ 163 / 540 + 2168 / 135 * ι - 6697 / 90 * ι ^ 2 + 3454 / 45 * ι ^ 3 - 30 * ι ^ 4 := by
    linarith
  have key : (1 - 2 * ι) * (1 - ι) ^ 2 * (1 / 18 - 3 * ι) * (1 / 5 - 5 * ι) -
      (1 / 108 - ι) * ((1 + 2 * ι) * (6 / 5 - 5 * ι)) =
      ι * (163 / 540 + 2168 / 135 * ι - 6697 / 90 * ι ^ 2 + 3454 / 45 * ι ^ 3 - 30 * ι ^ 4) := by
    ring
  linarith [mul_nonneg hι.le hh, key]
