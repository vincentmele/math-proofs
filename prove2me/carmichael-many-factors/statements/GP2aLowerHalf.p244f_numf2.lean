import Mathlib

namespace GP2aLowerHalf

theorem p244f_numf2 (Y w ε : ℝ) (hY : 1 < Y) (hw : 1 / 2 < w) (hw1 : w < 1) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (κ R n' : ℕ) (D : ℝ) (hD : 0 < D) (hκR : κ ≤ R) (hR : 1 ≤ R)
    (hn : Y ^ (w - ε / 2) * R ≤ n') (h2 : 8 * (κ : ℝ) ≤ ε * R)
    (h3 : Real.log (10 * D * ((κ : ℝ) + 1) * Real.sqrt R) ≤ ε / 8 * R * Real.log Y) :
    Y ^ ((w - ε) * (R : ℝ)) ≤ ((n' : ℝ) / R) ^ (R - κ) / (10 * D * ((κ : ℝ) + 1) * Real.sqrt R) := by
  sorry

end GP2aLowerHalf
