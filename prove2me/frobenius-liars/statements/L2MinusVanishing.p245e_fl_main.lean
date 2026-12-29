import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245e_fl_bonf

namespace L2MinusVanishing

theorem p245e_fl_main (T : Finset ℕ) (blk : ℕ → ℕ) (J : ℕ) (x : ℕ → ℝ) (A₁ G : ℝ) (m : ℕ)
    (hA₁ : 1 ≤ A₁) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1 - 1 / A₁) (hJ : ∀ p ∈ T, blk p < J)
    (hg : ∀ j, ∑ p ∈ T.filter (fun p => blk p = j), x p ≤ G)
    (hm : Even m ∧ 0 < m) (hG : 0 ≤ G) (hr : Real.exp 1 * G / m ≤ 1 / 2)
    (hE : 4 * Real.exp (A₁ * G) * (Real.exp 1 * G / m) ^ m ≤ 1) :
    let B : ℕ → ℝ := fun j => ∑ S ∈ (T.filter (fun p => blk p = j)).powerset with S.card ≤ m * 2 ^ j,
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, x p
    let B' : ℕ → ℝ := fun j =>
      ∑ S ∈ (T.filter (fun p => blk p = j)).powerset with S.card ≤ m * 2 ^ j - 1,
        (-1 : ℝ) ^ S.card * ∏ p ∈ S, x p
    let W : ℝ := ∏ p ∈ T, (1 - x p)
    let Er : ℝ := 4 * Real.exp (A₁ * G) * (Real.exp 1 * G / m) ^ m
    |∏ j ∈ Finset.range J, B j - W| ≤ Real.exp 1 * Er * W ∧
      |∏ j ∈ Finset.range J, B j -
          ∑ j ∈ Finset.range J, (B j - B' j) * ∏ i ∈ (Finset.range J).erase j, B i - W| ≤
        Real.exp 1 * Er * W := by
  sorry

end L2MinusVanishing
