import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246z_sieve (x z : ℝ) (t j J : ℕ) (hx : 8 ≤ x) (hz : 1 ≤ z) (hj : 1 ≤ j) (hjJ : 4 * j ≤ J ^ 2)
    (𝔅 : Finset ℕ) (h𝔅 : ∀ B ∈ 𝔅, Odd B ∧ Squarefree B) (M : ℕ) (hM : ∀ B ∈ 𝔅, B ≤ M)
    (w : ℕ → ℝ) (hw : ∀ B ∈ 𝔅, 0 ≤ w B) (hW : 0 < ∑ B ∈ 𝔅, w B) (R : ℝ)
    (hR : R * ∑ B ∈ 𝔅, w B ^ 2 ≤ (∑ B ∈ 𝔅, w B) ^ 2) (𝒬 : Finset ℕ)
    (h𝒬 : ∀ q ∈ 𝒬, Odd q ∧ z < q ∧ (q : ℝ) ≤ x ∧ ArithmeticFunction.cardFactors q ≤ t ∧
      ∑ B ∈ 𝔅.filter (fun B : ℕ => jacobiSym (B : ℤ) q ≠ 1), w B ≤ (1 / (J : ℝ) ^ 2) * ∑ B ∈ 𝔅, w B)
    (hM4 : (M : ℝ) ^ 4 ≤ (z / 2) ^ j)
    (hM2 : 32 * ((j : ℝ) * Real.log x ^ 3 * ((j * t + 1 : ℕ) : ℝ) ^ t) ^ j < (M : ℝ) ^ 2)
    (hRj : 16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * t + 1 : ℕ) : ℝ) ^ t) ^ j < R) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => k % 4 = 2 ∧ ∃ q ∈ 𝒬, q ∣ k)).card : ℝ) ≤ x / Real.log x ^ 2 := by
  sorry

end LarsenShiftedCarmichael
