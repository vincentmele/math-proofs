import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245e_fl_bonf

namespace L2MinusVanishing

open Classical in
theorem p245e_fl_comb (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X z : ℝ) (T : Finset ℕ)
    (blk : ℕ → ℕ) (J : ℕ) (mm : ℕ → ℕ) (Bd : ℕ → ℝ)
    (hT : ∀ p : ℕ, p ∈ T ↔ p.Prime ∧ p ∈ P ∧ (p : ℝ) < z)
    (hJ : ∀ p ∈ T, blk p < J) (hmm : ∀ j, Even (mm j) ∧ 0 < mm j) (hBd : ∀ j, 1 ≤ Bd j)
    (hpB : ∀ p ∈ T, (p : ℝ) ≤ Bd (blk p)) :
    let B : ℕ → ℝ := fun j => ∑ S ∈ (T.filter (fun p => blk p = j)).powerset with S.card ≤ mm j,
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, ω p / p
    let B' : ℕ → ℝ := fun j => ∑ S ∈ (T.filter (fun p => blk p = j)).powerset with S.card ≤ mm j - 1,
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, ω p / p
    let Rs : ℝ := ∑ d ∈ (Finset.range (⌊∏ j ∈ Finset.range J, Bd j ^ mm j⌋₊ + 1)).filter
      (fun d => Squarefree d ∧ SupportedOn P d), |sieveRem A ω X d|
    (siftedCount A P z : ℝ) ≤ X * ∏ j ∈ Finset.range J, B j + Rs ∧
      X * (∏ j ∈ Finset.range J, B j -
          ∑ j ∈ Finset.range J, (B j - B' j) * ∏ i ∈ (Finset.range J).erase j, B i) -
        (2 * (J : ℝ) + 1) * Rs ≤ (siftedCount A P z : ℝ) := by
  sorry

end L2MinusVanishing
