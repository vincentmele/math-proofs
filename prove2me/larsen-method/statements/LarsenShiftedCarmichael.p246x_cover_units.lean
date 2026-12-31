import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246x_cover_units (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k n : ℕ) (hk : 0 < k)
    (u : ℕ → (ZMod k)ˣ) (hu : ∀ p ∈ P, ((u p : (ZMod k)ˣ) : ZMod k) = (p : ZMod k)) (R η : ℝ)
    (hgood : ∀ S ⊆ Finset.range k, R * (S.card : ℝ) ≤ k →
      ((((P.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k ∈ S).card : ℝ) <
        η * (((P.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ))
    (S : Finset (ZMod k)ˣ) (hS : R * (S.card : ℝ) ≤ k) :
    (((P.powersetCard n).filter fun T => (∏ p ∈ T, u p) ∈ S).card : ℝ) ≤ η * (P.card.choose n : ℝ) := by
  sorry

end LarsenShiftedCarmichael
