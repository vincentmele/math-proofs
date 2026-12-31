import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246z_eff_size (C : Finset ℕ) (hC : ∀ p ∈ C, p.Prime) (J a : ℕ) (haJ : a ≤ J) (hJN : J ≤ C.card)
    (Bf : Finset ℕ → Finset ℕ) (hBf : ∀ T ∈ C.powersetCard J, Bf T ⊆ T ∧ a ≤ (Bf T).card)
    (𝔅 : Finset ℕ) (h𝔅 : 𝔅 = (C.powersetCard J).image (fun T => ∏ p ∈ Bf T, p)) (w : ℕ → ℝ)
    (hw : ∀ B, w B = (((C.powersetCard J).filter (fun T => ∏ p ∈ Bf T, p = B)).card : ℝ)) :
    ∑ B ∈ 𝔅, w B = (C.card.choose J : ℝ) ∧
      ((C.card : ℝ) / J) ^ a * ∑ B ∈ 𝔅, w B ^ 2 ≤ (∑ B ∈ 𝔅, w B) ^ 2 := by
  sorry

end LarsenShiftedCarmichael
