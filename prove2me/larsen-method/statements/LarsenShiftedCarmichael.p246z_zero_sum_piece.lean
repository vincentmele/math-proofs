import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246z_zero_sum_piece {Γ : Type} [CommGroup Γ] (D : ℕ)
    (hzs : ∀ n : ℕ, D ≤ n → ∀ s : Fin n → Γ, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1)
    (g : ℕ → Γ) (J a : ℕ) (hJ : a + D ≤ J) (C : Finset ℕ) :
    ∃ Bf : Finset ℕ → Finset ℕ, ∀ T ∈ C.powersetCard J,
      Bf T ⊆ T ∧ a ≤ (Bf T).card ∧ (Bf T).card < a + D ∧ ∏ p ∈ Bf T, g p = 1 := by
  sorry

end LarsenShiftedCarmichael
