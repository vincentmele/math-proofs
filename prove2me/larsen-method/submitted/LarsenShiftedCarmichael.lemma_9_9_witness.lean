import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_5
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_7
import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_9_from_prop1

open LarsenShiftedCarmichael

theorem solution (m : ℕ) (hm : 0 < m) (r : ℤ) (M : ℕ) :
    (OddOrderWitness r m M →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ)) ∧
    (SquareWitness r m M →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ)) :=
  ⟨fun hw => (lemma_9_9_from_prop1 m hm r M).1
      (fun m₀ hm₀ hodd hsq ℓ₀ hℓ₀ h4 q₀ hq₀ a₀ hcop h2 ε hε =>
        LarsenShiftedCarmichael.thm_1_5 m₀ hm₀ hodd hsq ℓ₀ hℓ₀ h4 q₀ hq₀ a₀ hcop h2 ε hε) hw,
   fun hw => (lemma_9_9_from_prop1 m hm r M).2
      (fun m₀ hm₀ hodd hsq ℓ₀ hℓ₀ q₀ hq₀ a₀ hcop h2 ε hε =>
        LarsenShiftedCarmichael.thm_1_7 m₀ hm₀ hodd hsq ℓ₀ hℓ₀ q₀ hq₀ a₀ hcop h2 ε hε) hw⟩
