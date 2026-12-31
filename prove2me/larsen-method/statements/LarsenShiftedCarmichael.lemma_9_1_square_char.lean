import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_9_1_square_char (L₁ L₂ ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (hL₁ : Squarefree L₁)
    (hL₂ : Squarefree L₂) (h3 : ∀ q ∈ (L₁ * L₂).primeFactors, q % 4 = 3)
    (χ : ((ZMod L₁)ˣ × (ZMod L₂)ˣ × Multiplicative (ZMod ℓ₀)) →* ℂ)
    (c : ℕ) (hc : c ≡ 1 [MOD 2 ^ padicValNat 2 ℓ₀]) (hc' : ℓ₀ / 2 ^ padicValNat 2 ℓ₀ ∣ c)
    (hζ : χ (1, 1, Multiplicative.ofAdd (c : ZMod ℓ₀)) ^ 2 ≠ 1)
    (u₁ : (ZMod L₁)ˣ) (u₂ : (ZMod L₂)ˣ) :
    χ (u₁, u₂, Multiplicative.ofAdd 1) ≠ 1 := by
  sorry

end LarsenShiftedCarmichael
