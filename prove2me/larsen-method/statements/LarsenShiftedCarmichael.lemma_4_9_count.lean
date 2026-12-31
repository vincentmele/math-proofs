import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem lemma_4_9_count {G₁ G₂ G₃ H : Type} [CommGroup G₁] [CommGroup G₂] [CommGroup G₃] [CommGroup H]
    [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype H] {ι : Type} (P : Finset ι)
    (a : ι → G₁ × G₂ × G₃ × H) (lam : ℝ) (hlam : 2 ≤ lam) (J J' : ℕ) (hJ : (J : ℝ) = lam ^ 10)
    (hJJ' : J ≤ J') (hJ'P : J' ≤ P.card) (g : G₁ × G₂ × G₃ × H) (hg : g.1 = 1 ∧ g.2.2.2 = 1)
    (𝔊 : Finset (Finset ι)) (hsub : ∀ P₀ ∈ 𝔊, P₀ ⊆ P ∧ P₀.card = J) (δ : ℝ)
    (hcard : (1 - δ) * ((P.powersetCard J).card : ℝ) ≤ (𝔊.card : ℝ))
    (hL15 : ∀ P₀ ∈ 𝔊, ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∃ x : G₂, χ (1, x, 1, 1) ≠ 1) →
      ∏ p ∈ P₀, ‖1 + χ (a p)‖ / 2 ≤ Real.exp (-lam ^ 5))
    (hF : ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∀ x : G₂, χ (1, x, 1, 1) = 1) → (∃ x : G₃, χ (1, 1, x, 1) ≠ 1) →
      ∀ p ∈ P, ‖1 + χ (a p)‖ / 2 ≤ Real.cos (1 / (2 * lam ^ 2)))
    (hM2 : ∀ (m : ℕ) (b : Fin m → G₁ × H), 2 * lam ^ 2 ≤ (m : ℝ) →
      (2 : ℝ) ^ m / (m : ℝ) ^ (lam ^ 2 + 1) ≤
        (((Finset.univ : Finset (Fin m)).powerset.filter fun T => ∏ i ∈ T, b i = 1).card : ℝ)) :
    (((P.powersetCard J').filter fun Ps =>
        (Finset.card (Finset.univ : Finset G₂) * Finset.card (Finset.univ : Finset G₃) : ℝ)⁻¹ *
            ((2 : ℝ) ^ J' / (J' : ℝ) ^ (lam ^ 2 + 1)) -
          (2 : ℝ) ^ J' * (Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J') >
        (((Ps.powerset.filter fun T => ∏ p ∈ T, a p = g).card : ℕ) : ℝ)).card : ℝ) ≤
      δ * ((P.powersetCard J').card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
