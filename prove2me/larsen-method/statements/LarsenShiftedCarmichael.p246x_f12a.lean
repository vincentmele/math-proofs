import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246x_f12a {G₁ G₂ G₃ H : Type} [CommGroup G₁] [CommGroup G₂] [CommGroup G₃] [CommGroup H]
    [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype H] {ι : Type} (P : Finset ι)
    (a : ι → G₁ × G₂ × G₃ × H) (lam : ℝ) (J m₁ n m : ℕ) (D R η δ : ℝ)
    (hm₁ : ∀ g : G₁ × G₂ × G₃ × H, g.2.1 = 1 → g ^ m₁ = 1)
    (hcop : Nat.Coprime (Fintype.card G₂) m₁)
    (hn : 1 ≤ n) (hnP : n ≤ P.card) (hD : 1 ≤ D) (hR : 1 ≤ R) (hnDη : (n : ℝ) / D + η ≤ 1)
    (hlamR : 4 * (n : ℝ) * m₁ * R ≤ lam ^ 2)
    (hNC : ∀ ξ : G₂ →* ℂ, ξ ≠ 1 → ∀ s : ℕ, s.Prime → (s : ℝ) < R → ξ ^ s = 1 →
      (P.card : ℝ) ≤ D * ((P.filter fun p => ξ (a p).2.1 ≠ 1).card : ℝ))
    (hCov : ∀ S : Finset G₂, R * (S.card : ℝ) ≤ Fintype.card G₂ →
      (((P.powersetCard n).filter fun T => (∏ p ∈ T, (a p).2.1) ∈ S).card : ℝ) ≤
        η * (P.card.choose n : ℝ))
    (hmJ : m ≤ J) (hcosm : Real.cos (1 / (2 * lam ^ 2)) ^ m ≤ Real.exp (-lam ^ 5))
    (hδ : (Fintype.card (G₁ × G₂ × G₃ × H) : ℝ) * (J.choose m : ℝ) * (1 - 1 / D) ^ (J - m) ≤ δ) :
    ∃ 𝔊 : Finset (Finset ι), (∀ P₀ ∈ 𝔊, P₀ ⊆ P ∧ P₀.card = J) ∧
      (1 - δ) * ((P.powersetCard J).card : ℝ) ≤ (𝔊.card : ℝ) ∧
      ∀ P₀ ∈ 𝔊, ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∃ x : G₂, χ (1, x, 1, 1) ≠ 1) →
        ∏ p ∈ P₀, ‖1 + χ (a p)‖ / 2 ≤ Real.exp (-lam ^ 5) := by
  sorry

end LarsenShiftedCarmichael
