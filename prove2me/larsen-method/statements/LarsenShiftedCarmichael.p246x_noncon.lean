import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246x_noncon {G₁ G₂ G₃ H : Type} [CommGroup G₁] [CommGroup G₂] [CommGroup G₃] [CommGroup H]
    [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype H] {ι : Type} (P : Finset ι)
    (a : ι → G₁ × G₂ × G₃ × H) (lam : ℝ) (m₁ n : ℕ) (D R η : ℝ)
    (hm₁ : ∀ g : G₁ × G₂ × G₃ × H, g.2.1 = 1 → g ^ m₁ = 1)
    (hcop : Nat.Coprime (Fintype.card G₂) m₁)
    (hn : 1 ≤ n) (hnP : n ≤ P.card) (hD : 0 < D) (hR : 1 ≤ R) (hnDη : (n : ℝ) / D + η ≤ 1)
    (hlamR : 4 * (n : ℝ) * m₁ * R ≤ lam ^ 2)
    (hNC : ∀ ξ : G₂ →* ℂ, ξ ≠ 1 → ∀ s : ℕ, s.Prime → (s : ℝ) < R → ξ ^ s = 1 →
      (P.card : ℝ) ≤ D * ((P.filter fun p => ξ (a p).2.1 ≠ 1).card : ℝ))
    (hCov : ∀ S : Finset G₂, R * (S.card : ℝ) ≤ Fintype.card G₂ →
      (((P.powersetCard n).filter fun T => (∏ p ∈ T, (a p).2.1) ∈ S).card : ℝ) ≤
        η * (P.card.choose n : ℝ)) :
    ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∃ x : G₂, χ (1, x, 1, 1) ≠ 1) →
      (P.card : ℝ) ≤ D * ((P.filter fun p => ‖1 + χ (a p)‖ / 2 ≤ Real.cos (1 / (2 * lam ^ 2))).card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
