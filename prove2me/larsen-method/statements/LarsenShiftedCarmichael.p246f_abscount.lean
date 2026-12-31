import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_abscount {Γ : Type} [CommGroup Γ] [Fintype Γ] (n₁ n₂ n₄ : ℕ)
    (h12 : Nat.Coprime n₁ n₂) (h14 : Nat.Coprime n₁ n₄) (h24 : Nat.Coprime n₂ n₄)
    (hN : ∀ γ : Γ, γ ^ (n₁ * n₂ * n₄) = 1)
    (a : ℕ → Γ) (C A : Finset ℕ) (hAC : A ⊆ C) (g : Γ) (hg : g ^ n₂ = 1)
    (lam m₁ : ℕ) (hlam : 2 ≤ lam)
    (hm₁ : ∀ γ : Γ, γ ^ (n₁ * n₄) = 1 → γ ^ m₁ = 1) (hcop : Nat.Coprime n₂ m₁)
    (hDav : ∀ (m : ℕ) (b : Fin m → Γ), (∀ i, b i ^ (n₁ * n₄) = 1) → 2 * lam ^ 2 ≤ m →
      (2 : ℝ) ^ m / (m : ℝ) ^ (lam ^ 2 + 1) ≤
        ((((Finset.univ : Finset (Fin m)).powerset.filter fun T => ∏ i ∈ T, b i = 1).card : ℕ) : ℝ))
    (n : ℕ) (D R η : ℝ) (hn : 1 ≤ n) (hnC : n ≤ C.card) (hD : 1 ≤ D) (hR : 1 ≤ R)
    (hnDη : (n : ℝ) / D + η ≤ 1) (hlamR : 4 * (n : ℝ) * m₁ * R ≤ (lam : ℝ) ^ 2)
    (hNC : ∀ ξ : Γ →* ℂ, (∀ γ : Γ, γ ^ (n₁ * n₄) = 1 → ξ γ = 1) → ξ ≠ 1 → ∀ s : ℕ, s.Prime →
      (s : ℝ) < R → ξ ^ s = 1 → (C.card : ℝ) ≤ D * ((C.filter fun p : ℕ => ξ (a p) ≠ 1).card : ℝ))
    (hCov : ∀ S : Finset Γ, (∀ γ ∈ S, γ ^ n₂ = 1) →
      R * (S.card : ℝ) ≤ ((Finset.univ.filter fun γ : Γ => γ ^ n₂ = 1).card : ℝ) →
      (((C.powersetCard n).filter fun T =>
          ∃ s ∈ S, ∃ h : Γ, h ^ (n₁ * n₄) = 1 ∧ ∏ p ∈ T, a p = s * h).card : ℝ) ≤
        η * (C.card.choose n : ℝ))
    (m : ℕ) (hmJ : m ≤ lam ^ 10)
    (hcosm : Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ m ≤ Real.exp (-(lam : ℝ) ^ 5))
    (δ : ℝ) (hδ : (Fintype.card Γ : ℝ) * ((lam ^ 10).choose m : ℝ) * (1 - 1 / D) ^ (lam ^ 10 - m) ≤ δ)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1 / 4) (J' : ℕ) (hJJ' : lam ^ 10 ≤ J')
    (hJ'U : (1 / 2 + γ) * (J' : ℝ) ≤ ((C \ A).card : ℝ) / 2)
    (hM : Real.exp (-(lam : ℝ) ^ 5) + Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' +
        2 * Real.exp (-2 * γ ^ 2 * J') ≤ (Fintype.card Γ : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1)) :
    (1 - (δ + (A.card : ℝ) * ((lam ^ 10 : ℕ) : ℝ) / C.card)) *
        (((C \ A).card.choose ⌈(1 / 2 - γ) * (J' : ℝ)⌉₊ : ℕ) : ℝ) *
        ((Fintype.card Γ : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) -
          (Real.exp (-(lam : ℝ) ^ 5) + Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' +
            2 * Real.exp (-2 * γ ^ 2 * J'))) ≤
      ((((C \ A).powerset.filter fun T => (1 / 2 - γ) * (J' : ℝ) ≤ T.card ∧
          (T.card : ℝ) ≤ (1 / 2 + γ) * J' ∧ ∏ p ∈ T, a p = g).card : ℕ) : ℝ) := by
  sorry

end LarsenShiftedCarmichael
