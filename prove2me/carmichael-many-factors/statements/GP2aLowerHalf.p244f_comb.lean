import Mathlib

namespace GP2aLowerHalf

theorem p244f_comb (Y : ℝ) {κ : ℕ} (qs : Fin κ → ℕ) (hqs : Function.Injective qs)
    (hqp : ∀ j, (qs j).Prime) (hqY : ∀ j, (qs j : ℝ) ≤ Y) (P' P₁ : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ (p : ℝ) ≤ Y) (hP₁ : ∀ p ∈ P₁, p.Prime ∧ Y < (p : ℝ))
    (hdisj : ∀ j, qs j ∉ P') (B₁ B : Finset ℕ) (I : Finset (Fin κ)) (hB₁ : B₁ ⊆ P₁) (hB : B ⊆ P') :
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors = B₁ ∪ B ∪ I.image qs ∧
    Squarefree ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)) ∧
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors.card = B₁.card + B.card + I.card ∧
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors ∩ P₁ = B₁ ∧
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors ∩ P' = B ∧
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors.filter (fun p => p ∉ P₁ ∧ p ∉ P') =
      I.image qs ∧
    ∀ p ∈ ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors, p ∉ P₁ → (p : ℝ) ≤ Y := by
  sorry

end GP2aLowerHalf
