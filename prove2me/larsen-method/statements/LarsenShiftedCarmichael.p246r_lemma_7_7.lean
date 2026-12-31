import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_lemma_7_7 (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 2 * ρ < σ) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (Q₁ Q₂ : Finset ℕ),
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ (q : ℝ) ≤ y) → Disjoint Q₁ Q₂ →
      1 ≤ w → 2 * w ≤ Q₁.card → (Q₁.card : ℝ) ≤ y → (Q₁.card : ℝ) ≤ y ^ ρ * w →
      (∀ S ⊆ Q₂, (S.card : ℝ) ≤ y ^ ρ → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        y ^ σ ≤ ∑ q ∈ Q₁, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) / (2 * Real.pi) - β) ^ 2) →
      ∀ p : ℕ, ((Q₂.filter fun q => q ≡ 1 [MOD p]).card : ℝ) ≤ y ^ ρ →
      1 < ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q →
      ∀ a : ℕ, Nat.Coprime a (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) →
        |(((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w ∧
              d ≡ a [MOD ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q]).card : ℝ) -
            (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) /
              (Nat.totient (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ)| ≤
          (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) /
              (Nat.totient (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ) / y := by
  sorry

end LarsenShiftedCarmichael
