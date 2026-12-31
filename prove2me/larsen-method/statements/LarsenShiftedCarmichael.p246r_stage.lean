import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_stage (Q₀ : Finset ℕ) (A : ℕ → Finset ℕ) (π : ℕ → ℝ) (π₃ : ℝ) (ℓ k : ℕ)
    (hπ : ∀ p ∈ Q₀.biUnion A, 0 ≤ π p ∧ π p ≤ 1) (hπ₃ : 0 ≤ π₃ ∧ π₃ ≤ 1)
    (hA : ∀ q ∈ Q₀, (A q).card ≤ ℓ)
    (D M K₆ : ℝ) (hD0 : 0 ≤ D) (hM0 : 0 ≤ M) (hK₆ : 0 < K₆)
    (hD : ∀ q ∈ Q₀, ∑ q' ∈ Q₀.filter (fun q' => q' ≠ q ∧ ¬ Disjoint (A q) (A q')),
      π₃ * ∏ a ∈ A q' \ A q, π a ≤ D)
    (hM : ∀ p ∈ Q₀.biUnion A, ∀ C ⊆ Q₀.biUnion A, C.card ≤ (k - 1) * (ℓ + 1) →
      ∑ q ∈ Q₀.filter (fun q => p ∈ A q), ∏ a ∈ A q \ C, π a ≤ M)
    (τ : Type) [Fintype τ] (Fam : τ → Finset ℕ) (hFam : ∀ i, Fam i ⊆ Q₀)
    (𝔅 : Finset (Finset ℕ)) (h𝔅 : ∀ T ∈ 𝔅, T ⊆ Q₀)
    (hsum : ((Q₀.biUnion A).card : ℝ) * ((((k - 1) * (ℓ + 1) : ℕ) + π₃ * M) / K₆) ^ k +
        ∑ T ∈ 𝔅, π₃ ^ T.card +
        ∑ i, Real.exp (-(π₃ * ∑ q ∈ Fam i, ∏ a ∈ A q, π a) / (8 * (1 + D))) +
        Real.exp (-(π₃ * ∑ q ∈ Q₀, ∏ a ∈ A q, π a) / (8 * (1 + D))) < 4 / 5) :
    ∃ Q ⊆ Q₀,
      ((Q.biUnion A).card : ℝ) < 10 * ∑ p ∈ Q₀.biUnion A, π p + 1 ∧
      (Q.card : ℝ) < 10 * (π₃ * ∑ q ∈ Q₀, ∏ a ∈ A q, π a) + 1 ∧
      π₃ * (∑ q ∈ Q₀, ∏ a ∈ A q, π a) / 2 < Q.card ∧
      (∀ p, ((Q.filter fun q => p ∈ A q).card : ℝ) < K₆) ∧
      (∀ T ∈ 𝔅, ¬ T ⊆ Q) ∧
      ∀ i, π₃ * (∑ q ∈ Fam i, ∏ a ∈ A q, π a) / 2 < ((Q ∩ Fam i).card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
