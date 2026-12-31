import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_jstruct (Q₀ : Finset ℕ) (A : ℕ → Finset ℕ) (π : ℕ → ℝ) (π₃ : ℝ)
    (hπ : ∀ p ∈ Q₀.biUnion A, 0 ≤ π p ∧ π p ≤ 1) (hπ₃ : 0 ≤ π₃ ∧ π₃ ≤ 1) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ q ∈ Q₀, ∑ q' ∈ Q₀.filter (fun q' => q' ≠ q ∧ ¬ Disjoint (A q) (A q')),
      π₃ * ∏ a ∈ A q' \ A q, π a ≤ D)
    (F : Finset ℕ) (hF : F ⊆ Q₀) :
    ∑ S ∈ ((Q₀.biUnion A).disjSum Q₀).powerset.filter (fun S =>
        ((F.filter fun q => (A q).disjSum {q} ⊆ S).card : ℝ) ≤ π₃ * (∑ q ∈ F, ∏ a ∈ A q, π a) / 2),
      (∏ a ∈ (Q₀.biUnion A).disjSum Q₀,
        if a ∈ S then Sum.elim π (fun _ => π₃) a else 1 - Sum.elim π (fun _ => π₃) a) ≤
      Real.exp (-(π₃ * ∑ q ∈ F, ∏ a ∈ A q, π a) / (8 * (1 + D))) := by
  sorry

end LarsenShiftedCarmichael
