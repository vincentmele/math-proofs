import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246z_greedy {γ : Type} [DecidableEq γ] (C : Finset ℕ) (J : ℕ) (hJN : J ≤ C.card) (f : Finset ℕ → γ)
    (θ : ℝ) (l : List γ) (A : Finset ℕ)
    (hl : ∀ h ∈ l, θ ≤ (((C.powersetCard J).filter (fun T => f T = h)).card : ℝ))
    (hθ : ((A.card + l.length * J : ℕ) : ℝ) * J * (C.card.choose J : ℝ) < θ * C.card) :
    ∃ T : Fin l.length → Finset ℕ, (∀ i, T i ∈ C.powersetCard J ∧ f (T i) = l.get i) ∧
      (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) := by
  sorry

end LarsenShiftedCarmichael
