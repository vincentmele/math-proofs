import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244g_glue_poly (hGRH : ABCarmichael.GRHStatement) (a b μ ν' B₁ B₂ γ e₁ E : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hB₂ : 2 < B₂) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hμa : 1 - a < μ) (hν'1 : μ * (1 - 1 / B₂) < ν') (hν'a : ν' < a) (hν'q : ν' + μ / B₂ < 1)
    (hqb : μ / B₂ < 1 - b) (hB₁ : 1 < B₁) (hB₁a : B₁ * (1 - a) < μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4)
    (hEe : E < e₁) (he0 : 0 < e₁) (he1 : e₁ ≤ 1)
    (hCtrl : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B₂)) ∧
      Y ^ (1 / 2 + 3 * γ) ≤ P.card)
    (hPass : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Real.sqrt Y ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B₁)) ∧
      Y ^ e₁ ≤ P.card) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b → x ^ E ≤ carmichaelCount k x := by
  sorry

end GP2aLowerHalf
