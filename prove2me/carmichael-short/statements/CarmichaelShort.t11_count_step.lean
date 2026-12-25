import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Definitions.Def_CarmichaelShortT11

namespace CarmichaelShort

theorem t11_count_step (hK : T11.KorseltStatement) (L' : ℕ) (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (hqinj : Function.Injective qs)
    (hP : ∀ p ∈ P', p.Prime ∧ p - 1 ∣ L') (hq : ∀ j, (qs j).Prime ∧ qs j - 1 ∣ L')
    (hdisj : ∀ p ∈ P', ∀ j, p ≠ qs j)
    (X ℓ h ρ b0 : ℝ) (Ψ : ℝ → ℝ) (hΨ0 : ∀ v, 0 ≤ Ψ v) (hΨ1 : ∀ v, Ψ v ≤ 1)
    (hΨs : ∀ v, v ∉ Set.Ioo 0 h → Ψ v = 0)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hXp : ∀ p ∈ P', (p : ℝ) ≤ X) (hXq : ∀ j, (qs j : ℝ) ≤ X)
    (hX1 : 1 < X) (hb0 : 2 ≤ b0) (hb0def : b0 = ℓ / Real.log X - k) :
    T11.Sexp L' P' qs ρ ℓ Ψ ≤
      ({n : ℕ | IsCarmichael n ∧ Real.exp ℓ < n ∧ (n : ℝ) < Real.exp (ℓ + h)}.ncard : ℝ) *
        ρ ^ b0 := by sorry

end CarmichaelShort
