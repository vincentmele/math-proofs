import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem l22_twisted_trivial (hGRH : ABCarmichael.GRHStatement)
    (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u)
    (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) -
        (Y : ℂ) * ∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * (1 + |Δ|)) := by
  sorry

end CarmichaelShort
