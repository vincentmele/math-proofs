import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_grh_prime_sum_twisted
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem grh_prime_sum_twisted (hGRH : ABCarmichael.GRHStatement) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u) (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q) *
            (((p : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) -
          (if χ = 1 then
              (∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))) *
                ((Y : ℂ) ^ (1 + (Δ : ℂ) * Complex.I))
            else 0)‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|)) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_grh_prime_sum_twisted

end CarmichaelShort
