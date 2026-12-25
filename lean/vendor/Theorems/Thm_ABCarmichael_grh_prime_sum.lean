import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_grh_prime_sum
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem grh_prime_sum (hGRH : GRHStatement) (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hsupp : HasCompactSupport u) (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q)) -
          (if χ = 1 then (((∫ v in Set.Ioi (0 : ℝ), u v) * Y : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q) := by
  p2m_close @P2MRelease.sol_ABCarmichael_grh_prime_sum

end ABCarmichael
