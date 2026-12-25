import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_t12_primes_in_window
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem t12_primes_in_window (hGRH : ABCarmichael.GRHStatement) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X / (10 * Real.log X) ≤
        (((Finset.range (⌊X⌋₊+1)).filter
            (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X)).card : ℝ) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_t12_primes_in_window

end CarmichaelShort
