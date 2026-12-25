import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_t12_prime_char_interval
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem t12_prime_char_interval (hGRH : ABCarmichael.GRHStatement) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 →
      ∀ a b : ℝ, 2 ≤ a → a ≤ b →
        ‖∑ r ∈ (Finset.range (⌊b⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ a < (r:ℝ) ∧ (r:ℝ) ≤ b),
            χ (r : ZMod M)‖ ≤ K * Real.sqrt b * Real.log ((M:ℝ) * b) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_t12_prime_char_interval

end CarmichaelShort
