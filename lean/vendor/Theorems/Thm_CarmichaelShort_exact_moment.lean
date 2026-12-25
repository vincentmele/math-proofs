import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_exact_moment
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem exact_moment (Q : ℕ) (hQ : 2 ≤ Q) (X : ℝ) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ ¬ p ∣ Q ∧ (p : ℝ) ≤ X) (r : ℕ) (hr : 1 ≤ r) (hXr : X ^ r < Q) :
    ∑ ϑ : DirichletCharacter ℂ Q, ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ (2 * r) ≤
      (Nat.totient Q : ℝ) * (r.factorial : ℝ) * (P'.card : ℝ) ^ r := by
  p2m_close @P2MRelease.sol_CarmichaelShort_exact_moment

end CarmichaelShort
