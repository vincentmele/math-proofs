import Mathlib
import Batteries.Tactic.Lemma
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_neg_logDeriv_LFunction_le_sum_zeros

section

namespace SWPort

open Finset MeasureTheory Set Complex Filter Topology Asymptotics

set_option linter.unusedSectionVars false

open Classical in
theorem _root_.SWPort.Davenport.neg_logDeriv_LFunction_le_sum_zeros :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
          ∀ Z : Multiset ℂ, (∀ ρ ∈ Z, ‖ρ - s‖ ≤ 1 / 2) →
            (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt (DirichletCharacter.LFunction χ) ρ) →
              (-(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)).re
                ≤ c * Real.log ((q : ℝ) * (|s.im| + 2))
                    - (Z.map fun ρ => (1 / (s - ρ)).re).sum := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_neg_logDeriv_LFunction_le_sum_zeros

end SWPort
end
