import Mathlib
import Definitions.Def_SWPort_001
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_perron_of_region_bound

section

namespace SWPort

open Finset DirichletCharacter Vino
open Complex Real Set MeasureTheory intervalIntegral Filter Topology

open Davenport in
theorem _root_.SWPort.Davenport.perron_of_region_bound (c C₀ : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀) :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (a : ℕ → ℂ) (G : ℂ → ℂ) (P : Finset ℂ) (r : ℂ → ℂ),
        (∀ n : ℕ, ‖a n‖ ≤ ArithmeticFunction.vonMangoldt n) →
        (∀ s : ℂ, 1 < s.re → G s = LSeries a s) →
        AnalyticOnNhd ℂ G ({s : ℂ | InRegion c q s ∧ 3 / 4 ≤ s.re} \ ↑P) →
        (∀ p ∈ P, 1 / 2 ≤ p.re ∧ p.re ≤ 1) →
        (∑ p ∈ P, ‖r p‖) ≤ C₀ * Real.log (2 * q) →
        (∀ s : ℂ, InRegion c q s → 3 / 4 ≤ s.re → s ∉ P →
            ‖G s - ∑ p ∈ P, r p / (s - p)‖ ≤ C₀ * Real.log ((q : ℝ) * (|s.im| + 2)) ^ 2) →
        ∀ N : ℕ, 2 ≤ N → (q : ℝ) ≤ Real.exp (c₂ * Real.sqrt (Real.log N)) →
          ‖(∑ n ∈ range N, a n) - ∑ p ∈ P, r p * (N : ℂ) ^ p / p‖
            ≤ C * N * Real.exp (-c₁ * Real.sqrt (Real.log N)) := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_perron_of_region_bound

end SWPort
end
