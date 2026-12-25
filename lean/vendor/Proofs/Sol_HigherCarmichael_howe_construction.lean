import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_howe_theorem_1
open Real Filter
open scoped Topology

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_howe_construction (m L n : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (hC : InHoweC m L n)
    (hnp : ¬ n.Prime) : IsRigidCarmichael m n := by
  obtain ⟨hsq, hn1, hnL, hP⟩ := hC
  have key : ∀ p ∈ n.primeFactors, ∀ r : ℕ, 1 ≤ r → r ≤ m → n ≡ 1 [MOD p ^ r - 1] := by
    intro p hp r hr1 hrm
    exact Nat.ModEq.of_dvd ((hP p hp).2.2 r hr1 hrm) hnL
  have hcrit : HoweCriterion m n :=
    ⟨hsq, fun p hp r hr1 hrm => ⟨0, by simpa using key p hp r hr1 hrm⟩⟩
  exact ⟨(howe_theorem_1 m n hm hn1 hnp).2 hcrit, key⟩
