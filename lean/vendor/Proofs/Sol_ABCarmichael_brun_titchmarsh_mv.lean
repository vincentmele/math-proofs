import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_p186t_small
import Theorems.Thm_ABCarmichael_p186t_large
open Real Filter
open scoped Topology

theorem _root_.P2MRelease.sol_ABCarmichael_brun_titchmarsh_mv (q : ℕ) (j : ℤ) (t z : ℝ) (hq : 1 ≤ q) (hqz : (q : ℝ) < z)
    (hj : IsCoprime j (q : ℤ)) (ht : 0 ≤ t) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log (z / q)) := by
  rcases le_or_gt z (200 * q) with h | h
  · exact ABCarmichael.p186t_small q j t z hq hqz hj ht h
  · exact ABCarmichael.p186t_large q j t z hq hqz hj ht h
