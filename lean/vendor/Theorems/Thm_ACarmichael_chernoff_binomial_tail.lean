import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_chernoff_binomial_tail
open Real Filter
open scoped Topology

namespace ACarmichael

theorem chernoff_binomial_tail (n m : ℕ) (δ : ℝ) (hm : 0 < m) (hmn : m ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => δ * m < |(j : ℝ) - m|),
        (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j)
      ≤ 2 * Real.exp (-(δ ^ 2 * m / 3)) := by
  p2m_close @P2MRelease.sol_ACarmichael_chernoff_binomial_tail

end ACarmichael
