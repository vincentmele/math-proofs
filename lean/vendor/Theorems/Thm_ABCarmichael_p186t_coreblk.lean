import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186t_coreblk

namespace ABCarmichael

theorem p186t_coreblk (N : ℕ) (h1 : 200 ≤ N) (h2 : N ≤ 32399) :
    ∃ Q : ℝ, 1 ≤ Q ∧
      1 / (∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree,
        1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q))) + Q / 3 + 3 ≤
      2 * ((N : ℝ) - 1) / Real.log ((N : ℝ) - 1) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186t_coreblk

end ABCarmichael
