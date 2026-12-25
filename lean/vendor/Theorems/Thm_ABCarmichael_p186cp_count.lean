import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_count
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_count (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (m : ℕ) (hm : 0 < m)
    (hmn : m ≤ P'.card) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ) (hM : 0 < M) (g : ℤ)
    (hprob : 3 / (4 * (M : ℝ)) ≤ subsetProductProb P' qs ((m : ℝ) / P'.card) M g)
    (hch : 8 * (M : ℝ) * Real.exp (-(δ ^ 2 * m / 3)) ≤ 1) :
    (2 : ℝ) ^ k / (2 * M) * ((P'.card : ℝ) / m) ^ ((1 - δ) * m) ≤
      ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod M) = (g : ZMod M) ∧
          (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m)).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_count

end ABCarmichael
