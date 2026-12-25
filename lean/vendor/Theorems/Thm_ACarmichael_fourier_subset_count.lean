import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_fourier_subset_count
open Real Filter
open scoped Topology

namespace ACarmichael

theorem fourier_subset_count {G ι κ : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (J : Finset κ) (g : ι → G) (h : κ → G) (m : ℕ) (c δ : ℝ)
    (hm : 0 < m) (h2m : 2 * m ≤ I.card) (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hbig : 8 * (Fintype.card G : ℝ) ≤ Real.exp (c * m / 2))
    (hchern : 8 * (Fintype.card G : ℝ) * Real.exp (-(δ ^ 2 * m / 3)) ≤ 1)
    (T : Finset (G →* ℂ))
    (hT : ∑ χ ∈ T, ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ ≤ 1 / 8)
    (hchar : ∀ χ : G →* ℂ, χ ≠ 1 →
      χ ∈ T ∨ c * I.card ≤ ∑ i ∈ I, (1 - (χ (g i)).re)) :
    2 ^ J.card * ((I.card : ℝ) / m) ^ ((1 - δ) * m) / (2 * (Fintype.card G : ℝ)) ≤
      (((I.powerset ×ˢ J.powerset).filter (fun BK : Finset ι × Finset κ =>
        (∏ i ∈ BK.1, g i) * (∏ j ∈ BK.2, h j) = 1 ∧
        (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m)).card : ℝ) := by
  p2m_close @P2MRelease.sol_ACarmichael_fourier_subset_count

end ACarmichael
