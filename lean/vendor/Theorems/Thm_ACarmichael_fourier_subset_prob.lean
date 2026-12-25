import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_fourier_subset_prob
open Real Filter
open scoped Topology

namespace ACarmichael

theorem fourier_subset_prob {G ι κ : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (J : Finset κ) (g : ι → G) (h : κ → G) (m : ℕ) (c : ℝ)
    (hm : 0 < m) (h2m : 2 * m ≤ I.card) (hc : 0 < c)
    (hbig : 8 * (Fintype.card G : ℝ) ≤ Real.exp (c * m / 2))
    (T : Finset (G →* ℂ))
    (hT : ∑ χ ∈ T, ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ ≤ 1 / 8)
    (hchar : ∀ χ : G →* ℂ, χ ≠ 1 →
      χ ∈ T ∨ c * I.card ≤ ∑ i ∈ I, (1 - (χ (g i)).re)) :
    3 / (4 * (Fintype.card G : ℝ)) ≤
      ∑ B ∈ I.powerset, ∑ K ∈ J.powerset,
        (if (∏ i ∈ B, g i) * (∏ j ∈ K, h j) = 1 then
          ((m : ℝ) / I.card) ^ B.card * (1 - (m : ℝ) / I.card) ^ (I.card - B.card)
            * (1 / 2 : ℝ) ^ J.card
         else 0) := by
  p2m_close @P2MRelease.sol_ACarmichael_fourier_subset_prob

end ACarmichael
