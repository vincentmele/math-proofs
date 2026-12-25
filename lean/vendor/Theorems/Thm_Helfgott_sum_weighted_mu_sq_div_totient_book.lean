import P2MRelease.Close
import Proofs.Sol_Helfgott_sum_weighted_mu_sq_div_totient_book


import Mathlib

open Real Finset MeasureTheory

namespace Helfgott

/-- **[MV73, Lemma 8]**-type lower bound for `∑ (1 + r/R)⁻¹ μ(r)²/φ(r)`. -/
theorem sum_weighted_mu_sq_div_totient_book {R : ℝ} (hR : 2 ≤ R) :
    Real.log R + 0.25068 ≤ ∑ r ∈ (Icc 1 ⌊R⌋₊).filter Squarefree,
      (1 + r / R)⁻¹ * (1 / Nat.totient r : ℝ) := by p2m_close @P2MRelease.sol_Helfgott_sum_weighted_mu_sq_div_totient_book

end Helfgott
