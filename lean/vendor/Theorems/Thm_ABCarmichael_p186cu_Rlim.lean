import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cu_Rlim
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cu_Rlim (A Cd C₁ E₀ η β δ : ℝ) (hA : 0 < A) (hCd : 0 ≤ Cd) (hC₁ : 0 ≤ C₁) (hE : 0 ≤ E₀)
    (hη : 0 < η) (hη2 : η < 1 / 2) (hβ0 : 0 < β) (hβη : β + η < 1 / 2) (hδ : 0 < δ) :
    ∃ σ δ₂ : ℝ, 0 < σ ∧ 3 * σ < 1 / 2 - η ∧ 0 < δ₂ ∧ δ₂ < A ∧ ∀ᶠ x : ℝ in atTop,
      (2 + σ) / ((1 / 2 - η - 3 * σ) * Real.log x) * (1 + 1 / (x ^ β - 1)) *
        (((x + 1) * (A + σ) + x ^ (1 - σ) * (C₁ * Real.log x)) *
          (∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x ^ β < p), (1 : ℝ) / p) +
          (x + 1) * Cd *
          (∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x ^ (1 / 2 + η - σ) < p), (1 : ℝ) / p)) ≤
      (4 / (1 - 2 * η) * Real.log ((1 / 2 + η) / β) + δ) *
        (x / (Real.log x + Real.log 2) * (A - δ₂) - E₀ * (x / Real.log x ^ 2)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cu_Rlim

end ABCarmichael
