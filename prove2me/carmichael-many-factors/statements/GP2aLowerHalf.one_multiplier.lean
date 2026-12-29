import Mathlib

namespace GP2aLowerHalf

theorem one_multiplier (Y T₀ : ℝ) (hY : 2 ≤ Y) (hT₀ : 1 ≤ T₀) (hT₀Y : T₀ < Y) (Ds : Finset ℕ)
    (hDs : ∀ d ∈ Ds, T₀ ≤ d) (Rd : ℕ → Finset ℕ)
    (hRd : ∀ d ∈ Ds, ∀ p ∈ Rd d, p.Prime ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]) :
    ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y / T₀ ∧
      T₀ / Y * ∑ d ∈ Ds, ((Rd d).card : ℝ) ≤ ((Ds.filter fun d => d * h + 1 ∈ Rd d).card : ℝ) := by
  sorry

end GP2aLowerHalf
