import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_4_2_minus (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 10) (δ : ℝ) (hδ : 0 < δ)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 5) (C_r c_d : ℝ) (hc_d : 0 < c_d) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (d r : ℕ) (b : ℤ),
      0 < d → Even d → (d : ℝ) ≤ x ^ δ → c_d * d ≤ (Nat.totient d : ℝ) →
      1 ≤ r → (r : ℝ) ≤ C_r * Real.log x → Int.gcd (b * d - 1) r = 1 → Int.gcd b r = 1 →
      (∑ q ∈ (Finset.Icc 1 ⌊x ^ (δ + 2 * (1 + ι) * ε)⌋₊).filter (fun q => d ∣ q),
          apError (d * x) q) ≤ x / Real.log x ^ 5 →
      c * x / ((Nat.totient r : ℝ) * Real.log x ^ 2) ≤
        ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (d * k - 1).Prime ∧
          x ^ ε ≤ (k.minFac : ℝ)}.ncard : ℝ) := by
  sorry

end LarsenShiftedCarmichael
