import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246v_split (d : ℕ) (hd : 1 ≤ d) (hodd : ¬ 2 ∣ d) (hφ : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ))
    (Q L E : ℝ) (hL : 1 ≤ L) (s : ℕ)
    (hs : ∀ q₁ : ℕ, 1 ≤ q₁ → s ∣ q₁ → ¬ (2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)))
    (M : ℕ → ℝ) (hM : ∀ q₁, 0 ≤ M q₁) :
    ∑ q₁ ∈ Finset.Icc 1 ⌊Q⌋₊,
        ((Nat.gcd q₁ (2 * d) : ℝ) / ((Nat.totient q₁ : ℝ) * (Nat.totient (2 * d) : ℝ))) * M q₁ ≤
      4 / d * ((∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q₁ : ℕ => (q₁ : ℝ) ≤ L),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) +
          (∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q₁ : ℕ => 2 ≤ q₁ ∧ (q₁ : ℝ) ≤ E ∧ ¬ s ∣ q₁),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) +
          1 / L * (∑ q₁ ∈ Finset.Icc 1 ⌊Q⌋₊, ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) +
          (∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter
              (fun q₁ : ℕ => E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁)) := by
  sorry

end LarsenShiftedCarmichael
