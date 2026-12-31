import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246p_bvsum : ∀ a : ℤ, (a = 1 ∨ a = -1) → ∀ (N : ℕ) (c : ℤ), 0 < N → Int.gcd c N = 1 →
    Int.gcd (c - a) N = 1 →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (D : ℕ) (s : Finset ℕ), (D : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) →
      (∀ d ∈ s, Squarefree d ∧ Nat.Coprime d N ∧ d < D) →
      ∑ d ∈ s, |(((Finset.Ico n (2 * n)).filter
            (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ c [ZMOD N] ∧ d ∣ halfShift a p)).card : ℝ) -
          (∏ q ∈ d.primeFactors, (if q = 2 then (1 / 2 : ℝ) else 1 / ((q : ℝ) - 1))) *
            (((∫ t in (2 : ℝ)..((2 * n - 1 : ℕ) : ℝ), 1 / Real.log t) -
              ∫ t in (2 : ℝ)..((n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient N : ℝ))| ≤
        (n : ℝ) / Real.log n ^ 3 := by
  sorry

end LarsenShiftedCarmichael
