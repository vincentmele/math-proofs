import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_poolprops (a : ℤ) (ha : a = 1 ∨ a = -1) (q₀ : ℕ) (a₀ : ℤ) (y x : ℝ) (hy : 1 ≤ y) (w : ℕ)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ Real.sqrt y ≤ q ∧ (q : ℝ) ≤ y)
    (dstar k : ℕ) (hk : 0 < k) (hkx : (k : ℝ) ≤ x) (hbig : x + 1 < Real.sqrt y ^ w * k)
    (hres : ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀]) :
    (((((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).image fun d => (((d * k : ℕ) : ℤ) + a).natAbs).card = (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card) ∧
    ∀ p ∈ (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).image fun d => (((d * k : ℕ) : ℤ) + a).natAbs,
      p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
        ∃ d : ℕ, d ∣ ∏ q ∈ Q, q ∧ (p : ℤ) = d * k + a := by
  sorry

end LarsenShiftedCarmichael
