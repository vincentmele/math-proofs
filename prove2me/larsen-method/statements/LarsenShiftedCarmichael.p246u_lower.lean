import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246u_lower (a : ℤ) (ha : a = 1 ∨ a = -1) (q₀ : ℕ) (hq₀ : 0 < q₀) (hq₀e : Even q₀) (a₀ : ℤ)
    (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2) (ι δ : ℝ) (hι : 0 < ι)
    (hι' : ι ≤ 1 / 100) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ d dstar : ℕ, Odd d →
      (d : ℝ) ≤ x ^ (δ - 4 * ι) → d ≤ 2 * Nat.totient d → Nat.Coprime d q₀ → d ≡ dstar [MOD q₀] →
      ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q <
        x / Real.log x ^ 10 →
      c * x / Real.log x ^ 2 ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
          ¬ (k / 2).Prime ∧ ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀] ∧
          (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
