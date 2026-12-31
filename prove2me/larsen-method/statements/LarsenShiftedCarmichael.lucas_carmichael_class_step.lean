import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lucas_carmichael_class_step (m : ℕ) (hm : 1 ≤ m) (r : ℤ) (hr : Int.gcd r m = 1) (p₀ : ℕ)
    (hp₀ : p₀.Prime) (hp₀m : m < p₀) (hp₀3 : 3 < p₀) (hp₀r : (p₀ : ℤ) ≡ r [ZMOD m])
    (q₀ : ℕ) (hq₀ : q₀ = Nat.lcm 4 (Nat.lcm m (p₀ + 1)))
    (N : ℕ) (hN₁ : N ≠ 1) (hNsq : Squarefree N) (hNcop : Nat.Coprime N (2 * p₀ * q₀))
    (hNω : N.primeFactors.card ≡ 2 [MOD 2])
    (hNp : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ 1 [ZMOD q₀] ∧ ((p : ℤ) + 1) ∣ ((p₀ : ℤ) * N + 1)) :
    ABCarmichael.IsABCarmichael (-1) (-1) (p₀ * N) ∧ ((p₀ * N : ℕ) : ℤ) ≡ r [ZMOD m] := by
  sorry

end LarsenShiftedCarmichael
