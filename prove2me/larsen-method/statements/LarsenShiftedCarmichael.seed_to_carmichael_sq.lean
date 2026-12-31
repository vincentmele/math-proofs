import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq

namespace LarsenShiftedCarmichael

theorem seed_to_carmichael_sq (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (P : ℕ)
    (hP : SquareMultiplier a b P) (a₀ : ℤ)
    (ha₀ : (a₀ : ZMod (multModulus a P)) ^ 2 =
      (b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹)
    (ha₀4 : a₀ ≡ a + 2 [ZMOD 4]) (ha₀g : Int.gcd (a₀ - a) (4 * multModulus a P : ℕ) = 2)
    (q₀ : ℕ) (hq₀ : q₀ = 4 * multModulus a P)
    (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ = Nat.lcm 2 (orderOf (a₀ : ZMod q₀)))
    (N : ℕ) (hN₁ : N ≠ 1) (hNsq : Squarefree N) (hNcop : Nat.Coprime N (2 * b.natAbs * P * q₀))
    (hNω : N.primeFactors.card ≡ 2 [MOD ℓ₀])
    (hNp : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - a) ∣ ((P : ℤ) * N - b)) :
    ABCarmichael.IsABCarmichael a b (P * N) ∧ Nat.Coprime (P * N) (2 * b).natAbs := by
  sorry

end LarsenShiftedCarmichael
