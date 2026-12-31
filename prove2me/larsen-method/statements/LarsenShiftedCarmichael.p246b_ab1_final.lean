import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace LarsenShiftedCarmichael

theorem p246b_ab1_final (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r ρ : ℤ) (μ : ℕ)
    (hμ : 0 < μ) (hrρ : r = (Int.gcd r m : ℤ) * ρ) (hmμ : m = Int.gcd r m * μ)
    (P₀ : ℕ) (hP₀ : 0 < P₀) (hP₀odd : Odd P₀) (r₁ : ℤ) (hr₁ : r₁ ≡ r [ZMOD m])
    (hgcd : Int.gcd r₁ ((P₀ * m : ℕ) : ℤ) = P₀ * Int.gcd r m)
    (hC1 : Odd (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ)) ∧ Squarefree (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ)) ∧
        Int.gcd b (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ)) = 1 ∧
        Nat.Coprime (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ)) (lambdaA a (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ))) ∧
        Int.gcd b (lambdaA a (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ))) = 1)
    (hC2 : ((Nat.gcd (lambdaA a (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ))) (P₀ * m) : ℕ) : ℤ) ∣ r₁ - b)
    (e : ℤ) (he : ABStar a e) (c3 c4 : ℤ) (hc3 : c3 = 1 ∨ c3 = 2) (hc4 : c4 = 1 ∨ c4 = 3)
    (hP3 : (P₀ : ℤ) ≡ c3 [ZMOD 3]) (hP4 : (P₀ : ℤ) ≡ c4 [ZMOD 4])
    (hB3 : 3 ∣ μ → ρ ≡ c3 * e [ZMOD 3]) (hB4 : 4 ∣ μ → ρ ≡ c4 * e [ZMOD 4])
    (hA3 : 3 ∣ lambdaA a (P₀ * Int.gcd r m) → c3 * (Int.gcd r m : ℤ) * e ≡ b [ZMOD 3])
    (hA4 : 4 ∣ lambdaA a (P₀ * Int.gcd r m) → c4 * (Int.gcd r m : ℤ) * e ≡ b [ZMOD 4]) :
    IsABCompatible a b r₁ (P₀ * m) ∧ ∃ t : ℤ, ABClass a b r₁ (P₀ * m) t ∧ ABStar a t := by
  sorry

end LarsenShiftedCarmichael
