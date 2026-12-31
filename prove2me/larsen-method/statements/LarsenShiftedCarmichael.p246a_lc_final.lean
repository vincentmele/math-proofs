import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace LarsenShiftedCarmichael

theorem p246a_lc_final (m : ℕ) (hm : 0 < m) (r : ℤ) (ρ : ℤ) (μ : ℕ) (hμpos : 0 < μ)
    (hrρ : r = (Int.gcd r m : ℤ) * ρ) (hmμ : m = Int.gcd r m * μ)
    (P₀ : ℕ) (hP0 : 0 < P₀) (r₁ : ℤ) (hr₁m : r₁ ≡ r [ZMOD m])
    (hcomp : IsLCCompatible r₁ (P₀ * m)) (hgcd : Int.gcd r₁ ((P₀ * m : ℕ) : ℤ) = P₀ * Int.gcd r m)
    (a3 a4 : ℕ) (ha3 : a3 = 1 ∨ a3 = 2) (ha4 : a4 = 1 ∨ a4 = 3)
    (hP3 : P₀ % 3 = a3) (hP4 : P₀ % 4 = a4) (F3 F4 : Prop)
    (hl3 : 3 ∣ lambdaA (-1) (P₀ * Int.gcd r m) → 3 ∣ lambdaA (-1) (Int.gcd r m) ∨ F3)
    (hl4 : 4 ∣ lambdaA (-1) (P₀ * Int.gcd r m) → 4 ∣ lambdaA (-1) (Int.gcd r m) ∨ F4)
    (hA3 : (3 ∣ lambdaA (-1) (Int.gcd r m) ∨ F3) → (a3 * Int.gcd r m) % 3 = 2)
    (hB3 : 3 ∣ μ → ((a3 : ℤ) * ρ) % 3 = 1)
    (hA4 : (4 ∣ lambdaA (-1) (Int.gcd r m) ∨ F4) → (a4 * Int.gcd r m) % 4 = 3)
    (hB4 : 4 ∣ μ → ((a4 : ℤ) * ρ) % 4 = 1) :
    ∃ t : ℤ, LCClass r₁ (P₀ * m) t ∧ t ≡ 1 [ZMOD 12] := by
  sorry

end LarsenShiftedCarmichael
