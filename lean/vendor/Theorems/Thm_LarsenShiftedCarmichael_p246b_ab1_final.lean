/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246b_ab1_final`, Prove2Me theorem e22c1a7c-0759-5d67-827f-c6b0b10886e1
  https://prove2.me/theorems/e22c1a7c-0759-5d67-827f-c6b0b10886e1
Statement by vincentmele, published 2026-12-31 02:36 UTC.
Proof used: accepted submission 89aa5c7d-cba0-41aa-a455-3dce0493d084 by vincentmele,
  submitted 2026-12-31 02:54 UTC, accepted 2026-12-31 02:57 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246b_ab1_final.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:36 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_final`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246b_ab1_final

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
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_final

end LarsenShiftedCarmichael
