/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246b_ab1_extend`, Prove2Me theorem e3573f09-4f14-5b1c-b31e-fc448b3e3d8c
  https://prove2.me/theorems/e3573f09-4f14-5b1c-b31e-fc448b3e3d8c
Statement by vincentmele, published 2026-12-31 02:33 UTC.
Proof used: accepted submission ad17acc2-aefb-410a-99f0-3adb0fefadc3 by vincentmele,
  submitted 2026-12-31 02:43 UTC, accepted 2026-12-31 02:45 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246b_ab1_extend.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_extend`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246b_ab1_extend

namespace LarsenShiftedCarmichael

theorem p246b_ab1_extend (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hC1 : Odd (Int.gcd r m) ∧ Squarefree (Int.gcd r m) ∧ Int.gcd b (Int.gcd r m) = 1 ∧
      Nat.Coprime (Int.gcd r m) (lambdaA a (Int.gcd r m)) ∧ Int.gcd b (lambdaA a (Int.gcd r m)) = 1)
    (hC2 : ((Nat.gcd (lambdaA a (Int.gcd r m)) m : ℕ) : ℤ) ∣ r - b)
    (p : ℕ) (hp : p.Prime) (hpm : m + b.natAbs + 1 < p)
    (hpg : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Int.gcd r m * b.natAbs → ¬ (ℓ : ℤ) ∣ (p : ℤ) - a)
    (hpr : ((Nat.gcd m ((p : ℤ) - a).natAbs : ℕ) : ℤ) ∣ r - b) :
    ∃ r₁ : ℤ, r₁ ≡ r [ZMOD m] ∧ r₁ ≡ 0 [ZMOD p] ∧
      Int.gcd r₁ ((p * m : ℕ) : ℤ) = p * Int.gcd r m ∧
      lambdaA a (p * Int.gcd r m) = Nat.lcm (lambdaA a (Int.gcd r m)) ((p : ℤ) - a).natAbs ∧
      (Odd (Int.gcd r₁ ((p * m : ℕ) : ℤ)) ∧ Squarefree (Int.gcd r₁ ((p * m : ℕ) : ℤ)) ∧
        Int.gcd b (Int.gcd r₁ ((p * m : ℕ) : ℤ)) = 1 ∧
        Nat.Coprime (Int.gcd r₁ ((p * m : ℕ) : ℤ)) (lambdaA a (Int.gcd r₁ ((p * m : ℕ) : ℤ))) ∧
        Int.gcd b (lambdaA a (Int.gcd r₁ ((p * m : ℕ) : ℤ))) = 1) ∧
      ((Nat.gcd (lambdaA a (Int.gcd r₁ ((p * m : ℕ) : ℤ))) (p * m) : ℕ) : ℤ) ∣ r₁ - b := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_extend

end LarsenShiftedCarmichael
