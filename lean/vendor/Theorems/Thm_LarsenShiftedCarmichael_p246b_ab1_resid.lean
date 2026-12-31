/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246b_ab1_resid`, Prove2Me theorem c6ac83bf-252f-5ac0-ba9f-3d97d6f4504c
  https://prove2.me/theorems/c6ac83bf-252f-5ac0-ba9f-3d97d6f4504c
Statement by vincentmele, published 2026-12-31 02:33 UTC.
Proof used: accepted submission 0eed3524-6b91-489d-81bd-84dc30a54a78 by vincentmele,
  submitted 2026-12-31 02:46 UTC, accepted 2026-12-31 02:48 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246b_ab1_resid.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_resid`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246b_ab1_resid

namespace LarsenShiftedCarmichael

theorem p246b_ab1_resid (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hr : IsABCompatible a b r m) :
    ∃ (ρ : ℤ) (μ : ℕ), 0 < μ ∧ r = (Int.gcd r m : ℤ) * ρ ∧ m = Int.gcd r m * μ ∧ Int.gcd ρ μ = 1 ∧
      (Odd (Int.gcd r m) ∧ Squarefree (Int.gcd r m) ∧ Int.gcd b (Int.gcd r m) = 1 ∧
        Nat.Coprime (Int.gcd r m) (lambdaA a (Int.gcd r m)) ∧ Int.gcd b (lambdaA a (Int.gcd r m)) = 1) ∧
      ((Nat.gcd (lambdaA a (Int.gcd r m)) m : ℕ) : ℤ) ∣ r - b ∧
      (3 ∣ lambdaA a (Int.gcd r m) → ¬ 3 ∣ Int.gcd r m ∧ ¬ (3 : ℤ) ∣ b) ∧
      ¬ (3 ∣ Int.gcd r m ∧ (3 : ℤ) ∣ b) ∧
      (3 ∣ lambdaA a (Int.gcd r m) → 3 ∣ m → r ≡ b [ZMOD 3]) ∧
      (4 ∣ lambdaA a (Int.gcd r m) → 4 ∣ m → r ≡ b [ZMOD 4]) ∧
      (2 ∣ m → r ≡ b [ZMOD 2]) ∧
      (3 ∣ μ → ¬ (3 : ℤ) ∣ ρ) ∧ (2 ∣ μ → ¬ (2 : ℤ) ∣ ρ) ∧ (4 ∣ m → 4 ∣ μ) ∧
      (3 ∣ m → 3 ∣ Int.gcd r m ∨ 3 ∣ μ) ∧
      (a = -1 → (4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b) → ρ ≡ 1 [ZMOD 4]) ∧
      (a = -1 → ((3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b)) → 3 ∣ μ → ρ ≡ 1 [ZMOD 3]) ∧
      (a = 1 → (4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b) → ((3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b)) → 3 ∣ μ →
        (ρ ≡ 1 [ZMOD 12] ∨ ρ ≡ 11 [ZMOD 12])) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_resid

end LarsenShiftedCarmichael
