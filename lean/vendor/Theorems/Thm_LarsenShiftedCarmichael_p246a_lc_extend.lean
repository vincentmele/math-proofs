/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246a_lc_extend`, Prove2Me theorem 4029ed86-bc45-5ffb-bfd1-cdc1bdce0d11
  https://prove2.me/theorems/4029ed86-bc45-5ffb-bfd1-cdc1bdce0d11
Statement by vincentmele, published 2026-12-30 19:10 UTC.
Proof used: accepted submission 97271ea3-0968-43ca-ae85-1d46e60ed1ce by vincentmele,
  submitted 2026-12-30 19:20 UTC, accepted 2026-12-30 19:22 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246a_lc_extend.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 19:10 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_extend`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246a_lc_extend

namespace LarsenShiftedCarmichael

theorem p246a_lc_extend (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hpm : m + 1 < p)
    (hpg : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Int.gcd r m → ¬ ℓ ∣ p + 1)
    (hpr : ((Nat.gcd m (p + 1) : ℕ) : ℤ) ∣ r + 1) :
    ∃ r₁ : ℤ, r₁ ≡ r [ZMOD m] ∧ r₁ ≡ 0 [ZMOD p] ∧ IsLCCompatible r₁ (p * m) ∧
      Int.gcd r₁ ((p * m : ℕ) : ℤ) = p * Int.gcd r m ∧
      lambdaA (-1) (p * Int.gcd r m) = Nat.lcm (lambdaA (-1) (Int.gcd r m)) (p + 1) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_extend

end LarsenShiftedCarmichael
