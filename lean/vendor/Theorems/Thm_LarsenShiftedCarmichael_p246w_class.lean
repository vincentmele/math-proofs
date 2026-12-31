/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246w_class`, Prove2Me theorem 61be5c7f-0258-5deb-9240-c11652b3563e
  https://prove2.me/theorems/61be5c7f-0258-5deb-9240-c11652b3563e
Statement by vincentmele, published 2026-12-29 20:39 UTC.
Proof used: accepted submission d2dc4774-52cc-42d2-8030-f6df7e831148 by vincentmele,
  submitted 2026-12-29 20:40 UTC, accepted 2026-12-29 20:41 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246w_class.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 20:39 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246w_class`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246w_class

namespace LarsenShiftedCarmichael

theorem p246w_class (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) (t : ℤ)
    (ht : PlusMinusOne12 t) (h1 : Mod12First r m t) (h2 : Mod12Second r m t) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ m / Int.gcd r m ∣ q ∧ carLam (Int.gcd r m) ∣ q ∧
      Int.gcd a q = 1 ∧ (∃ n : ℤ, n ≡ a [ZMOD q] ∧ PlusMinusOne12 n) ∧
      a ≡ r / (Int.gcd r m : ℤ) [ZMOD ((m / Int.gcd r m : ℕ) : ℤ)] ∧
      a * (Int.gcd r m : ℤ) ≡ 1 [ZMOD (carLam (Int.gcd r m) : ℕ)] := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246w_class

end LarsenShiftedCarmichael
