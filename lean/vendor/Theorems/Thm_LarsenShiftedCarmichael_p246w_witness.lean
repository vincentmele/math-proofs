/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246w_witness`, Prove2Me theorem 3b540119-b210-5dea-b4be-55aaca7965fd
  https://prove2.me/theorems/3b540119-b210-5dea-b4be-55aaca7965fd
Statement by vincentmele, published 2026-12-29 20:40 UTC.
Proof used: accepted submission d40ef12d-2aee-467e-a698-6e09dc735e6c by vincentmele,
  submitted 2026-12-29 20:41 UTC, accepted 2026-12-29 20:43 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246w_witness.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 20:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246w_witness`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246w_witness

namespace LarsenShiftedCarmichael

theorem p246w_witness (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) (q : ℕ) (a : ℤ) (hq : 0 < q)
    (hAq : m / Int.gcd r m ∣ q) (hBq : carLam (Int.gcd r m) ∣ q) (hcop : Int.gcd a q = 1)
    (ha1 : a ≡ r / (Int.gcd r m : ℤ) [ZMOD ((m / Int.gcd r m : ℕ) : ℤ)])
    (ha2 : a * (Int.gcd r m : ℤ) ≡ 1 [ZMOD (carLam (Int.gcd r m) : ℕ)])
    (P : ℕ) (hPsq : Squarefree P) (hPodd : Odd P) (hP2 : 2 ≤ P.primeFactors.card)
    (hPp : ∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ Int.gcd r m)
    (hlam : Odd (carLam P / 2)) (hlq : Nat.Coprime (carLam P / 2) q)
    (hlg : Nat.Coprime (carLam P / 2) (Int.gcd r m * P))
    (hinv : (a : ZMod q)⁻¹ * (P : ZMod q) = 1)
    (hsq : IsSquare (((Int.gcd r m * P : ℕ)) : ZMod (carLam P / 2))) :
    SquareWitness r m (Int.gcd r m * P) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246w_witness

end LarsenShiftedCarmichael
