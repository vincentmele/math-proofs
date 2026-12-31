/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_9_7_third`, Prove2Me theorem 131d9c2c-a897-5170-a9ce-582a8a2c710d
  https://prove2.me/theorems/131d9c2c-a897-5170-a9ce-582a8a2c710d
Statement by vincentmele, published 2026-12-29 18:25 UTC.
Proof used: accepted submission 7d840512-f603-451a-90c9-65df8d8eb052 by vincentmele,
  submitted 2026-12-29 18:48 UTC, accepted 2026-12-29 18:49 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_9_7_third.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_7_third`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_9_7_third

namespace LarsenShiftedCarmichael

theorem lemma_9_7_third (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m)
    (h1 : ∃ t : ℤ, PlusMinusOne12 t ∧ Mod12First r m t)
    (h2 : ∃ t : ℤ, PlusMinusOne12 t ∧ Mod12Second r m t) :
    (∃ t : ℤ, PlusMinusOne12 t ∧ Mod12First r m t ∧ Mod12Second r m t) ∨
    ∃ p : ℕ, p.Prime ∧ m < p ∧ (p % 12 = 7 ∨ p % 12 = 5) ∧
      ∃ r' : ℤ, r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD p] ∧ IsCompatible r' (p * m) ∧
        Int.gcd r' (p * m) = p * Int.gcd r m ∧ p * m / Int.gcd r' (p * m) = m / Int.gcd r m ∧
        ∃ t : ℤ, PlusMinusOne12 t ∧ Mod12First r' (p * m) t ∧ Mod12Second r' (p * m) t := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_7_third

end LarsenShiftedCarmichael
