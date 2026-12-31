/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_9_6_square_multiplier`, Prove2Me theorem b69bca40-8270-5ae8-a91c-641eec10669e
  https://prove2.me/theorems/b69bca40-8270-5ae8-a91c-641eec10669e
Statement by vincentmele, published 2026-12-29 18:24 UTC.
Proof used: accepted submission 149ddbed-985e-4736-a642-75be927af429 by vincentmele,
  submitted 2026-12-29 23:09 UTC, accepted 2026-12-29 23:37 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_9_6_square_multiplier.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_6_square_multiplier`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_9_6_square_multiplier

namespace LarsenShiftedCarmichael

theorem lemma_9_6_square_multiplier (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a q = 1)
    (h12 : ∃ n : ℤ, n ≡ a [ZMOD q] ∧ PlusMinusOne12 n) (g : ℕ) (hg : 0 < g) (hgodd : Odd g)
    (hgsq : Squarefree g) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
      Odd (carLam P / 2) ∧ Nat.Coprime (carLam P / 2) q ∧ Nat.Coprime (carLam P / 2) (g * P) ∧
      (a : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((g * P : ℕ) : ZMod (carLam P / 2))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_6_square_multiplier

end LarsenShiftedCarmichael
