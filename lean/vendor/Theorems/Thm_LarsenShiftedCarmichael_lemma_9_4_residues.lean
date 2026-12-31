/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_9_4_residues`, Prove2Me theorem 880aa8d2-baca-5a93-8e9e-3b87ceb256f8
  https://prove2.me/theorems/880aa8d2-baca-5a93-8e9e-3b87ceb256f8
Statement by vincentmele, published 2026-12-29 18:23 UTC.
Proof used: accepted submission 044c727e-7aa4-4e65-9977-8b490dd7acc4 by vincentmele,
  submitted 2026-12-29 18:46 UTC, accepted 2026-12-29 18:47 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_9_4_residues.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_4_residues`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_9_4_residues

namespace LarsenShiftedCarmichael

theorem lemma_9_4_residues (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a q = 1)
    (h12 : ∃ n : ℤ, n ≡ a [ZMOD q] ∧ (n ≡ 1 [ZMOD 12] ∨ n ≡ 11 [ZMOD 12])) :
    ∃ k : ℕ, (k = 2 ∨ k = 3) ∧ ∃ as : Fin k → ℤ,
      (∀ i, Int.gcd (as i) (Nat.lcm q 4) = 1 ∧ as i ≡ 3 [ZMOD 4] ∧
        ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as i - 1) ∧
      (∏ i, as i) ≡ a [ZMOD q] := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_4_residues

end LarsenShiftedCarmichael
