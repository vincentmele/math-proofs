/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_5_4_large_sieve`, Prove2Me theorem b2e25225-981a-5bf4-b02d-54719987f302
  https://prove2.me/theorems/b2e25225-981a-5bf4-b02d-54719987f302
Statement by vincentmele, published 2026-12-27 17:52 UTC.
Proof used: accepted submission a8ff2257-9082-4269-858e-0c2fa191a9d4 by vincentmele,
  submitted 2026-12-28 01:31 UTC, accepted 2026-12-28 01:33 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_5_4_large_sieve.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 17:52 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_5_4_large_sieve`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_5_4_large_sieve

namespace LarsenShiftedCarmichael

theorem lemma_5_4_large_sieve (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : InE b) (T : ℕ)
    (hLS : HypothesisLS a b T) :
    ∃ N₀ : ℕ, ∀ n₂ : ℕ, N₀ ≤ n₂ → ∃ N₃ : ℕ, ∀ n₃ : ℕ, N₃ ≤ n₃ →
      ∑ p ∈ P3set a b T n₂ n₃, ∑ χ ∈ chars2T T (halfShift a p),
          ‖∑ p₂ ∈ P2set a T n₂, χ (p₂ : ZMod (halfShift a p))‖ ^ 2 ≤
        ((2 : ℝ) ^ (100 * T) + 1) * (P3set a b T n₂ n₃).card * (P2set a T n₂).card := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_5_4_large_sieve

end LarsenShiftedCarmichael
