/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.lemma_2_2_expansion`, Prove2Me theorem 63b2622a-805f-52e9-8eea-558733a0f593
  https://prove2.me/theorems/63b2622a-805f-52e9-8eea-558733a0f593
Statement by vincentmele, published 2026-12-26 20:09 UTC.
Proof used: accepted submission 500fad14-abfe-4ce6-a406-2f26a62090b3 by vincentmele,
  submitted 2026-12-27 02:23 UTC, accepted 2026-12-27 02:25 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_lemma_2_2_expansion.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:09 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_2_2_expansion`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_lemma_2_2_expansion

namespace L2MinusVanishing

theorem lemma_2_2_expansion (n : ℕ) (hn : IsOddComposite n) :
    (L2minus n : ℤ) =
        (∏ p ∈ Epart n, (uP n p + vP n p)) *
          ∑ S ∈ (Opart n).powerset.filter (fun S => Odd S.card),
            (∏ p ∈ S, vP n p) * ∏ p ∈ Opart n \ S, uP n p ∧
      ∀ p ∈ n.primeFactors,
        2 * uP n p = (AP n p : ℤ) - aP n p ∧ 2 * vP n p = (GP n p : ℤ) - aP n p ∧
          0 ≤ uP n p ∧ 0 ≤ vP n p := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_2_2_expansion

end L2MinusVanishing
