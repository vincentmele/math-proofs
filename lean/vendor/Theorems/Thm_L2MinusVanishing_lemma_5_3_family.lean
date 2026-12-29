/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.lemma_5_3_family`, Prove2Me theorem 395de0d3-2670-5011-80dd-58ab5f7e22af
  https://prove2.me/theorems/395de0d3-2670-5011-80dd-58ab5f7e22af
Statement by vincentmele, published 2026-12-26 20:45 UTC.
Proof used: accepted submission 39e77049-9ebb-460e-8b93-6c77d51e2e12 by vincentmele,
  submitted 2026-12-27 02:29 UTC, accepted 2026-12-27 02:30 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_lemma_5_3_family.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:45 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_5_3_family`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_lemma_5_3_family

namespace L2MinusVanishing

theorem lemma_5_3_family (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm : m ∈ Nk k) (hm1 : 1 < m)
    (ha : InAk k (61 * m)) :
    (1 < 61 * m ∧ ¬ (61 * m).Prime) ∧ (61 * m) % 12 = 1 ∧ L2minus (61 * m) ≠ 0 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_5_3_family

end L2MinusVanishing
