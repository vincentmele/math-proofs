/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.lemma_5_1_family_qmP`, Prove2Me theorem 0bdd5080-f0e1-542b-86bb-0fdc7ae90bc7
  https://prove2.me/theorems/0bdd5080-f0e1-542b-86bb-0fdc7ae90bc7
Statement by vincentmele, published 2026-12-27 02:49 UTC.
Proof used: accepted submission 4be2ea1b-48d5-478f-b951-908f0dc1d0a4 by vincentmele,
  submitted 2026-12-27 03:26 UTC, accepted 2026-12-27 03:28 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_lemma_5_1_family_qmP.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:49 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_5_1_family_qmP`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_lemma_5_1_family_qmP

namespace L2MinusVanishing

theorem lemma_5_1_family_qmP :
    ∃ w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w → 5 ≤ w → ∀ m P : ℕ, m ∈ genBy (PwSet w) → m % 4 = 1 → P.Prime →
      Mw w < P → InAw w (qw w * m * P) →
        (1 < qw w * m * P ∧ ¬ (qw w * m * P).Prime) ∧ (qw w * m * P) % 12 = 1 ∧
          L2minus (qw w * m * P) ≠ 0 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_5_1_family_qmP

end L2MinusVanishing
