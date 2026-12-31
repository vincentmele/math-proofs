/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.prop_5_5_core`, Prove2Me theorem 7c8c65c2-b7d4-54e2-bc73-d20d1cfa621c
  https://prove2.me/theorems/7c8c65c2-b7d4-54e2-bc73-d20d1cfa621c
Statement by vincentmele, published 2026-12-27 17:52 UTC.
Proof used: accepted submission 31841e12-cca5-43a6-8e6c-50c6d6c3f7a9 by vincentmele,
  submitted 2026-12-28 01:44 UTC, accepted 2026-12-28 01:45 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_prop_5_5_core.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 17:52 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_prop_5_5_core`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_prop_5_5_core

namespace LarsenShiftedCarmichael

theorem prop_5_5_core (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : InE b) (T : ℕ)
    (hLS : HypothesisLS a b T)
    (hP₂ : Filter.Tendsto (fun n₂ => (P2set a T n₂).card) Filter.atTop Filter.atTop)
    (hP₃ : ∀ᶠ n₂ in Filter.atTop, ∀ N : ℕ, ∃ n₃ : ℕ, N ≤ n₃ ∧ (P3set a b T n₂ n₃).Nonempty) :
    ∃ p₂ p₃ : ℕ, p₂.Prime ∧ p₃.Prime ∧ p₂ < p₃ ∧ AdmissibleMultiplier a b (p₂ * p₃) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_prop_5_5_core

end LarsenShiftedCarmichael
