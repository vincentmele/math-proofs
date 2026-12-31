/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_7_3_dyadic`, Prove2Me theorem 9b99b788-7ae7-531e-9132-ecfc7b7b69fb
  https://prove2.me/theorems/9b99b788-7ae7-531e-9132-ecfc7b7b69fb
Statement by vincentmele, published 2026-12-27 19:16 UTC.
Proof used: accepted submission 6592d5ca-e1fe-4e80-b1e0-608b2ac812bc by vincentmele,
  submitted 2026-12-28 01:20 UTC, accepted 2026-12-28 01:21 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_7_3_dyadic.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 19:16 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_3_dyadic`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_7_3_dyadic

namespace LarsenShiftedCarmichael

theorem lemma_7_3_dyadic {α : Type*} (Ω : Finset α) (v : α → ℝ)
    (hv : ∀ ω ∈ Ω, 0 ≤ v ω ∧ v ω ≤ 1 / 2) (V : ℝ) (hVdef : V = (∑ ω ∈ Ω, v ω ^ 2) / Ω.card)
    (hV : 0 < V) (J : ℕ) (hJ : J = ⌈Real.logb 4 (2 / V)⌉₊) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧
      V / (16 * (J : ℝ) ^ 2) ≤
        ((Ω.filter fun ω => ((1 : ℝ) / 2) ^ j ≤ v ω).card : ℝ) / Ω.card * (((1 : ℝ) / 2) ^ j) ^ 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_3_dyadic

end LarsenShiftedCarmichael
