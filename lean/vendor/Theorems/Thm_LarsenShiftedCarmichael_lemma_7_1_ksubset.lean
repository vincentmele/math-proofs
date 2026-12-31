/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_7_1_ksubset`, Prove2Me theorem 0f988f63-d17b-5e29-9bc2-44ff90b4935f
  https://prove2.me/theorems/0f988f63-d17b-5e29-9bc2-44ff90b4935f
Statement by vincentmele, published 2026-12-27 18:46 UTC.
Proof used: accepted submission 26847b02-1173-4219-be76-1ad70ac067ef by vincentmele,
  submitted 2026-12-28 01:18 UTC, accepted 2026-12-28 01:19 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_7_1_ksubset.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 18:46 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_1_ksubset`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_7_1_ksubset

namespace LarsenShiftedCarmichael

theorem lemma_7_1_ksubset (n : ℕ) (u : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (μ V : ℝ)
    (hμ : μ = (∑ i, u i) / n) (hV : V = (∑ i, (u i - μ) ^ 2) / n) :
    1 - 2 * Real.pi ^ 2 * k * V ≤
      ‖(∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ephase (∑ i ∈ S, u i)) /
        (((Finset.univ : Finset (Fin n)).powersetCard k).card : ℂ)‖ := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_1_ksubset

end LarsenShiftedCarmichael
