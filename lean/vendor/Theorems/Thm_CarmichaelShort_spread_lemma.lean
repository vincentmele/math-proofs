/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.spread_lemma`, Prove2Me theorem 6eb28791-ef1e-58ed-82b4-db8b1701af12
  https://prove2.me/theorems/6eb28791-ef1e-58ed-82b4-db8b1701af12
Statement by vincentmele, published 2026-12-22 21:24 UTC.
Proof used: accepted submission fd87f8c1-2761-425f-b618-a1814e8ab111 by vincentmele,
  submitted 2026-12-23 10:28 UTC, accepted 2026-12-23 10:29 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_spread_lemma.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 21:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_spread_lemma`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_spread_lemma
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem spread_lemma (X : ℝ) (hX : 16 ≤ X) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X)
    (hR : X / (P'.card * Real.log X) ≤ Real.sqrt X / 48) (ω : ℝ) (hω0 : ω ≠ 0) (hω : |ω| ≤ 40) :
    1 / (2 * (384 * Real.pi) ^ 2) * P'.card * ω ^ 2 / (X / (P'.card * Real.log X)) ^ 2 ≤
      ∑ p ∈ P', distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2 := by
  p2m_close @P2MRelease.sol_CarmichaelShort_spread_lemma

end CarmichaelShort
