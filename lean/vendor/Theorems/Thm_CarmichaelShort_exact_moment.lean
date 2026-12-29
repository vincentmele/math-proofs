/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.exact_moment`, Prove2Me theorem 8d623fe5-b466-5e71-81e4-115b9c9a0169
  https://prove2.me/theorems/8d623fe5-b466-5e71-81e4-115b9c9a0169
Statement by vincentmele, published 2026-12-22 21:25 UTC.
Proof used: accepted submission a71b2b4a-f5b0-4b90-956f-79165a1c3f25 by vincentmele,
  submitted 2026-12-23 04:01 UTC, accepted 2026-12-23 04:01 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_exact_moment.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 21:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_exact_moment`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_exact_moment
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem exact_moment (Q : ℕ) (hQ : 2 ≤ Q) (X : ℝ) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ ¬ p ∣ Q ∧ (p : ℝ) ≤ X) (r : ℕ) (hr : 1 ≤ r) (hXr : X ^ r < Q) :
    ∑ ϑ : DirichletCharacter ℂ Q, ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ (2 * r) ≤
      (Nat.totient Q : ℝ) * (r.factorial : ℝ) * (P'.card : ℝ) ^ r := by
  p2m_close @P2MRelease.sol_CarmichaelShort_exact_moment

end CarmichaelShort
