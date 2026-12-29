/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.korselt_lemma`, Prove2Me theorem 978554e8-1656-5a76-9073-e81c89c11fee
  https://prove2.me/theorems/978554e8-1656-5a76-9073-e81c89c11fee
Statement by vincentmele, published 2026-12-22 21:21 UTC.
Proof used: accepted submission 79cc88ad-f290-4739-81d5-0581767a9e23 by vincentmele,
  submitted 2026-12-22 22:27 UTC, accepted 2026-12-22 22:28 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_korselt_lemma.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 21:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_korselt_lemma`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_korselt_lemma
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem korselt_lemma (n : ℕ) (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hk : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) : IsCarmichael n := by
  p2m_close @P2MRelease.sol_CarmichaelShort_korselt_lemma

end CarmichaelShort
