/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.frobenius_congruence`, Prove2Me theorem 44bb98c1-069a-5077-8b14-ed6f301a5a29
  https://prove2.me/theorems/44bb98c1-069a-5077-8b14-ed6f301a5a29
Statement by vincentmele, published 2026-12-24 16:23 UTC.
Proof used: accepted submission 065868e9-4655-4f10-9c9c-1dcecc37a22a by vincentmele,
  submitted 2026-12-24 16:43 UTC, accepted 2026-12-24 16:44 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_frobenius_congruence.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_frobenius_congruence`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_frobenius_congruence
open Real Filter
open scoped Topology
open Polynomial

namespace HigherCarmichael

theorem frobenius_congruence (n r f : ℕ) (hsq : Squarefree n) (hr : 0 < r) (hcop : n.Coprime r)
    (h : ∀ p ∈ n.primeFactors, r ∣ p ^ f - 1 ∧ (p ^ f - 1) ∣ (n - p)) (a : ℤ) :
    ((X : (ZMod n)[X]) ^ r - 1) ∣ (X + C (a : ZMod n)) ^ n - (X ^ n + C (a : ZMod n)) := by p2m_close @P2MRelease.sol_HigherCarmichael_frobenius_congruence

end HigherCarmichael
