/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cq_orth_sum`, Prove2Me theorem 7c603f87-15c6-5d9b-ac19-df83b496f286
  https://prove2.me/theorems/7c603f87-15c6-5d9b-ac19-df83b496f286
Statement by vincentmele, published 2026-12-23 05:15 UTC.
Proof used: accepted submission 7af9dcea-e4c8-4587-a4cc-65160299006f by vincentmele,
  submitted 2026-12-23 05:17 UTC, accepted 2026-12-23 05:18 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cq_orth_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 05:15 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cq_orth_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cq_orth_sum
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cq_orth_sum  (k₀ : ℕ) [NeZero k₀] (A : Finset (ZMod k₀)) (hA : ∀ t ∈ A, IsUnit t)
    (W : Finset ℕ) (F : ℕ → ℂ) :
    (Nat.totient k₀ : ℂ) * ∑ q ∈ W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A), F q =
      ∑ t ∈ A, ∑ ψ : DirichletCharacter ℂ k₀, ψ t⁻¹ * ∑ q ∈ W, ψ (q : ZMod k₀) * F q := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cq_orth_sum

end ABCarmichael
