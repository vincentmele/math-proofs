/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cq_card_Q`, Prove2Me theorem c6b5ba27-0616-513a-acd6-46b71584cf32
  https://prove2.me/theorems/c6b5ba27-0616-513a-acd6-46b71584cf32
Statement by vincentmele, published 2026-12-23 05:16 UTC.
Proof used: accepted submission 4d5697de-daf7-4a42-a0e6-6893614968b9 by vincentmele,
  submitted 2026-12-23 05:20 UTC, accepted 2026-12-23 05:21 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cq_card_Q.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 05:16 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cq_card_Q`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cq_card_Q
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cq_card_Q  (k₀ : ℕ) [NeZero k₀] (A : Finset (ZMod k₀)) (hA : ∀ t ∈ A, IsUnit t)
    (W : Finset ℕ) (E₁ R₁ : ℝ) (hE : 0 ≤ E₁)
    (hW0 : ∀ ψ : DirichletCharacter ℂ k₀, ψ ≠ 1 → ‖∑ q ∈ W, ψ (q : ZMod k₀)‖ ≤ E₁)
    (hW1 : R₁ ≤ (∑ q ∈ W, (1 : DirichletCharacter ℂ k₀) (q : ZMod k₀)).re) :
    (A.card : ℝ) * (R₁ - (Nat.totient k₀ : ℝ) * E₁) ≤
      (Nat.totient k₀ : ℝ) * ((W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cq_card_Q

end ABCarmichael
