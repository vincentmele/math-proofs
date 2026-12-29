/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cq_charsum_Q`, Prove2Me theorem b6e3003f-6bb5-54f6-ad99-ca57bac08dd8
  https://prove2.me/theorems/b6e3003f-6bb5-54f6-ad99-ca57bac08dd8
Statement by vincentmele, published 2026-12-23 05:16 UTC.
Proof used: accepted submission a2b52bc1-558c-4ae5-9e8d-ba4aad1ced29 by vincentmele,
  submitted 2026-12-23 05:21 UTC, accepted 2026-12-23 05:21 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cq_charsum_Q.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 05:16 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cq_charsum_Q`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cq_charsum_Q
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cq_charsum_Q  (k₀ f : ℕ) [NeZero k₀] [NeZero f] (A : Finset (ZMod k₀))
    (hA : ∀ t ∈ A, IsUnit t) (W : Finset ℕ) (χ : DirichletCharacter ℂ f) (hχ : χ.IsPrimitive)
    (hf : ¬ f ∣ k₀) (Mmax E : ℝ) (hM : (f : ℝ) * k₀ ≤ Mmax)
    (hW0 : ∀ (M : ℕ) [NeZero M] (ξ : DirichletCharacter ℂ M), ξ ≠ 1 → (M : ℝ) ≤ Mmax →
      ‖∑ q ∈ W, ξ (q : ZMod M)‖ ≤ E) :
    ‖∑ q ∈ W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A), χ (q : ZMod f)‖ ≤ A.card * E := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cq_charsum_Q

end ABCarmichael
