/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246z_greedy`, Prove2Me theorem 453d71ac-1ec3-547c-a1db-08a0ae6d2a0d
  https://prove2.me/theorems/453d71ac-1ec3-547c-a1db-08a0ae6d2a0d
Statement by vincentmele, published 2026-12-30 03:09 UTC.
Proof used: accepted submission d3ab9cb2-5736-4790-8ed2-54f6d1c8c08b by vincentmele,
  submitted 2026-12-30 03:09 UTC, accepted 2026-12-30 03:11 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246z_greedy.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 03:09 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_greedy`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246z_greedy

namespace LarsenShiftedCarmichael

theorem p246z_greedy {γ : Type} [DecidableEq γ] (C : Finset ℕ) (J : ℕ) (hJN : J ≤ C.card) (f : Finset ℕ → γ)
    (θ : ℝ) (l : List γ) (A : Finset ℕ)
    (hl : ∀ h ∈ l, θ ≤ (((C.powersetCard J).filter (fun T => f T = h)).card : ℝ))
    (hθ : ((A.card + l.length * J : ℕ) : ℝ) * J * (C.card.choose J : ℝ) < θ * C.card) :
    ∃ T : Fin l.length → Finset ℕ, (∀ i, T i ∈ C.powersetCard J ∧ f (T i) = l.get i) ∧
      (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_greedy

end LarsenShiftedCarmichael
