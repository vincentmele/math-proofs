/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cq_selection`, Prove2Me theorem f5d230be-f909-5a3a-877f-64a89dd899c3
  https://prove2.me/theorems/f5d230be-f909-5a3a-877f-64a89dd899c3
Statement by vincentmele, published 2026-12-23 05:16 UTC.
Proof used: accepted submission 5aad2676-3f62-4531-8ec5-0aa7ec0bf3bd by vincentmele,
  submitted 2026-12-23 05:19 UTC, accepted 2026-12-23 05:20 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cq_selection.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 05:16 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cq_selection`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cq_selection
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cq_selection  {ι : Type*} (k : ℕ) (hk : 1 ≤ k) (Qs : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (hsymm : ∀ q ∈ Qs, ∀ q' ∈ Qs, rel q q' → rel q' q)
    (hdeg : ∀ q ∈ Qs, ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ q' ∈ Qs, q' ≠ q → rel q q' → q' ∈ s)
    (Xs : Finset ι) (g : ι → ℕ → ℝ) (hg0 : ∀ x q, 0 ≤ g x q)
    (hmean : ∀ x ∈ Xs, ∑ q ∈ Qs, g x q ≤ 0.71 * Qs.card)
    (hn : 9 * (k : ℝ) ^ 2 ≤ 2 * Qs.card)
    (K : ℝ) (hK : (Xs.card : ℝ) ≤ K) :
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧ (∀ j, qs j ∈ Qs) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ x ∈ Xs, ∏ j, g x (qs j) ≤ 3 / 2 * K * (0.71 : ℝ) ^ k := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cq_selection

end ABCarmichael
