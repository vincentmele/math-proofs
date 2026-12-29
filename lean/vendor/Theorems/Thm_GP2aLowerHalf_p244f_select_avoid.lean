/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244f_select_avoid`, Prove2Me theorem 04184818-8653-5f86-bfb3-35acdb24d9bc
  https://prove2.me/theorems/04184818-8653-5f86-bfb3-35acdb24d9bc
Statement by vincentmele, published 2026-12-27 13:00 UTC.
Proof used: accepted submission b14b4a72-4e3d-4bac-9787-d0dbc4d49e3b by vincentmele,
  submitted 2026-12-27 13:16 UTC, accepted 2026-12-27 13:18 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244f_select_avoid.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_select_avoid`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244f_select_avoid
open Real Filter
open scoped Topology

namespace GP2aLowerHalf

theorem p244f_select_avoid {ι : Type*} (k : ℕ) (hk : 1 ≤ k) (Qs Fs : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (hsymm : ∀ q ∈ Qs, ∀ q' ∈ Qs, rel q q' → rel q' q)
    (hdeg : ∀ q ∈ Qs, ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ q' ∈ Qs, q' ≠ q → rel q q' → q' ∈ s)
    (hn : 9 * (k : ℝ) ^ 2 + 6 * k * Fs.card ≤ 2 * Qs.card)
    (Xs : Finset ι) (w : ι → ℝ → ℝ) (g : ι → ℝ → ℕ → ℝ)
    (hw : ∀ x ∈ Xs, ContinuousOn (w x) (Set.Icc 0 1) ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x θ)
    (hgc : ∀ x ∈ Xs, ∀ q : ℕ, ContinuousOn (fun θ : ℝ => g x θ q) (Set.Icc 0 1))
    (hg0 : ∀ x θ q, 0 ≤ g x θ q)
    (hmean : ∀ x ∈ Xs, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∑ q ∈ Qs, g x θ q ≤ 0.71 * Qs.card) :
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧ (∀ j, qs j ∈ Qs ∧ qs j ∉ Fs) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ * ∏ j, g x θ (qs j)) ≤
        3 / 2 * (0.71 : ℝ) ^ k * ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_select_avoid

end GP2aLowerHalf
