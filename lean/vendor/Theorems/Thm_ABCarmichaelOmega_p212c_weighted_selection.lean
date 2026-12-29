/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212c_weighted_selection`, Prove2Me theorem 7e327897-a224-5795-8df5-d2eb478d6936
  https://prove2.me/theorems/7e327897-a224-5795-8df5-d2eb478d6936
Statement by vincentmele, published 2026-12-25 00:33 UTC.
Proof used: accepted submission dff01f1c-64ad-455f-b73a-a5db04ad7184 by vincentmele,
  submitted 2026-12-25 00:42 UTC, accepted 2026-12-25 00:43 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212c_weighted_selection.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212c_weighted_selection`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212c_weighted_selection
open Real Filter
open scoped Topology

namespace ABCarmichaelOmega

theorem p212c_weighted_selection {ι : Type*} (k : ℕ) (hk : 1 ≤ k) (Qs : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (hsymm : ∀ q ∈ Qs, ∀ q' ∈ Qs, rel q q' → rel q' q)
    (hdeg : ∀ q ∈ Qs, ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ q' ∈ Qs, q' ≠ q → rel q q' → q' ∈ s)
    (hn : 9 * (k : ℝ) ^ 2 ≤ 2 * Qs.card)
    (Xs : Finset ι) (w : ι → ℝ → ℝ) (g : ι → ℝ → ℕ → ℝ)
    (hw : ∀ x ∈ Xs, ContinuousOn (w x) (Set.Icc 0 1) ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x θ)
    (hgc : ∀ x ∈ Xs, ∀ q : ℕ, ContinuousOn (fun θ : ℝ => g x θ q) (Set.Icc 0 1))
    (hg0 : ∀ x θ q, 0 ≤ g x θ q)
    (hmean : ∀ x ∈ Xs, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∑ q ∈ Qs, g x θ q ≤ 0.71 * Qs.card) :
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧ (∀ j, qs j ∈ Qs) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ * ∏ j, g x θ (qs j)) ≤
        3 / 2 * (0.71 : ℝ) ^ k * ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212c_weighted_selection

end ABCarmichaelOmega
