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
