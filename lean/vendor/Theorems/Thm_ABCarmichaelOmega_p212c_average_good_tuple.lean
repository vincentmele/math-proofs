import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212c_average_good_tuple
open Real Filter
open scoped Topology

namespace ABCarmichaelOmega

theorem p212c_average_good_tuple (k : ℕ) (hk : 1 ≤ k) (Qs : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (hsymm : ∀ q ∈ Qs, ∀ q' ∈ Qs, rel q q' → rel q' q)
    (hdeg : ∀ q ∈ Qs, ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ q' ∈ Qs, q' ≠ q → rel q q' → q' ∈ s)
    (hn : 9 * (k : ℝ) ^ 2 ≤ 2 * Qs.card)
    (F : (Fin k → ℕ) → ℝ) (hF0 : ∀ t : Fin k → ℕ, (∀ i, t i ∈ Qs) → 0 ≤ F t)
    (M : ℝ) (hM : 0 ≤ M)
    (hsum : ∑ t ∈ Fintype.piFinset (fun _ : Fin k => Qs), F t ≤
      M * ((0.71 : ℝ) ^ k * (Qs.card : ℝ) ^ k)) :
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧ (∀ j, qs j ∈ Qs) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧ F qs ≤ 3 / 2 * M * (0.71 : ℝ) ^ k := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212c_average_good_tuple

end ABCarmichaelOmega
