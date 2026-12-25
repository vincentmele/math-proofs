import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186t_lsieve

namespace ABCarmichael

theorem p186t_lsieve (K : ℕ) (hK : 1 ≤ K) (c : ℤ) (Q : ℝ) (M N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Ioc M (M + N))
    (hs : ∀ m ∈ A, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Q → ¬ p ∣ K → ¬ (p : ℤ) ∣ c + K * m) :
    (A.card : ℝ) * ∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d K),
      1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q)) ≤ 1 := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186t_lsieve

end ABCarmichael
