import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186t_split

namespace ABCarmichael

theorem p186t_split (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (w : ℕ → ℝ) (hw0 : ∀ d, 0 ≤ w d)
    (hw : ∀ a b, 1 ≤ a → a ≤ b → w b ≤ w a) :
    ((Nat.totient K : ℝ) / K) * ∑ d ∈ (Finset.Icc 1 n).filter Squarefree, w d / Nat.totient d ≤
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => Squarefree d ∧ Nat.Coprime d K),
        w d / Nat.totient d := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186t_split

end ABCarmichael
