import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217b_member
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217b_member (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ) (R : ℕ) (hR : 2 ≤ R)
    (hx : (((2 * a * b).natAbs : ℕ) : ℝ) < Real.sqrt x) (n : ℕ)
    (hn : n ∈ exactOmegaSet 1 a b 1 1 x R) :
    IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧ n.primeFactors.card = R ∧
      (n : ℝ) ≤ x ^ R := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217b_member

end ABCarmichaelOmega
