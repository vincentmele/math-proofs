import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_local_condition_order_three
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem local_condition_order_three (p : ℕ) (hp : p.Prime) :
    (Nat.lcm (p - 1) (Nat.lcm (p ^ 2 - 1) (p ^ 3 - 1)) = (p + 1) * (p ^ 3 - 1) ∧
      howeModulus 3 p = (p + 1) * (p ^ 3 - 1)) ∧
    (∀ n : ℕ, HoweLocal 3 p n ↔
      ∃ a : ℕ, a < 2 ∧ ∃ b : ℕ, b < 3 ∧ n ≡ p ^ a [MOD p ^ 2 - 1] ∧ n ≡ p ^ b [MOD p ^ 3 - 1]) ∧
    {x : ℕ | x < (p + 1) * (p ^ 3 - 1) ∧ HoweLocal 3 p x}.ncard = 6 ∧
    (∀ t : ℕ, (∀ x : ℕ, HoweLocal 3 p (x + t) ↔ HoweLocal 3 p x) ↔ (p + 1) * (p ^ 3 - 1) ∣ t) := by p2m_close @P2MRelease.sol_HigherCarmichael_local_condition_order_three

end HigherCarmichael
