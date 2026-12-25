import Mathlib.Data.Nat.Choose.Sum
import P2MRelease.Close
import Proofs.Sol_mme_two_pow_le_succ_mul_central_choose

open BigOperators Finset

set_option autoImplicit false

theorem mme_two_pow_le_succ_mul_central_choose (n : ℕ) :
    2 ^ n ≤ (n + 1) * Nat.choose n (n / 2) := by
  p2m_close @P2MRelease.sol_mme_two_pow_le_succ_mul_central_choose
