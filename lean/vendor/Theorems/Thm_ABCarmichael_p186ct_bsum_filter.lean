import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_Sieve_Selberg_defs
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186ct_bsum_filter
open Real Filter
open scoped Topology
open scoped ArithmeticFunction.zeta

namespace ABCarmichael

theorem p186ct_bsum_filter (q : ℕ) (s : SelbergSieve)
    (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ^ 2 ≤ s.level → ¬ p ∣ q → p ∣ s.prodPrimes) :
    SelbergSieve.selbergBoundingSum s ≥
      ∑ m ∈ (Finset.Icc 1 ⌊Real.sqrt s.level⌋₊).filter (fun m : ℕ => Nat.Coprime m q),
        (1 / (m : ℝ)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186ct_bsum_filter

end ABCarmichael
