import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cu_pairs
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cu_pairs (c : ℕ) (a : ℤ) (P I : Finset ℕ) (Nn : ℕ) (x β : ℝ)
    (hP : ∀ p ∈ P, a < (c : ℤ) * p) (hI : ∀ m ∈ I, 1 ≤ m)
    (hN : ∀ p ∈ P, ∀ m ∈ I, ∀ n : ℕ, (m : ℤ) * n = (c : ℤ) * p - a → n ≤ Nn)
    (Ls : Finset ℕ) (hLs : ∀ ℓ : ℕ, ℓ.Prime → x ^ β < ℓ → ℓ ≤ Nn → ℓ ∈ Ls) :
    ∑ p ∈ P, (((I.filter (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧
        ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧ (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) ≤
      ∑ ℓ ∈ Ls, ∑ n ∈ (Finset.Icc 1 Nn).filter (fun n : ℕ => ℓ ∣ n),
        (((P.filter (fun p : ℕ => (n : ℤ) ∣ (c : ℤ) * p - a ∧
          ∃ m ∈ I, (m : ℤ) * n = (c : ℤ) * p - a)).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cu_pairs

end ABCarmichael
