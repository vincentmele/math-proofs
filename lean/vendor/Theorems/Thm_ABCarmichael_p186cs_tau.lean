import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cs_tau
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cs_tau (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (r : ℤ) (k₁ : ℕ) (M : ℝ → ℝ) (β δ ε : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      δ * x / Real.log x ≤ ∑ p ∈ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
            (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) →
        x ^ (1 - ε) ≤ (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
            (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β)).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cs_tau

end ABCarmichael
