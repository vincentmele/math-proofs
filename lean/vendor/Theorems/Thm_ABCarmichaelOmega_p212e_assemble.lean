import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_assemble
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_assemble (c : ℕ) (a u v : ℤ) (M₀ : ℕ) (α ε e₁ CL x : ℝ) (R k m n' : ℕ)
    (hα₀ : 0 < α) (hCL : 0 ≤ CL) (hx : 1 < x) (hy : 1 < x ^ α)
    (hR1 : x ^ α * Real.log x ≤ R) (hR2 : (R : ℝ) ≤ x ^ (1 - α))
    (hk : (k : ℝ) ≤ Real.log x) (hk2 : 2 * (k : ℝ) ≤ x ^ α * Real.log x)
    (hm : m = R - k / 2) (hn0 : x ^ (1 - e₁) / 2 ≤ n') (hn1 : 4 * x ^ (1 - α) ≤ n')
    (hn2 : (n' : ℝ) ≤ x)
    (hB1 : 1 / x ^ α + (Real.log 2 + e₁ * Real.log x) / (α * Real.log x) +
      (CL + 2) / (α * (Real.log x) ^ 2) ≤ ε)
    (hB2 : Real.log (10 * ((k : ℝ) + 1)) + Real.log x / 2 ≤ x ^ α)
    (P' : Finset ℕ) (qs : Fin k → ℕ) (L' : ℕ) (g : ℤ) (hP'c : P'.card = n')
    (hqinj : Function.Injective qs) (hP'p : ∀ p ∈ P', p.Prime) (hqp : ∀ j, (qs j).Prime)
    (hqP' : ∀ j, qs j ∉ P')
    (hr : ∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) →
      Real.sqrt x < r ∧ (r : ℝ) ≤ x ∧ Int.gcd ((c : ℤ) * r - a) (u * v) = 1 ∧
        ((c : ℤ) * r - a) ∣ (L' : ℤ))
    (hML : M₀ ∣ L') (hLg : (L' : ℤ) ∣ v * g - u) (hL1 : 1 ≤ L')
    (hLlog : Real.log L' ≤ (CL + 1) * x ^ α)
    (hprob : 1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) ≤
      subsetProductSizeProb P' qs ((m : ℝ) / n') L' g (m + k / 2)) :
    Real.exp ((1 - ε) * R * Real.log (x / R)) ≤ ((exactOmegaSet c a u v M₀ x R).ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_assemble

end ABCarmichaelOmega
