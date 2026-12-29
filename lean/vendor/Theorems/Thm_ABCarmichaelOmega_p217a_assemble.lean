/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217a_assemble`, Prove2Me theorem e1c6196a-8d89-539e-be67-d34d979ec279
  https://prove2.me/theorems/e1c6196a-8d89-539e-be67-d34d979ec279
Statement by vincentmele, published 2026-12-25 04:34 UTC.
Proof used: accepted submission 343caec7-a554-4f87-b40e-b5c1644e784d by vincentmele,
  submitted 2026-12-25 04:43 UTC, accepted 2026-12-25 04:44 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217a_assemble.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217a_assemble`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217a_assemble
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217a_assemble (c : ℕ) (a u v : ℤ) (M₀ : ℕ) (α η ε e₁ CL x : ℝ) (R k m n' : ℕ)
    (hη₀ : 0 < η) (hCL : 0 ≤ CL) (hx : 1 < x) (hy : 1 < x ^ α)
    (hR1 : x ^ α * Real.log x ≤ R) (hR2 : (R : ℝ) ≤ x ^ (1 - η))
    (hk : (k : ℝ) ≤ Real.log x) (hk2 : 2 * (k : ℝ) ≤ x ^ α * Real.log x)
    (hm : m = R - k / 2) (hn0 : x ^ (1 - e₁) / 2 ≤ n') (hn1 : 4 * x ^ (1 - η) ≤ n')
    (hn2 : (n' : ℝ) ≤ x)
    (hB1 : 1 / x ^ α + (Real.log 2 + e₁ * Real.log x) / (η * Real.log x) +
      (CL + 2) / (η * (Real.log x) ^ 2) ≤ ε)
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
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217a_assemble

end ABCarmichaelOmega
