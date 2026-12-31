/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246v_core`, Prove2Me theorem 3bbfee51-1e56-5b08-9d27-c84294237450
  https://prove2.me/theorems/3bbfee51-1e56-5b08-9d27-c84294237450
Statement by vincentmele, published 2026-12-29 21:34 UTC.
Proof used: accepted submission 9908cf12-b50a-46c1-b09d-ef88ac48dac9 by vincentmele,
  submitted 2026-12-29 21:35 UTC, accepted 2026-12-29 21:38 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246v_core.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_core`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246v_core

namespace LarsenShiftedCarmichael

theorem p246v_core (A : ℕ) (hA : 7 ≤ A) (γ : ℝ) (hγ : 1 ≤ γ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3)
    (c : ℝ) (hc : 0 < c) (s : ℕ → ℕ)
    (hs : ∀ X : ℕ, vaughanSum (Real.exp (c * Real.sqrt (Real.log X))) (Real.sqrt X) X (s X)
        (fun X' => 1 / X') ≤ 1 / Real.exp (c * Real.sqrt (Real.log X)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (T D₀ : ℝ) (N w : ℕ), Squarefree N →
      (∀ p ∈ N.primeFactors, 3 ≤ p ∧ (p : ℝ) ≤ Real.log x ^ γ) → 2 * w < N.primeFactors.card →
      1 ≤ D₀ → T ≤ Real.sqrt x → x ^ (6 * δ) ≤ D₀ * x →
      (∀ d ∈ (Nat.divisors N).filter (fun d => d.primeFactors.card = w),
          D₀ ≤ (d : ℝ) ∧ (d : ℝ) ≤ T ∧ (d : ℝ) ≤ 2 * (Nat.totient d : ℝ)) →
      (Nat.gcd (s ⌊T * x⌋₊) N : ℝ) < (s ⌊T * x⌋₊ : ℝ) / Real.log x ^ (2 * A) →
      ((((Nat.divisors N).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
          ¬ (∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q <
            x / Real.log x ^ A)).card : ℝ) ≤
        ε * (((Nat.divisors N).filter fun d => d.primeFactors.card = w).card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_core

end LarsenShiftedCarmichael
