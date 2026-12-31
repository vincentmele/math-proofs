/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246v_prop_6_1`, Prove2Me theorem bcd320bb-e74e-5f02-99b3-82c080cce52b
  https://prove2.me/theorems/bcd320bb-e74e-5f02-99b3-82c080cce52b
Statement by vincentmele, published 2026-12-29 21:39 UTC.
Proof used: accepted submission 2366cc05-37f3-4945-8a43-f1538fea9b54 by vincentmele,
  submitted 2026-12-29 21:39 UTC, accepted 2026-12-29 21:41 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246v_prop_6_1.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:39 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_prop_6_1`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246v_prop_6_1

namespace LarsenShiftedCarmichael

theorem p246v_prop_6_1 (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (δ : ℝ) (hδ : 4 * ι < δ)
    (hδ' : δ ≤ 1 / 5 - ι) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (A : ℕ) (hA : 7 ≤ A)
    (c : ℝ) (hc : 0 < c) (s : ℕ → ℕ)
    (hs : ∀ X : ℕ, vaughanSum (Real.exp (c * Real.sqrt (Real.log X))) (Real.sqrt X) X (s X)
        (fun X' => 1 / X') ≤ 1 / Real.exp (c * Real.sqrt (Real.log X)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (ℓ N w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ → t = y ^ w → x = t ^ (1 / (δ - 4 * ι)) →
      ℓ ≤ 6 → Squarefree N →
      (∀ p ∈ N.primeFactors, y / (2 ^ ℓ * Real.log y ^ 10) ≤ (p : ℝ) ∧ (p : ℝ) ≤ y) →
      2 * w < N.primeFactors.card →
      (Nat.gcd (s ⌊t * x⌋₊) N : ℝ) < (s ⌊t * x⌋₊ : ℝ) / Real.log x ^ (2 * A) →
      ((((Nat.divisors N).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
          ¬ (∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q <
            x / Real.log x ^ A)).card : ℝ) ≤
        ε * (((Nat.divisors N).filter fun d => d.primeFactors.card = w).card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_prop_6_1

end LarsenShiftedCarmichael
