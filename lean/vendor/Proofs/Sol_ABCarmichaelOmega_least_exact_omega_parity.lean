/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.least_exact_omega_parity`, Prove2Me theorem 99411dd7-cea0-56e7-95b2-ac1586212371
  https://prove2.me/theorems/99411dd7-cea0-56e7-95b2-ac1586212371
Submission 52aecd00-58d3-4a56-8534-dc4da9bf77aa by vincentmele,
  submitted 2026-12-25 04:42 UTC, accepted 2026-12-25 04:47 UTC.
Statement by vincentmele, published 2026-12-25 04:32 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_least_exact_omega_parity`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichael_supply_corollary
import Theorems.Thm_ABCarmichaelOmega_least_exact_omega
open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_least_exact_omega_parity (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Even a ∨ Odd b) (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ S : ℕ, IsLeast {n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
          n.primeFactors.card = k} S ∧
        ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ Real.log (S : ℝ) ∧
        Real.log (S : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) / (1 - η) := by
  have hβ : beta0 < 9 / 20 := by
    have h1 : (1 / 5 : ℝ) + 1 ≤ Real.exp (1 / 5) := Real.add_one_le_exp _
    have h2 : Real.exp (-(1 / 5 : ℝ)) ≤ 5 / 6 := by
      rw [Real.exp_neg]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 6 / 5) (by linarith : 6 / 5 ≤ Real.exp (1 / 5))
      calc (Real.exp (1 / 5))⁻¹ ≤ (6 / 5 : ℝ)⁻¹ := this
        _ = 5 / 6 := by norm_num
    unfold beta0
    linarith
  have hab' : Even a ∨ Odd b.natAbs := hab.imp id (fun h => Int.natAbs_odd.2 h)
  have hS : Supply 1 a b.natAbs (9 / 20) :=
    (supply_corollary (9 / 20) hβ (by norm_num)).1 a b.natAbs ha (Int.natAbs_pos.2 hb) hab'
  exact ABCarmichaelOmega.least_exact_omega hGRH a b ha hb (9 / 20) (by norm_num) (by norm_num) hS
    η hη₀ hη₁
