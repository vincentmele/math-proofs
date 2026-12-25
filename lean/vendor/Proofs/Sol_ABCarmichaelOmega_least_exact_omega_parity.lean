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
