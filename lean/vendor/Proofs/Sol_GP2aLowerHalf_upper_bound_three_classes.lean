/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.upper_bound_three_classes`, Prove2Me theorem b057769d-8a85-5c18-9bb5-e6fff970cba7
  https://prove2.me/theorems/b057769d-8a85-5c18-9bb5-e6fff970cba7
Submission a5c0c2e0-4beb-4aab-a071-f8b5c478bfa5 by vincentmele,
  submitted 2026-12-27 13:36 UTC, accepted 2026-12-27 13:42 UTC.
Statement by vincentmele, published 2026-12-27 02:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:42 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_upper_bound_three_classes`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Theorems.Thm_GP2aLowerHalf_rankin_lambda_sum
import Theorems.Thm_GP2aLowerHalf_p244i_large_prime
import Theorems.Thm_GP2aLowerHalf_p244i_mid_range

open Finset GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_upper_bound_three_classes :
    ∃ c : ℝ → ℝ, (∀ σ ∈ Set.Ioo (0 : ℝ) 1, 0 < c σ) ∧
      (∀ K : Set ℝ, K ⊆ Set.Ioo 0 1 → IsCompact K → BddAbove (c '' K)) ∧
      ∀ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ, 3 ≤ x → ∀ k : ℕ, 1 ≤ k → ∀ s t : ℝ, 0 < s → 0 < t → t + s ≤ 1 →
        2 ≤ x ^ s →
        carmichaelCount k x ≤ x ^ t + 2 * x ^ (1 - s) + x ^ (t + s) +
          ((k : ℝ) + 1) * (1 + Real.log x) * x ^ (1 - t + σ * (t + s)) *
            Real.exp (c σ * k * Real.log x ^ (1 - σ)) := by
  obtain ⟨c, hcpos, hcbdd, hrank⟩ := GP2aLowerHalf.rankin_lambda_sum
  refine ⟨c, hcpos, hcbdd, ?_⟩
  intro σ hσ x hx k hk s t hs ht hts h2
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  -- the three classes
  set E0 : Set ℕ := {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x ∧
    (n : ℝ) < x ^ t} with hE0
  set E1 : Set ℕ := {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℝ) ≤ x ∧
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ x ^ s < (p : ℝ)} with hE1
  set E2 : Set ℕ := {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x ∧
    x ^ t ≤ (n : ℝ) ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ x ^ s} with hE2
  have hfin : ∀ T : Set ℕ, (∀ n ∈ T, (n : ℝ) ≤ x) → T.Finite := fun T hT =>
    (Set.finite_Iic ⌊x⌋₊).subset fun n hn => Nat.le_floor (hT n hn)
  have hfin0 : E0.Finite := hfin _ fun n hn => hn.2.2.1
  have hfin1 : E1.Finite := hfin _ fun n hn => hn.2.1
  have hfin2 : E2.Finite := hfin _ fun n hn => hn.2.2.1
  have hcover : {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x} ⊆
      E0 ∪ E1 ∪ E2 := by
    intro n hn
    obtain ⟨hnC, hnk, hnx⟩ := hn
    by_cases h0 : (n : ℝ) < x ^ t
    · exact Or.inl (Or.inl ⟨hnC, hnk, hnx, h0⟩)
    by_cases h1 : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ x ^ s < (p : ℝ)
    · exact Or.inl (Or.inr ⟨hnC, hnx, h1⟩)
    · push Not at h0 h1
      exact Or.inr ⟨hnC, hnk, hnx, h0, fun p hp hpn => h1 p hp hpn⟩
  have hcount : carmichaelCount k x ≤ (E0.ncard : ℝ) + (E1.ncard : ℝ) + (E2.ncard : ℝ) := by
    have h1 : {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x}.ncard ≤
        E0.ncard + E1.ncard + E2.ncard :=
      (Set.ncard_le_ncard hcover ((hfin0.union hfin1).union hfin2)).trans
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
    unfold carmichaelCount
    exact_mod_cast h1
  -- E0
  have hb0 : (E0.ncard : ℝ) ≤ x ^ t := by
    have hsub : E0 ⊆ ↑(Finset.Icc 1 ⌊x ^ t⌋₊) := by
      intro n hn
      obtain ⟨hnC, _, _, hlt⟩ := hn
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨by have := hnC.1; omega, Nat.le_floor hlt.le⟩
    have : E0.ncard ≤ ⌊x ^ t⌋₊ := by
      refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset]; simp
    exact (by exact_mod_cast this : (E0.ncard : ℝ) ≤ ⌊x ^ t⌋₊).trans (Nat.floor_le (by positivity))
  -- E1
  have hb1 : (E1.ncard : ℝ) ≤ 2 * x ^ (1 - s) := p244i_large_prime x s hx1.le h2
  -- E2
  have hb2 := p244i_mid_range x t s k hx1 ht
  have hX1 : 1 ≤ x ^ (t + s) := Real.one_le_rpow hx1.le (by linarith)
  have hXx : x ^ (t + s) ≤ x := by
    calc x ^ (t + s) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hts
      _ = x := Real.rpow_one x
  have hrk := hrank σ hσ x hx (x ^ (t + s)) hX1 hXx k hk
  set E := Real.exp (c σ * k * Real.log x ^ (1 - σ)) with hEdef
  have hE0' : 0 < E := Real.exp_pos _
  have hlogX : Real.log (x ^ (t + s)) ≤ Real.log x := by
    rw [Real.log_rpow hx0]
    have := Real.log_nonneg hx1.le
    nlinarith
  have hXσ : x ^ (1 - t) * (x ^ (t + s)) ^ σ = x ^ (1 - t + σ * (t + s)) := by
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; congr 1; ring
  have hb2' : (E2.ncard : ℝ) ≤ x ^ (t + s) + ((k : ℝ) + 1) * (1 + Real.log x) *
      x ^ (1 - t + σ * (t + s)) * E := by
    refine hb2.trans ?_
    have h1 : x ^ (1 - t) * ∑ m ∈ (Finset.Icc 1 ⌊x ^ (t + s)⌋₊).filter
          (fun m => Squarefree m ∧ m.primeFactors.card ≤ k), (1 : ℝ) / (carmLambda m : ℝ) ≤
        x ^ (1 - t) * (((k : ℝ) + 1) * (1 + Real.log (x ^ (t + s))) * (x ^ (t + s)) ^ σ * E) :=
      mul_le_mul_of_nonneg_left hrk (Real.rpow_nonneg hx0.le _)
    have h2' : x ^ (1 - t) * (((k : ℝ) + 1) * (1 + Real.log (x ^ (t + s))) * (x ^ (t + s)) ^ σ * E) ≤
        ((k : ℝ) + 1) * (1 + Real.log x) * x ^ (1 - t + σ * (t + s)) * E := by
      rw [← hXσ]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have hp1 : 0 ≤ x ^ (1 - t) * (x ^ (t + s)) ^ σ := by positivity
      calc x ^ (1 - t) * (((k : ℝ) + 1) * (1 + Real.log (x ^ (t + s))) * (x ^ (t + s)) ^ σ * E)
          = ((k : ℝ) + 1) * (1 + Real.log (x ^ (t + s))) * (x ^ (1 - t) * (x ^ (t + s)) ^ σ) * E := by ring
        _ ≤ ((k : ℝ) + 1) * (1 + Real.log x) * (x ^ (1 - t) * (x ^ (t + s)) ^ σ) * E := by
            gcongr
    linarith
  linarith
