/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245k_smooth_sum`, Prove2Me theorem 10000e4b-f180-50e2-9097-bc59e889a79c
  https://prove2.me/theorems/10000e4b-f180-50e2-9097-bc59e889a79c
Submission 1e602cb3-976b-4d70-980e-328f3e7cd226 by vincentmele,
  submitted 2026-12-27 03:19 UTC, accepted 2026-12-27 03:20 UTC.
Statement by vincentmele, published 2026-12-27 03:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245k_smooth_sum`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

namespace P245KSmooth

private lemma geom_le (p : ℕ) (hp : 2 ≤ p) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have h1 : 1 / (p : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  calc ∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k ≤ ∑' k : ℕ, (1 / (p : ℝ)) ^ k :=
        (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun k _ => by positivity)
    _ = (1 - 1 / (p : ℝ))⁻¹ := tsum_geometric_of_lt_one h0 h1

open Classical in
private lemma smooth_aux (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ∈ T), (1 : ℝ) / n ≤
      ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ := by
  induction T using Finset.induction_on generalizing N with
  | empty =>
    have : (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty] at hn
      have : n.primeFactors = ∅ := by
        ext q; simp only [Finset.notMem_empty, iff_false]; exact fun hq => hn.2 q hq
      rw [Nat.primeFactors_eq_empty] at this
      rcases this with h | h
      · omega
      · simp [h]
    calc _ ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / n :=
          Finset.sum_le_sum_of_subset_of_nonneg this (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = _ := by simp
  | insert p T hpT ih =>
    have hp : p.Prime := hT p (Finset.mem_insert_self _ _)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpT]
    set F := (Finset.Icc 1 N).filter (fun n : ℕ => ∀ q ∈ n.primeFactors, q ∈ insert p T) with hF
    set F' := (Finset.Icc 1 N).filter (fun n : ℕ => ∀ q ∈ n.primeFactors, q ∈ T) with hF'
    let g : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ n.factorization p)
    have hinj : Set.InjOn g F := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq, hF] at ha hb
      have e1 := Nat.ordProj_mul_ordCompl_eq_self a p
      have e2 := Nat.ordProj_mul_ordCompl_eq_self b p
      simp only [g, Prod.mk.injEq] at hab
      calc a = p ^ a.factorization p * (a / p ^ a.factorization p) := e1.symm
        _ = p ^ b.factorization p * (b / p ^ b.factorization p) := by rw [hab.2, hab.1]
        _ = b := e2
    have hmaps : ∀ n ∈ F, g n ∈ (Finset.range (N + 1)) ×ˢ F' := by
      intro n hn
      simp only [hF, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hn2⟩, hnT⟩ := hn
      have hn0 : n ≠ 0 := by omega
      simp only [g, Finset.mem_product, Finset.mem_range, hF', Finset.mem_filter, Finset.mem_Icc]
      refine ⟨?_, ⟨Nat.ordCompl_pos p hn0, ?_⟩, ?_⟩
      · have := Nat.factorization_lt p hn0; omega
      · exact le_trans (Nat.ordCompl_le n p) hn2
      · intro q hq
        have hqn : q ∈ n.primeFactors :=
          Nat.primeFactors_mono (Nat.ordCompl_dvd n p) hn0 hq
        have hq1 := hnT q hqn
        rw [Finset.mem_insert] at hq1
        rcases hq1 with rfl | h
        · exfalso
          have hqp : q.Prime := (Nat.mem_primeFactors.1 hq).1
          exact Nat.not_dvd_ordCompl hqp hn0 (Nat.mem_primeFactors.1 hq).2.1
        · exact h
    have hsum : ∑ n ∈ F, (1 : ℝ) / n = ∑ y ∈ F.image g, (1 : ℝ) / ((p : ℝ) ^ y.1 * y.2) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      simp only [hF, Finset.mem_filter, Finset.mem_Icc] at hn
      have e1 := Nat.ordProj_mul_ordCompl_eq_self n p
      simp only [g]
      congr 1
      exact_mod_cast e1.symm
    calc ∑ n ∈ F, (1 : ℝ) / n = ∑ y ∈ F.image g, (1 : ℝ) / ((p : ℝ) ^ y.1 * y.2) := hsum
      _ ≤ ∑ y ∈ (Finset.range (N + 1)) ×ˢ F', (1 : ℝ) / ((p : ℝ) ^ y.1 * y.2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro y hy
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
            exact hmaps n hn
          · intro y _ _; positivity
      _ = (∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k) * ∑ m ∈ F', (1 : ℝ) / m := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun m _ => ?_))
          rw [one_div, one_div, one_div, mul_inv, inv_pow]
      _ ≤ (1 - 1 / (p : ℝ))⁻¹ * ∏ q ∈ T, (1 - 1 / (q : ℝ))⁻¹ := by
          apply mul_le_mul (geom_le p hp.two_le N) (ih hT' N) (Finset.sum_nonneg (fun _ _ => by positivity))
          have : (1 / (p : ℝ)) < 1 := by
            have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
            rw [div_lt_one (by linarith)]; linarith
          have := inv_nonneg.2 (sub_nonneg.2 this.le)
          exact this

end P245KSmooth

open P245KSmooth in
open Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245k_smooth_sum (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ∈ T), (1 : ℝ) / n ≤
      ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ :=
  smooth_aux T hT N
