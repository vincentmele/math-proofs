/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.kappa0_bounds`, Prove2Me theorem a596f99c-e8e0-5e80-a048-964f35093545
  https://prove2.me/theorems/a596f99c-e8e0-5e80-a048-964f35093545
Submission cf29aa34-8807-4737-b5cb-38433ef6bc2c by vincentmele,
  submitted 2026-12-27 02:04 UTC, accepted 2026-12-27 02:09 UTC.
Statement by vincentmele, published 2026-12-26 20:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:09 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_kappa0_bounds`;
  20 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245d_kappa_multipliable
import Theorems.Thm_L2MinusVanishing_p245d_kappa_prod_lo
import Theorems.Thm_L2MinusVanishing_p245d_kappa_prod_hi
import Theorems.Thm_L2MinusVanishing_p245d_euler_gamma

open L2MinusVanishing

namespace P245DK

/-- The factors of the product defining `κ₀`. -/
private noncomputable def Fk (ℓ : ℕ) : ℝ :=
  if ℓ.Prime ∧ 5 ≤ ℓ then (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) ^ 3 else 1

/-- `1 - Fk`. -/
private noncomputable def gk (ℓ : ℕ) : ℝ :=
  if ℓ.Prime ∧ 5 ≤ ℓ then (3 * (ℓ : ℝ) - 1) / ((ℓ : ℝ) - 1) ^ 3 else 0

private lemma hmult : Multipliable Fk := p245d_kappa_multipliable

private lemma Fk_eq (ℓ : ℕ) : Fk ℓ = 1 - gk ℓ := by
  unfold Fk gk
  by_cases h : ℓ.Prime ∧ 5 ≤ ℓ
  · rw [if_pos h, if_pos h]
    have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast h.2
    have hpos : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  · rw [if_neg h, if_neg h]; norm_num

private lemma gk_nonneg (ℓ : ℕ) : 0 ≤ gk ℓ := by
  unfold gk
  split_ifs with h
  · have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast h.2
    have : 0 < (ℓ : ℝ) - 1 := by linarith
    apply div_nonneg <;> [linarith; positivity]
  · exact le_rfl

private lemma Fk_pos (ℓ : ℕ) : 0 < Fk ℓ := by
  unfold Fk
  split_ifs with h
  · have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast h.2
    have : 0 < (ℓ : ℝ) - 1 := by linarith
    have : 0 < (ℓ : ℝ) - 3 := by linarith
    positivity
  · exact one_pos

private lemma Fk_le_one (ℓ : ℕ) : Fk ℓ ≤ 1 := by
  rw [Fk_eq]; linarith [gk_nonneg ℓ]

private lemma gk_le_one (ℓ : ℕ) : gk ℓ ≤ 1 := by
  have := Fk_pos ℓ; rw [Fk_eq] at this; linarith

/-- Weierstrass' inequality. -/
private lemma wei (t : Finset ℕ) : 1 - ∑ i ∈ t, gk i ≤ ∏ i ∈ t, Fk i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Fk_eq]
    have h1 : 0 ≤ 1 - gk a := by linarith [gk_le_one a]
    have h2 : 0 ≤ ∑ i ∈ s, gk i := Finset.sum_nonneg (fun i _ => gk_nonneg i)
    have h3 := mul_le_mul_of_nonneg_left ih h1
    nlinarith [gk_nonneg a]

private lemma gk_tele (m : ℕ) (hm : 3 ≤ m) : gk m ≤ 3 / ((m : ℝ) - 2) - 3 / ((m : ℝ) - 1) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 0 < (m : ℝ) - 2 := by linarith
  have h2 : 0 < (m : ℝ) - 1 := by linarith
  have key : 3 / ((m : ℝ) - 2) - 3 / ((m : ℝ) - 1) = 3 / (((m : ℝ) - 2) * ((m : ℝ) - 1)) := by
    field_simp; ring
  rw [key]
  unfold gk
  split_ifs with h
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos h2 (by linarith : (0 : ℝ) < m + 1)]
  · positivity

private lemma tele (L : ℕ) (_hL : 3 ≤ L) (N : ℕ) (hN : L ≤ N) :
    ∑ m ∈ Finset.Ico L N, (3 / ((m : ℝ) - 2) - 3 / ((m : ℝ) - 1)) =
      3 / ((L : ℝ) - 2) - 3 / ((N : ℝ) - 2) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih]
    have : ((N + 1 : ℕ) : ℝ) - 2 = (N : ℝ) - 1 := by push_cast; ring
    rw [this]; ring

private lemma tail (L : ℕ) (hL : 3 ≤ L) (t : Finset ℕ) (ht : ∀ m ∈ t, L ≤ m) :
    ∑ m ∈ t, gk m ≤ 3 / ((L : ℝ) - 2) := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  set N := max (t.sup id + 1) L with hN
  have hLN : L ≤ N := le_max_right _ _
  have hsub : t ⊆ Finset.Ico L N := by
    intro m hm
    rw [Finset.mem_Ico]
    refine ⟨ht m hm, ?_⟩
    have : m ≤ t.sup id := Finset.le_sup (f := id) hm
    have : t.sup id + 1 ≤ N := le_max_left _ _
    omega
  have hterm : ∀ m : ℕ, 3 ≤ m → 0 ≤ 3 / ((m : ℝ) - 2) - 3 / ((m : ℝ) - 1) := by
    intro m hm
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have : 3 / ((m : ℝ) - 1) ≤ 3 / ((m : ℝ) - 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith
  calc ∑ m ∈ t, gk m ≤ ∑ m ∈ t, (3 / ((m : ℝ) - 2) - 3 / ((m : ℝ) - 1)) :=
        Finset.sum_le_sum (fun m hm => gk_tele m (le_trans hL (ht m hm)))
    _ ≤ ∑ m ∈ Finset.Ico L N, (3 / ((m : ℝ) - 2) - 3 / ((m : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun m hm _ => hterm m (le_trans hL (Finset.mem_Ico.1 hm).1))
    _ = 3 / ((L : ℝ) - 2) - 3 / ((N : ℝ) - 2) := tele L hL N hLN
    _ ≤ 3 / ((L : ℝ) - 2) := by
        have : (0 : ℝ) < 3 / ((N : ℝ) - 2) := by
          have : (3 : ℝ) ≤ N := by exact_mod_cast le_trans hL hLN
          apply div_pos (by norm_num) (by linarith)
        linarith

private lemma tprod_lower (L : ℕ) (hL : 3 ≤ L) :
    (∏ ℓ ∈ Finset.range L, Fk ℓ) * (1 - 3 / ((L : ℝ) - 2)) ≤ ∏' ℓ, Fk ℓ := by
  classical
  refine ge_of_tendsto hmult.hasProd (Filter.eventually_atTop.2 ⟨Finset.range L, fun s hs => ?_⟩)
  have hsplit := Finset.prod_sdiff (f := Fk) hs
  rw [← hsplit]
  have hP : 0 ≤ ∏ ℓ ∈ Finset.range L, Fk ℓ := Finset.prod_nonneg (fun i _ => (Fk_pos i).le)
  have h1 := wei (s \ Finset.range L)
  have h2 := tail L hL (s \ Finset.range L) (fun m hm => by
    have := (Finset.mem_sdiff.1 hm).2
    rw [Finset.mem_range] at this; omega)
  have key : 1 - 3 / ((L : ℝ) - 2) ≤ ∏ x ∈ s \ Finset.range L, Fk x := by linarith
  calc (∏ ℓ ∈ Finset.range L, Fk ℓ) * (1 - 3 / ((L : ℝ) - 2))
      = (1 - 3 / ((L : ℝ) - 2)) * ∏ ℓ ∈ Finset.range L, Fk ℓ := mul_comm _ _
    _ ≤ (∏ x ∈ s \ Finset.range L, Fk x) * ∏ ℓ ∈ Finset.range L, Fk ℓ :=
        mul_le_mul_of_nonneg_right key hP

private lemma tprod_upper (L : ℕ) : ∏' ℓ, Fk ℓ ≤ ∏ ℓ ∈ Finset.range L, Fk ℓ := by
  classical
  refine le_of_tendsto hmult.hasProd (Filter.eventually_atTop.2 ⟨Finset.range L, fun s hs => ?_⟩)
  have hsplit := Finset.prod_sdiff (f := Fk) hs
  rw [← hsplit, mul_comm]
  have hP : 0 ≤ ∏ ℓ ∈ Finset.range L, Fk ℓ := Finset.prod_nonneg (fun i _ => (Fk_pos i).le)
  have h1 : ∏ i ∈ s \ Finset.range L, Fk i ≤ 1 :=
    Finset.prod_le_one (fun i _ => (Fk_pos i).le) (fun i _ => Fk_le_one i)
  calc (∏ i ∈ Finset.range L, Fk i) * ∏ i ∈ s \ Finset.range L, Fk i
      ≤ (∏ i ∈ Finset.range L, Fk i) * 1 := mul_le_mul_of_nonneg_left h1 hP
    _ = _ := mul_one _

private lemma lo_prod : (6351 / 10000 : ℝ) < ∏ ℓ ∈ Finset.range 8192, Fk ℓ := p245d_kappa_prod_lo

private lemma hi_prod : ∏ ℓ ∈ Finset.range 1024, Fk ℓ < 636 / 1000 := p245d_kappa_prod_hi

private lemma gamma_hi : Real.eulerMascheroniConstant < 57735 / 100000 := p245d_euler_gamma.2

private lemma gamma_lo : (57703 / 100000 : ℝ) < Real.eulerMascheroniConstant := p245d_euler_gamma.1

/-! ### Exponential -/

private lemma exp_hi : Real.exp (57735 / 100000) ≤ 178132 / 100000 := by
  have h := Real.exp_bound (x := (57735 / 100000 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (n := 10) (by norm_num)
  have h2 := (abs_sub_le_iff.1 h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  norm_num
  linarith

private lemma exp_lo : 31708 / 10000 ≤ Real.exp (1154 / 1000) := by
  have h := Real.sum_le_exp_of_nonneg (x := (1154 / 1000 : ℝ)) (by norm_num) 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  norm_num
  linarith

end P245DK

open P245DK in
theorem _root_.P2MRelease.sol_L2MinusVanishing_kappa0_bounds : (1.8 : ℝ) < kappa0 ∧ kappa0 < 1.81 := by
  have hk : kappa0 = 9 * Real.exp (-2 * Real.eulerMascheroniConstant) * ∏' ℓ, Fk ℓ := rfl
  rw [hk]
  have hE : 0 < Real.exp (-2 * Real.eulerMascheroniConstant) := Real.exp_pos _
  constructor
  · have hT : (6351 / 10000 : ℝ) * (1 - 3 / (8192 - 2)) ≤ ∏' ℓ, Fk ℓ := by
      have hlow := tprod_lower 8192 (by norm_num)
      have hP := lo_prod
      generalize (∏ ℓ ∈ Finset.range 8192, Fk ℓ) = P at hlow hP
      simp only [Nat.cast_ofNat] at hlow
      have : (6351 / 10000 : ℝ) * (1 - 3 / (8192 - 2)) ≤ P * (1 - 3 / (8192 - 2)) :=
        mul_le_mul_of_nonneg_right hP.le (by norm_num)
      linarith
    have hEx : 1 / (178132 / 100000 * (178132 / 100000)) ≤
        Real.exp (-2 * Real.eulerMascheroniConstant) := by
      have e1 : Real.exp (-(57735 / 100000 + 57735 / 100000)) ≤
          Real.exp (-2 * Real.eulerMascheroniConstant) :=
        Real.exp_le_exp.2 (by linarith [gamma_hi])
      refine le_trans ?_ e1
      rw [Real.exp_neg, Real.exp_add, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul exp_hi exp_hi (by positivity) (by norm_num)
    have := mul_le_mul hEx hT (by norm_num) hE.le
    nlinarith
  · have hT : ∏' ℓ, Fk ℓ ≤ 636 / 1000 := (tprod_upper 1024).trans hi_prod.le
    have hEx : Real.exp (-2 * Real.eulerMascheroniConstant) ≤ 1 / (31708 / 10000) := by
      have e1 : Real.exp (-2 * Real.eulerMascheroniConstant) ≤ Real.exp (-(1154 / 1000)) :=
        Real.exp_le_exp.2 (by linarith [gamma_lo])
      refine le_trans e1 ?_
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) exp_lo
    have hTp : 0 < ∏' ℓ, Fk ℓ := by
      have := tprod_lower 8192 (by norm_num)
      have hP := lo_prod
      generalize (∏ ℓ ∈ Finset.range 8192, Fk ℓ) = P at this hP
      simp only [Nat.cast_ofNat] at this
      have : (6351 / 10000 : ℝ) * (1 - 3 / (8192 - 2)) ≤ P * (1 - 3 / (8192 - 2)) :=
        mul_le_mul_of_nonneg_right hP.le (by norm_num)
      nlinarith
    have := mul_le_mul hEx hT hTp.le (by norm_num)
    nlinarith
