/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_perron`, Prove2Me theorem 5e80b9e8-41b5-5da0-a66a-f6d790c42083
  https://prove2.me/theorems/5e80b9e8-41b5-5da0-a66a-f6d790c42083
Submission 6bb021c1-b631-457f-b3f7-202cccca2a28 by vincentmele,
  submitted 2026-12-30 06:49 UTC, accepted 2026-12-30 06:51 UTC.
Statement by vincentmele, published 2026-12-30 06:48 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 06:51 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_perron`;
  14 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

/-!
# Perron's formula for the Riesz mean of order `k` of the ideal count

For `k ≥ 1`, `c > 1`, `y > 0`, with `s = c + i t`:
`(1/k!) ∑_{m ≤ y} τ_m (y - m)^k = (1/2π) ∫ y^{s+k} ζ_K(s) / (s (s+1) ⋯ (s+k)) dt`.
The kernel `u ↦ (1 - u)₊^k / k!` has Mellin transform `∑_i C(k,i)(-1)^i/(k!(s+i)) = 1/(s(s+1)⋯(s+k))`
(binomial expansion and `hasMellin_cpow_Ioc`; partial fractions by induction); Mellin inversion
(`mellinInv_mellin_eq`) at `u = m/y`, the Dirichlet series of `ζ_K`, and absolute convergence give the formula.
(The structure follows the order-one formula `LarsenShiftedCarmichael.p246o_perron`.)
-/

open Complex MeasureTheory Set NumberField nonZeroDivisors

namespace P246iPerron

/-- The product `s (s+1) ⋯ (s+k)`. -/
private noncomputable def Pr (k : ℕ) (s : ℂ) : ℂ := ∏ j ∈ Finset.range (k + 1), (s + (j : ℂ))

private lemma Pr_succ (k : ℕ) (s : ℂ) : Pr (k + 1) s = Pr k s * (s + ((k + 1 : ℕ) : ℂ)) := by
  unfold Pr; rw [Finset.prod_range_succ]

private lemma Pr_shift (k : ℕ) (s : ℂ) : Pr (k + 1) s = s * Pr k (s + 1) := by
  unfold Pr; rw [Finset.prod_range_succ']; push_cast; simp only [add_zero]; rw [mul_comm]
  congr 1; refine Finset.prod_congr rfl fun j _ => by ring

private lemma Pr_ne_zero (k : ℕ) {s : ℂ} (hs : 0 < s.re) : Pr k s ≠ 0 := by
  unfold Pr
  rw [Finset.prod_ne_zero_iff]
  intro j _ h
  have := congrArg Complex.re h
  simp at this
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

/-- Partial fractions: `∑_{i ≤ k} C(k,i)(-1)^i/(s+i) = k!/(s(s+1)⋯(s+k))`. -/
private lemma partial_fractions (k : ℕ) : ∀ s : ℂ, 0 < s.re →
    ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℂ) * (-1) ^ i) / (s + (i : ℂ)) = (k.factorial : ℂ) / Pr k s := by
  induction k with
  | zero =>
    intro s hs
    simp [Pr]
  | succ k ih =>
    intro s hs
    have hs1 : 0 < (s + 1).re := by simp; linarith
    -- P_{k+1}(s) = P_k(s) - P_k(s+1)
    have hP : ∑ i ∈ Finset.range (k + 1 + 1), (((k + 1).choose i : ℂ) * (-1) ^ i) / (s + (i : ℂ)) =
        ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℂ) * (-1) ^ i) / (s + (i : ℂ)) -
          ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℂ) * (-1) ^ i) / (s + 1 + (i : ℂ)) := by
      set f : ℕ → ℂ := fun i => (-1 : ℂ) ^ i / (s + (i : ℂ)) with hfdef
      have hf1 : ∀ i : ℕ, (-1 : ℂ) ^ (i + 1) / (s + ((i + 1 : ℕ) : ℂ)) = -((-1 : ℂ) ^ i / (s + 1 + (i : ℂ))) := by
        intro i; push_cast; rw [pow_succ]
        rw [show s + ((i : ℂ) + 1) = s + 1 + (i : ℂ) by ring]; ring
      have eL : ∑ i ∈ Finset.range (k + 1 + 1), (((k + 1).choose i : ℂ) * (-1) ^ i) / (s + (i : ℂ)) =
          f 0 + ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℂ) + (k.choose (j + 1) : ℂ)) * f (j + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_succ_succ, Nat.cast_add, hfdef, Nat.choose_zero_right, Nat.cast_one,
          one_mul, mul_div_assoc]
        ring
      have eR1 : ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℂ) * (-1) ^ i) / (s + (i : ℂ)) =
          f 0 + ∑ j ∈ Finset.range (k + 1), (k.choose (j + 1) : ℂ) * f (j + 1) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ (fun j => (k.choose (j + 1) : ℂ) * f (j + 1))]
        simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, hfdef, Nat.choose_zero_right,
          Nat.cast_one, one_mul, mul_div_assoc]
        ring
      have eR2 : ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℂ) * (-1) ^ i) / (s + 1 + (i : ℂ)) =
          -∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * f (j + 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hfdef]
        rw [hf1]; ring
      rw [eL, eR1, eR2, Finset.sum_congr rfl fun j _ => add_mul _ _ _, Finset.sum_add_distrib]
      ring
    rw [hP, ih s hs, ih (s + 1) hs1]
    have h1 := Pr_ne_zero k hs
    have h2 := Pr_ne_zero k hs1
    have hsk : s + ((k + 1 : ℕ) : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
    -- k!/Pr k s - k!/Pr k (s+1) = (k+1)!/Pr (k+1) s, using Pr (k+1) s = Pr k s (s+k+1) = s Pr k (s+1)
    have hA : Pr (k + 1) s = Pr k s * (s + ((k + 1 : ℕ) : ℂ)) := Pr_succ k s
    have hB : Pr (k + 1) s = s * Pr k (s + 1) := Pr_shift k s
    have hP0 : Pr (k + 1) s ≠ 0 := Pr_ne_zero (k + 1) hs
    rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) hP0]
    rw [Nat.factorial_succ]
    push_cast
    -- (k! Pr(s+1) - Pr(s) k!) Pr(k+1)(s) = (k+1) k! Pr(s) Pr(s+1)
    have key : Pr k (s + 1) * Pr (k + 1) s - Pr k s * Pr (k + 1) s = ((k : ℂ) + 1) * (Pr k s * Pr k (s + 1)) := by
      have e3 : Pr k (s + 1) * Pr (k + 1) s = Pr k (s + 1) * (Pr k s * (s + ((k + 1 : ℕ) : ℂ))) := by rw [hA]
      have e4 : Pr k s * Pr (k + 1) s = Pr k s * (s * Pr k (s + 1)) := by rw [hB]
      rw [e3, e4]; push_cast; ring
    linear_combination (k.factorial : ℂ) * key

/-- The Riesz kernel `u ↦ (1 - u)₊^k / k!`. -/
private noncomputable def kern (k : ℕ) (u : ℝ) : ℂ := (((max (1 - u) 0) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)

private lemma kern_continuous (k : ℕ) : Continuous (kern k) := by
  unfold kern; fun_prop

/-- On `(0, ∞)`, `kern k` is a finite combination of `t^i 1_{(0,1]}`. -/
private lemma kern_eqOn (k : ℕ) (hk : 1 ≤ k) : EqOn (kern k) (fun t => ∑ i ∈ Finset.range (k + 1),
    ((k.choose i : ℂ) * (-1) ^ i / (k.factorial : ℂ)) •
      indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ ((i : ℕ) : ℂ)) t) (Ioi 0) := by
  intro u hu
  simp only [kern]
  by_cases h : u ≤ 1
  · have hm : u ∈ Ioc (0 : ℝ) 1 := ⟨hu, h⟩
    simp only [indicator_of_mem hm, smul_eq_mul, Complex.cpow_natCast]
    rw [max_eq_left (by linarith)]
    push_cast
    rw [show (1 : ℂ) - (u : ℂ) = (-(u : ℂ)) + 1 by ring, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, neg_pow]
    ring
  · have hm : u ∉ Ioc (0 : ℝ) 1 := fun h' => h h'.2
    simp only [indicator_of_notMem hm, smul_zero, Finset.sum_const_zero]
    rw [max_eq_right (by linarith), zero_pow (by omega)]
    simp

private lemma kern_hasMellin (k : ℕ) (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (kern k) s (1 / Pr k s) := by
  have hg : ∀ i : ℕ, HasMellin (indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ ((i : ℕ) : ℂ))) s (1 / (s + i)) :=
    fun i => hasMellin_cpow_Ioc (i : ℂ) (by simp; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  -- convergence
  have hconv : MellinConvergent (fun t => ∑ i ∈ Finset.range (k + 1),
      ((k.choose i : ℂ) * (-1) ^ i / (k.factorial : ℂ)) •
        indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ ((i : ℕ) : ℂ)) t) s := by
    unfold MellinConvergent
    simp_rw [Finset.smul_sum]
    exact integrable_finsetSum _ fun i _ => ((hg i).1.const_smul _)
  have hmel : mellin (fun t => ∑ i ∈ Finset.range (k + 1),
      ((k.choose i : ℂ) * (-1) ^ i / (k.factorial : ℂ)) •
        indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ ((i : ℕ) : ℂ)) t) s = 1 / Pr k s := by
    unfold mellin
    simp_rw [Finset.smul_sum]
    rw [integral_finsetSum _ fun i _ => ((hg i).1.const_smul _)]
    have : ∀ i ∈ Finset.range (k + 1), ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) •
        (((k.choose i : ℂ) * (-1) ^ i / (k.factorial : ℂ)) •
          indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ ((i : ℕ) : ℂ)) t) =
        ((k.choose i : ℂ) * (-1) ^ i / (k.factorial : ℂ)) * (1 / (s + i)) := by
      intro i _
      have := (hasMellin_const_smul (hg i).1 ((k.choose i : ℂ) * (-1) ^ i / (k.factorial : ℂ))).2
      rw [(hg i).2, smul_eq_mul] at this
      rw [← this]
      unfold mellin
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only
    rw [Finset.sum_congr rfl this]
    have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have hpf := partial_fractions k s hs
    calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * (-1) ^ i / (k.factorial : ℂ) * (1 / (s + i))
        = (∑ i ∈ Finset.range (k + 1), ((k.choose i : ℂ) * (-1) ^ i) / (s + (i : ℂ))) / (k.factorial : ℂ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = 1 / Pr k s := by rw [hpf]; field_simp
  refine ⟨?_, ?_⟩
  · unfold MellinConvergent at hconv ⊢
    refine hconv.congr_fun ?_ measurableSet_Ioi
    intro u hu
    simp only [kern_eqOn k hk hu]
  · rw [← hmel]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro u hu
    simp only [kern_eqOn k hk hu]

/-- `‖1/(s(s+1)⋯(s+k))‖ ≤ (1 + t^2)^{-1}` on `Re s = c ≥ 1`, `k ≥ 1`. -/
private lemma norm_Pr_inv_le (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 1 ≤ c) (t : ℝ) :
    ‖1 / Pr k ((c : ℂ) + t * I)‖ ≤ (1 + t ^ 2)⁻¹ := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hge : ∀ j : ℕ, 1 ≤ ‖(c : ℂ) + t * I + (j : ℂ)‖ := by
    intro j
    have : (c : ℂ) + t * I + (j : ℂ) = ((c + j : ℝ) : ℂ) + t * I := by push_cast; ring
    rw [this, norm_add_mul_I]
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    apply Real.sqrt_le_sqrt
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have e1 : ‖(c : ℂ) + t * I‖ = √(c ^ 2 + t ^ 2) := norm_add_mul_I c t
  have e2 : ‖(c : ℂ) + t * I + ((1 : ℕ) : ℂ)‖ = √((c + 1) ^ 2 + t ^ 2) := by
    have : (c : ℂ) + t * I + ((1 : ℕ) : ℂ) = ((c + 1 : ℝ) : ℂ) + t * I := by push_cast; ring
    rw [this, norm_add_mul_I]
  have h1 : √(1 + t ^ 2) ≤ √(c ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h2 : √(1 + t ^ 2) ≤ √((c + 1) ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h0 : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : √(1 + t ^ 2) * √(1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt (by positivity)
  -- ‖Pr‖ ≥ ‖s‖ ‖s+1‖ ≥ 1 + t^2
  have hPr : 1 + t ^ 2 ≤ ‖Pr (k' + 1) ((c : ℂ) + t * I)‖ := by
    unfold Pr
    rw [norm_prod, Finset.prod_range_succ', Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero]
    have hrest : 1 ≤ ∏ i ∈ Finset.range k', ‖(c : ℂ) + t * I + ((i + 1 + 1 : ℕ) : ℂ)‖ := by
      have := Finset.prod_le_prod (s := Finset.range k') (f := fun _ => (1 : ℝ))
        (g := fun i => ‖(c : ℂ) + t * I + ((i + 1 + 1 : ℕ) : ℂ)‖) (fun _ _ => zero_le_one) (fun i _ => hge _)
      simpa using this
    rw [e1]
    have e2' : ‖(c : ℂ) + t * I + ((0 + 1 : ℕ) : ℂ)‖ = √((c + 1) ^ 2 + t ^ 2) := by
      simpa using e2
    rw [e2']
    calc 1 + t ^ 2 = √(1 + t ^ 2) * √(1 + t ^ 2) := hsq.symm
      _ ≤ √((c + 1) ^ 2 + t ^ 2) * √(c ^ 2 + t ^ 2) := mul_le_mul h2 h1 h0.le (by positivity)
      _ ≤ (∏ i ∈ Finset.range k', ‖(c : ℂ) + t * I + ((i + 1 + 1 : ℕ) : ℂ)‖) *
            √((c + 1) ^ 2 + t ^ 2) * √(c ^ 2 + t ^ 2) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) hrest
  rw [norm_div, norm_one, one_div]
  exact inv_anti₀ (by positivity) hPr

private lemma integrable_Pr_inv (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 1 ≤ c) :
    Integrable (fun t : ℝ => 1 / Pr k ((c : ℂ) + t * I)) := by
  refine integrable_inv_one_add_sq.mono' ?_ (Filter.Eventually.of_forall (norm_Pr_inv_le k hk hc))
  refine Continuous.aestronglyMeasurable ?_
  refine continuous_const.div ?_ (fun t => Pr_ne_zero k (by simp; linarith))
  unfold Pr; fun_prop

/-- Mellin inversion for the kernel. -/
private lemma kern_inv (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 1 ≤ c) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + t * I)) * (1 / Pr k ((c : ℂ) + t * I)) =
      (2 * Real.pi : ℝ) * kern k x := by
  have hre : ∀ t : ℝ, 0 < ((c : ℂ) + t * I).re := fun t => by simp; linarith
  have hM : ∀ t : ℝ, mellin (kern k) ((c : ℂ) + t * I) = 1 / Pr k ((c : ℂ) + t * I) :=
    fun t => (kern_hasMellin k hk (hre t)).2
  have hconv : MellinConvergent (kern k) (c : ℂ) := (kern_hasMellin k hk (by simp; linarith)).1
  have hvert : VerticalIntegrable (mellin (kern k)) c := by
    unfold VerticalIntegrable
    simp only [hM]
    exact integrable_Pr_inv k hk hc
  have := mellinInv_mellin_eq c (kern k) hx hconv hvert (kern_continuous k).continuousAt
  unfold mellinInv at this
  simp only [hM, smul_eq_mul] at this
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [← this, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel h2π,
    Complex.ofReal_one, one_mul]

variable (K : Type) [Field K] [NumberField K]

private lemma card_le_eq_sum (M : ℕ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ M} =
      ∑ m ∈ Finset.Icc 1 M, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} := by
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 M = Finset.Ioc 0 M from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (M.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

/-- The Dirichlet series of `τ` converges absolutely on `Re s > 1`. -/
private lemma summable_tau {c : ℝ} (hc : 1 < c) :
    Summable fun m : ℕ => ‖LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ))
      (c : ℂ) m‖ := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ))
      =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    have ht := (Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
    have hb : ∀ᶠ n : ℕ in Filter.atTop, (Nat.card {I : (Ideal (𝓞 K))⁰ //
        Ideal.absNorm (I : Ideal (𝓞 K)) ≤ ((n : ℕ) : ℝ)} : ℝ) / (n : ℝ) ≤ dedekindZeta_residue K + 1 := by
      have := ht.eventually (Iio_mem_nhds (lt_add_one (dedekindZeta_residue K)))
      filter_upwards [this] with n hn using hn.le
    refine Asymptotics.IsBigO.of_bound (dedekindZeta_residue K + 1) ?_
    filter_upwards [hb, Filter.eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity),
      abs_of_nonneg hn0'.le]
    have he : (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ ((n : ℕ) : ℝ)} : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ) := by
      rw [← Nat.cast_sum, ← card_le_eq_sum]
      congr 1
      exact Nat.card_congr (Equiv.subtypeEquivRight fun I => by
        rw [Nat.cast_le])
    rw [he] at hn
    rwa [div_le_iff₀ hn0'] at hn
  have hs := LSeriesSummable_of_sum_norm_bigO_and_nonneg (s := (c : ℂ)) hO (fun _ => by positivity)
    zero_le_one (by simpa using hc)
  have : Summable (LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ)) (c : ℂ)) := by
    exact hs
  exact this.norm

end P246iPerron

open P246iPerron in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_perron (K : Type) [Field K] [NumberField K] (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc : 1 < c)
    (y : ℝ) (hy : 0 < y) :
    ((∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) *
          (y - (m : ℝ)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (k : ℂ) + (t : ℂ) * Complex.I) *
        NumberField.dedekindZeta K ((c : ℂ) + (t : ℂ) * Complex.I) /
          ∏ j ∈ Finset.range (k + 1), ((c : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)) := by
  set τ' : ℕ → ℂ := fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ) with hτ'
  set S : ℝ → ℂ := fun t => (c : ℂ) + t * I with hS
  have hSre : ∀ t, (S t).re = c := fun t => by simp [hS]
  set W : ℝ → ℂ := fun t => 1 / Pr k (S t) with hW
  set F : ℕ → ℝ → ℂ := fun m t => LSeries.term τ' (S t) m * ((y : ℂ) ^ ((k : ℂ) + S t) * W t) with hF
  have hint : ∀ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (k : ℂ) + (t : ℂ) * Complex.I) *
      NumberField.dedekindZeta K ((c : ℂ) + (t : ℂ) * Complex.I) /
        ∏ j ∈ Finset.range (k + 1), ((c : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)) = ∑' m, F m t := by
    intro t
    simp only [hF]
    rw [tsum_mul_right]
    have : ∑' m, LSeries.term τ' (S t) m = NumberField.dedekindZeta K (S t) := rfl
    rw [this]
    simp only [hS, hW, Pr]
    rw [show (c : ℂ) + (k : ℂ) + (t : ℂ) * Complex.I = (k : ℂ) + ((c : ℂ) + t * I) by ring]
    rw [div_eq_mul_inv, one_div]
    ring
  have hyc : ∀ t, ‖(y : ℂ) ^ ((k : ℂ) + S t)‖ = y ^ ((k : ℝ) + c) := fun t => by
    rw [norm_cpow_eq_rpow_re_of_pos hy]; simp [hS]
  -- domination
  have hFle : ∀ m t, ‖F m t‖ ≤ (‖LSeries.term τ' (c : ℂ) m‖ * y ^ ((k : ℝ) + c)) * (1 + t ^ 2)⁻¹ := by
    intro m t
    simp only [hF, norm_mul, hyc]
    have h1 : ‖LSeries.term τ' (S t) m‖ = ‖LSeries.term τ' (c : ℂ) m‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hSre]; simp
    have h2 := norm_Pr_inv_le k hk hc.le t
    have h3 : 0 ≤ y ^ ((k : ℝ) + c) := by positivity
    rw [h1]
    calc ‖LSeries.term τ' (c : ℂ) m‖ * (y ^ ((k : ℝ) + c) * ‖W t‖)
        ≤ ‖LSeries.term τ' (c : ℂ) m‖ * (y ^ ((k : ℝ) + c) * (1 + t ^ 2)⁻¹) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h3) (norm_nonneg _)
      _ = _ := by ring
  have hFcont : ∀ m, Continuous (F m) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [hF, LSeries.term_zero, zero_mul]; exact continuous_const
    · have hSc : Continuous S := by simp only [hS]; fun_prop
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      simp only [hF, LSeries.term_of_ne_zero hm.ne', hW]
      refine Continuous.mul ?_ (Continuous.mul ((continuous_const.add hSc).const_cpow (Or.inl hy')) ?_)
      · refine continuous_const.div (hSc.const_cpow (Or.inl hm')) ?_
        intro t; exact Complex.cpow_ne_zero_iff.mpr (Or.inl hm')
      · refine continuous_const.div ?_ (fun t => Pr_ne_zero k (by rw [hSre]; linarith))
        unfold Pr; simp only [hS]; fun_prop
  have hFint : ∀ m, Integrable (F m) := fun m =>
    (integrable_inv_one_add_sq.const_mul _).mono'
      (hFcont m).aestronglyMeasurable (Filter.Eventually.of_forall (hFle m))
  have hFsum : Summable fun m => ∫ t, ‖F m t‖ := by
    have hs : Summable fun m : ℕ => ‖LSeries.term τ' (c : ℂ) m‖ * y ^ ((k : ℝ) + c) * Real.pi :=
      ((summable_tau K hc).mul_right _).mul_right Real.pi
    refine hs.of_nonneg_of_le (fun m => integral_nonneg fun t => norm_nonneg _) ?_
    intro m
    calc ∫ t, ‖F m t‖ ≤ ∫ t, (‖LSeries.term τ' (c : ℂ) m‖ * y ^ ((k : ℝ) + c)) * (1 + t ^ 2)⁻¹ :=
          integral_mono (hFint m).norm (integrable_inv_one_add_sq.const_mul _) (hFle m)
      _ = ‖LSeries.term τ' (c : ℂ) m‖ * y ^ ((k : ℝ) + c) * Real.pi := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]
  -- each integral
  have hFm : ∀ m : ℕ, ∫ t, F m t =
      if m = 0 then 0 else τ' m * ((y : ℂ) ^ (k : ℂ) * ((2 * Real.pi : ℝ) * kern k ((m : ℝ) / y))) := by
    intro m
    split_ifs with hm
    · subst hm; simp [hF]
    · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hx : 0 < (m : ℝ) / y := div_pos hmpos hy
      have hpt : ∀ t, F m t = τ' m * ((y : ℂ) ^ (k : ℂ) * ((((m : ℝ) / y : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) *
          (1 / Pr k ((c : ℂ) + t * I)))) := by
        intro t
        simp only [hF, LSeries.term_of_ne_zero hm, hW, hS]
        have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
        have hc' : ((((m : ℝ) / y : ℝ) : ℂ)) ^ (-((c : ℂ) + t * I)) =
            (y : ℂ) ^ ((c : ℂ) + t * I) / (m : ℂ) ^ ((c : ℂ) + t * I) := by
          rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hmpos.le
            (inv_nonneg.mpr hy.le), Complex.ofReal_inv, Complex.inv_cpow _ _ (by
              rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_pos.ne),
            Complex.cpow_neg, Complex.cpow_neg, inv_inv, Complex.ofReal_natCast]
          ring
        rw [hc', Complex.cpow_add _ _ hy0]
        ring
      simp only [hpt]
      rw [integral_const_mul, integral_const_mul, kern_inv k hk hc.le hx]
  rw [show (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (k : ℂ) + (t : ℂ) * Complex.I) *
        NumberField.dedekindZeta K ((c : ℂ) + (t : ℂ) * Complex.I) /
          ∏ j ∈ Finset.range (k + 1), ((c : ℂ) + (t : ℂ) * Complex.I + (j : ℂ))) =
      ∫ t, ∑' m, F m t from integral_congr_ae (Filter.Eventually.of_forall hint)]
  rw [← integral_tsum_of_summable_integral_norm hFint hFsum]
  simp only [hFm]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊y⌋₊)]
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmy : (m : ℝ) ≤ y := by
      have := (Finset.mem_Icc.mp hm).2
      exact le_trans (by exact_mod_cast this) (Nat.floor_le hy.le)
    rw [if_neg (by omega)]
    have hkr : kern k ((m : ℝ) / y) = (((((y - (m : ℝ)) ^ k / y ^ k) / (k.factorial : ℝ)) : ℝ) : ℂ) := by
      simp only [kern]
      rw [max_eq_left (by rw [sub_nonneg, div_le_one hy]; exact hmy), one_sub_div hy.ne', div_pow]
    rw [hkr]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hf : ((k.factorial : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    simp only [hτ']
    rw [Complex.cpow_natCast]
    push_cast
    field_simp
  · intro m hm
    by_cases h0 : m = 0
    · simp [h0]
    · rw [if_neg h0]
      have hgt : y < (m : ℝ) := by
        have : ⌊y⌋₊ < m := by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hm
          omega
        exact Nat.lt_of_floor_lt this
      have hkr : kern k ((m : ℝ) / y) = 0 := by
        simp only [kern]
        rw [max_eq_right]
        · simp [zero_pow (by omega : k ≠ 0)]
        · rw [sub_nonpos, le_div_iff₀ hy]; linarith
      rw [hkr]; simp
