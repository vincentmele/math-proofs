import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_p245k_decomp
import Theorems.Thm_L2MinusVanishing_sec6_step4_sifting_density
import Theorems.Thm_L2MinusVanishing_p245k_rsum
import Theorems.Thm_L2MinusVanishing_lemma_4_5_kappa_limit
import Theorems.Thm_L2MinusVanishing_kappa0_bounds

open L2MinusVanishing Filter Topology

namespace P245KMain

lemma tendsto_Lx : Tendsto Lx atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma VR_eq (w : ℝ) : VR (primesIcc5 w) = Vprod (((⌊w⌋₊ + 1 : ℕ)) : ℝ) := by
  unfold VR Vprod primesIcc5
  have hc : ⌈(((⌊w⌋₊ + 1 : ℕ)) : ℝ)⌉₊ = ⌊w⌋₊ + 1 := Nat.ceil_natCast _
  rw [hc]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by omega, h3, h1, by exact_mod_cast (by omega : ℓ < ⌊w⌋₊ + 1)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have : ℓ < ⌊w⌋₊ + 1 := by exact_mod_cast h4
    exact ⟨⟨h3, by omega⟩, h2⟩

lemma tendsto_VL : Tendsto (fun w : ℝ => VR (primesIcc5 w) * Real.log w ^ 2) atTop (𝓝 kappa0) := by
  have hz : Tendsto (fun w : ℝ => (((⌊w⌋₊ + 1 : ℕ)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun w : ℝ => Nat.le_succ ⌊w⌋₊) tendsto_nat_floor_atTop)
  have h1 : Tendsto (fun w : ℝ => Real.log (((⌊w⌋₊ + 1 : ℕ)) : ℝ) ^ 2 * Vprod (((⌊w⌋₊ + 1 : ℕ)) : ℝ))
      atTop (𝓝 kappa0) := lemma_4_5_kappa_limit.comp hz
  have hwl : Tendsto (fun w : ℝ => w * Real.log w) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  have hup : Tendsto (fun w : ℝ => 1 + 1 / (w * Real.log w)) atTop (𝓝 1) := by
    have := (tendsto_inv_atTop_zero.comp hwl)
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add this
  have hs : Tendsto (fun w : ℝ => Real.log (((⌊w⌋₊ + 1 : ℕ)) : ℝ) / Real.log w) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with w hw
      have hlw : 0 < Real.log w := Real.log_pos hw
      rw [le_div_iff₀ hlw, one_mul]
      apply Real.log_le_log (by linarith)
      have := Nat.lt_floor_add_one w
      push_cast; linarith
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with w hw
      have hlw : 0 < Real.log w := Real.log_pos hw
      rw [div_le_iff₀ hlw]
      have h1 : Real.log (((⌊w⌋₊ + 1 : ℕ)) : ℝ) ≤ Real.log (w + 1) := by
        apply Real.log_le_log (by positivity)
        have := Nat.floor_le (by linarith : (0 : ℝ) ≤ w)
        push_cast; linarith
      have h2 : Real.log (w + 1) ≤ Real.log w + 1 / w := by
        have := Real.log_le_sub_one_of_pos (show 0 < (w + 1) / w by positivity)
        rw [Real.log_div (by linarith) (by linarith)] at this
        have e : (w + 1) / w - 1 = 1 / w := by field_simp; ring
        linarith
      have e : (1 + 1 / (w * Real.log w)) * Real.log w = Real.log w + 1 / w := by
        field_simp
      rw [e]; linarith
  have hs2 : Tendsto (fun w : ℝ => (Real.log (((⌊w⌋₊ + 1 : ℕ)) : ℝ) / Real.log w) ^ 2) atTop (𝓝 1) := by
    simpa using hs.pow 2
  have := h1.div hs2 (by norm_num)
  simp only [div_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with w hw
  have hlw : 0 < Real.log w := Real.log_pos hw
  have hz2 : (2 : ℝ) ≤ (((⌊w⌋₊ + 1 : ℕ)) : ℝ) := by
    have : 1 ≤ ⌊w⌋₊ := Nat.le_floor (by norm_num; linarith)
    have : (2 : ℕ) ≤ ⌊w⌋₊ + 1 := by omega
    exact_mod_cast this
  have hlz : 0 < Real.log (((⌊w⌋₊ + 1 : ℕ)) : ℝ) := Real.log_pos (by linarith)
  rw [VR_eq]
  simp only [Pi.div_apply]
  field_simp

lemma tendsto_L2 : Tendsto (fun L : ℝ => (L - 3 * Real.log L - 3 * Real.log (Real.log L)) / L) atTop (𝓝 1) := by
  have h1 : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h2 : Tendsto (fun L : ℝ => Real.log (Real.log L) / L) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with L hL
      have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
      have : 1 ≤ Real.log L := by
        have := Real.log_le_log (Real.exp_pos _) hL
        rwa [Real.log_exp] at this
      exact div_nonneg (Real.log_nonneg this) hL0.le
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
      have hL0 : 0 < L := by linarith
      apply div_le_div_of_nonneg_right _ hL0.le
      have := Real.log_le_sub_one_of_pos (Real.log_pos hL)
      linarith
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul 3)).sub (h2.const_mul 3)
  simp only [mul_zero, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  field_simp

lemma tendsto_Lratio : Tendsto (fun L : ℝ => L / Real.log L ^ 2) atTop atTop := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hpos : ∀ᶠ L : ℝ in atTop, 0 < Real.log L ^ 2 / (1 * L + 0) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    have := Real.log_pos hL
    simp only [one_mul, add_zero]; positivity
  have h' : Tendsto (fun L : ℝ => Real.log L ^ 2 / (1 * L + 0)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h, hpos⟩
  have := tendsto_inv_nhdsGT_zero.comp h'
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  simp only [Function.comp, one_mul, add_zero, inv_div]

lemma exp_le_third (A a K : ℝ) (hK : 0 < K) (h : A + Real.log (3 * K) ≤ a) :
    K * Real.exp (-a) ≤ Real.exp (-A) / 3 := by
  have h1 : Real.exp (-a) ≤ Real.exp (-A - Real.log (3 * K)) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-A - Real.log (3 * K)) = Real.exp (-A) / (3 * K) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log (3 * K)), Real.exp_log (by positivity)]
    rw [Real.exp_neg A]
    field_simp
  rw [h2] at h1
  calc K * Real.exp (-a) ≤ K * (Real.exp (-A) / (3 * K)) := mul_le_mul_of_nonneg_left h1 hK.le
    _ = Real.exp (-A) / 3 := by field_simp

lemma V1count_le (x : ℝ) (hx : 0 ≤ x) : (V1count x : ℝ) ≤ x := by
  classical
  unfold V1count
  have h1 : ((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ => 1 < n ∧ ¬ n.Prime ∧ n % 12 = 1 ∧ L2minus n ≠ 0).card
      ≤ ⌊x⌋₊ := by
    refine le_trans (Finset.card_filter_le _ _) ?_
    simp
  calc ((_ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ x := Nat.floor_le hx

end P245KMain

open P245KMain in
open Classical in
theorem solution (δ : ℝ) (hδ : 0 < δ) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (V1count x : ℝ) ≤ x * Real.exp (-(1 - 2 * δ) * (kappa0 / 2) *
        (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2)) := by
  obtain ⟨hk1, hk2⟩ := kappa0_bounds
  have hk0 : 0 < kappa0 := by linarith
  by_cases hδ2 : 1 / 2 ≤ δ
  · refine ⟨Real.exp (Real.exp 1), fun x hx => ?_⟩
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hlogx : Real.exp 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx
      rwa [Real.log_exp] at this
    have hL : 1 ≤ Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos _) hlogx
      rwa [Real.log_exp] at this
    have hnn : 0 ≤ Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg _)
    have h1 : 1 ≤ Real.exp (-(1 - 2 * δ) * (kappa0 / 2) *
        (Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ^ 2)) := by
      apply Real.one_le_exp
      have : 0 ≤ -(1 - 2 * δ) := by linarith
      positivity
    calc (V1count x : ℝ) ≤ x := V1count_le x hx0.le
      _ = x * 1 := (mul_one x).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hx0.le
  push Not at hδ2
  obtain ⟨B, x₀, hdec⟩ := p245k_decomp
  obtain ⟨η, hη, x₄, h4⟩ := sec6_step4_sifting_density
  obtain ⟨w₁, hrs⟩ := p245k_rsum
  set c₀ : ℝ := (1 - 2 * δ) * (kappa0 / 2) with hc₀
  have hc₀pos : 0 < c₀ := by rw [hc₀]; have : 0 < 1 - 2 * δ := by linarith
                             positivity
  set K : ℝ := |B| * Real.exp 1 + 1 with hKdef
  have hKpos : 0 < K := by positivity
  set M : ℝ := Real.log (3 * K) with hM
  -- the three asymptotic conditions
  have hgtend : Tendsto (fun x : ℝ => (1 / 2 * (1 - δ) * (1 - η x) *
      (VR (primesIcc5 (Lx x)) * Real.log (Lx x) ^ 2) *
      ((Lx x - 3 * Real.log (Lx x) - 3 * Real.log (Real.log (Lx x))) / Lx x) - c₀))
      atTop (𝓝 (1 / 2 * (1 - δ) * (1 - 0) * kappa0 * 1 - c₀)) := by
    have a1 : Tendsto (fun x : ℝ => 1 - η x) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hη
    have a2 : Tendsto (fun x : ℝ => VR (primesIcc5 (Lx x)) * Real.log (Lx x) ^ 2) atTop (𝓝 kappa0) :=
      tendsto_VL.comp tendsto_Lx
    have a3 : Tendsto (fun x : ℝ => (Lx x - 3 * Real.log (Lx x) - 3 * Real.log (Real.log (Lx x))) / Lx x)
        atTop (𝓝 1) := tendsto_L2.comp tendsto_Lx
    exact ((((tendsto_const_nhds (x := (1 / 2 * (1 - δ) : ℝ))).mul a1).mul a2).mul a3).sub tendsto_const_nhds
  have hglim : (1 / 2 * (1 - δ) * (1 - 0) * kappa0 * 1 - c₀) = δ * kappa0 / 2 := by
    rw [hc₀]; ring
  have hgpos : 0 < δ * kappa0 / 2 := by positivity
  have hc1 : Tendsto (fun x : ℝ => (Lx x / Real.log (Lx x) ^ 2) *
      (1 / 2 * (1 - δ) * (1 - η x) * (VR (primesIcc5 (Lx x)) * Real.log (Lx x) ^ 2) *
      ((Lx x - 3 * Real.log (Lx x) - 3 * Real.log (Real.log (Lx x))) / Lx x) - c₀)) atTop atTop := by
    rw [hglim] at hgtend
    exact (tendsto_Lratio.comp tendsto_Lx).atTop_mul_pos hgpos hgtend
  have hc3 : Tendsto (fun L : ℝ => L * (δ - c₀ / Real.log L ^ 2)) atTop atTop := by
    have h0 : Tendsto (fun L : ℝ => c₀ / Real.log L ^ 2) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop (two_ne_zero (α := ℕ))).comp Real.tendsto_log_atTop
      have h2 := this.inv_tendsto_atTop
      simpa [div_eq_mul_inv] using h2.const_mul c₀
    have h1 : Tendsto (fun L : ℝ => δ - c₀ / Real.log L ^ 2) atTop (𝓝 δ) := by
      simpa using (tendsto_const_nhds (x := δ)).sub h0
    exact tendsto_id.atTop_mul_pos hδ h1
  have hev : ∀ᶠ x : ℝ in atTop, x₀ ≤ x ∧ x₄ ≤ x ∧ w₁ ≤ Lx x ∧ Real.exp 5 ≤ Lx x ∧ η x < 1 / 2 ∧
      1 / 2 < (Lx x - 3 * Real.log (Lx x) - 3 * Real.log (Real.log (Lx x))) / Lx x ∧
      M ≤ (Lx x / Real.log (Lx x) ^ 2) *
        (1 / 2 * (1 - δ) * (1 - η x) * (VR (primesIcc5 (Lx x)) * Real.log (Lx x) ^ 2) *
        ((Lx x - 3 * Real.log (Lx x) - 3 * Real.log (Real.log (Lx x))) / Lx x) - c₀) ∧
      M + 1 ≤ Lx x * (δ - c₀ / Real.log (Lx x) ^ 2) ∧
      5 * (c₀ + Real.log 3) + 1 ≤ Lx x := by
    refine (eventually_ge_atTop x₀).and ((eventually_ge_atTop x₄).and ?_)
    refine ((tendsto_Lx.eventually_ge_atTop w₁)).and (((tendsto_Lx.eventually_ge_atTop (Real.exp 5))).and ?_)
    refine ((hη.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and ?_)
    refine (((tendsto_L2.comp tendsto_Lx).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).and ?_)
    refine ((hc1.eventually_ge_atTop M).and (((hc3.comp tendsto_Lx).eventually_ge_atTop (M + 1)).and ?_))
    exact tendsto_Lx.eventually_ge_atTop _
  obtain ⟨x₅, hx₅⟩ := eventually_atTop.1 hev
  refine ⟨max (max x₅ 2) (Real.exp (Real.exp 1)), fun x hx => ?_⟩
  have hx5 : x₅ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (Real.exp 1) ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx0', hx4', hw1, hL5, hη2, hL2, hc1', hc3', hLbig⟩ := hx₅ x hx5
  have hV := hdec x hx0'
  have hxpos : 1 < x := by
    have : (1 : ℝ) < Real.exp (Real.exp 1) := Real.one_lt_exp_iff.2 (Real.exp_pos _)
    linarith
  have hx0 : 0 < x := by linarith
  set L := Lx x with hLdef
  have hE5 : (140 : ℝ) ≤ Real.exp 5 := by
    have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have h := Real.exp_one_gt_d9
    rw [this]
    have h2 : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    norm_num at h2; linarith
  have hL140 : 140 ≤ L := le_trans hE5 hL5
  have hL0 : 0 < L := by linarith
  have hlogL : 5 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hL5
    rwa [Real.log_exp] at this
  have hlog2 : 1 ≤ Real.log L ^ 2 := by nlinarith only [hlogL]
  have hlogpos : 0 < Real.log L ^ 2 := by linarith
  set L'' := L - 3 * Real.log L - 3 * Real.log (Real.log L) with hL''
  have hL''pos : 0 < L'' := by
    have := (lt_div_iff₀ hL0).1 hL2
    linarith only [this, hL0]
  set ηx := η x with hηx
  set c := (1 - ηx) * L'' with hcdef
  have hc0 : 0 ≤ c := by
    have : 0 ≤ 1 - ηx := by linarith
    positivity
  have hy1 : y1 x = L ^ 2 := rfl
  have hy15 : 5 ≤ y1 x := by rw [hy1]; nlinarith only [hL140]
  have hLy : L ≤ y1 x := by rw [hy1]; nlinarith only [hL140]
  -- a and A
  set a : ℝ := 1 / 2 * (1 - δ) * (1 - ηx) * VR (primesIcc5 L) * L'' with ha
  set A : ℝ := c₀ * (L / Real.log L ^ 2) with hA
  have heq : (L / Real.log L ^ 2) *
      (1 / 2 * (1 - δ) * (1 - ηx) * (VR (primesIcc5 L) * Real.log L ^ 2) * (L'' / L) - c₀) = a - A := by
    rw [ha, hA]; field_simp
  have hcA : A + M ≤ a := by linarith only [hc1', heq]
  have hcA3 : A + M + 1 ≤ δ * L := by
    have e : L * (δ - c₀ / Real.log L ^ 2) = δ * L - A := by rw [hA]; field_simp
    linarith only [hc3', e]
  have hAle : A ≤ c₀ * L := by
    rw [hA]
    apply mul_le_mul_of_nonneg_left _ hc₀pos.le
    rw [div_le_iff₀ hlogpos]; nlinarith only [hlog2, hL0]
  have hcL : Real.log 3 ≤ L ^ 3 / 5 - A := by
    have h3 : 5 * c₀ * L + 5 * Real.log 3 ≤ L ^ 3 := by
      have hL1 : 1 ≤ L := by linarith only [hL140]
      have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have h2 : 5 * (c₀ + Real.log 3) ≤ L ^ 2 := by nlinarith only [hLbig, hL1]
      have h3a : L * (5 * (c₀ + Real.log 3)) ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left h2 hL0.le
      have h3b : 5 * Real.log 3 ≤ L * (5 * Real.log 3) := by nlinarith only [hL1, hlog3]
      nlinarith only [h3a, h3b]
    linarith only [h3, hAle]
  -- Step 2: the sum over R
  have hπ : ∀ R ∈ (primesIcc5 (y1 x)).powerset,
      rhoR (y1 x) R * ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ)) ≤
        rhoR (y1 x) R * (Real.exp 1 * Real.exp (-(1 / 2) * VR R * c)) := by
    intro R hR
    have hRs := Finset.mem_powerset.1 hR
    have hρ : 0 ≤ rhoR (y1 x) R := by
      unfold rhoR
      apply mul_nonneg
      · exact Finset.prod_nonneg (fun ℓ _ => by positivity)
      · apply Finset.prod_nonneg
        intro ℓ hℓ
        have hmem := (Finset.mem_sdiff.1 hℓ).1
        unfold primesIcc5 at hmem
        rw [Finset.mem_filter, Finset.mem_Icc] at hmem
        have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast hmem.1.1
        have : 1 / (ℓ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
    apply mul_le_mul_of_nonneg_left _ hρ
    set S' := (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R) with hS'
    have hs : -1 + (1 / 2) * VR R * (1 - ηx) * L'' ≤ ∑ p ∈ S', (1 : ℝ) / p := h4 x hx4' R hRs
    have hprod : ∏ p ∈ S', (1 - 1 / (p : ℝ)) ≤ Real.exp (-(∑ p ∈ S', (1 : ℝ) / p)) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      apply Finset.prod_le_prod
      · intro p hp
        rw [hS', Finset.mem_filter] at hp
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
        have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      · intro p _
        have := Real.add_one_le_exp (-(1 / (p : ℝ)))
        linarith
    refine le_trans hprod ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (1 / 2 : ℝ) * VR R * (1 - ηx) * L'' = (1 / 2) * VR R * c := by rw [hcdef]; ring
    linarith only [hs, this]
  have hsumR : ∑ R ∈ (primesIcc5 (y1 x)).powerset, rhoR (y1 x) R *
        ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ)) ≤
      Real.exp 1 * ∑ R ∈ (primesIcc5 (y1 x)).powerset, rhoR (y1 x) R * Real.exp (-(1 / 2) * VR R * c) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum hπ) (le_of_eq (Finset.sum_congr rfl (fun R _ => by ring)))
  -- Step 3: Chernoff
  have hrs' := hrs (y1 x) L δ c hy15 hw1 hLy hδ (by linarith) hc0
  have hexpa : -(1 / 2) * (1 - δ) * VR (primesIcc5 L) * c = -a := by rw [ha, hcdef]; ring
  rw [hexpa] at hrs'
  -- the sum S ≥ 0
  have hSnn : 0 ≤ ∑ R ∈ (primesIcc5 (y1 x)).powerset, rhoR (y1 x) R *
        ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ)) := by
    apply Finset.sum_nonneg
    intro R hR
    apply mul_nonneg
    · unfold rhoR
      apply mul_nonneg
      · exact Finset.prod_nonneg (fun ℓ _ => by positivity)
      · apply Finset.prod_nonneg
        intro ℓ hℓ
        have hmem := (Finset.mem_sdiff.1 hℓ).1
        unfold primesIcc5 at hmem
        rw [Finset.mem_filter, Finset.mem_Icc] at hmem
        have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast hmem.1.1
        have : 1 / (ℓ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
    · apply Finset.prod_nonneg
      intro p hp
      rw [Finset.mem_filter] at hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
      have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
  set S := ∑ R ∈ (primesIcc5 (y1 x)).powerset, rhoR (y1 x) R *
        ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ)) with hSdef
  -- the three exponential bounds
  have e1 : Real.exp (-(L ^ 3 / 5)) ≤ Real.exp (-A) / 3 := by
    have := exp_le_third A (L ^ 3 / 5) 1 one_pos (by rw [mul_one]; linarith only [hcL])
    simpa using this
  have e2 : K * Real.exp (-a) ≤ Real.exp (-A) / 3 := exp_le_third A a K hKpos hcA
  have e3 : K * Real.exp (-(δ * L - 1)) ≤ Real.exp (-A) / 3 := exp_le_third A (δ * L - 1) K hKpos (by have h := hcA3; rw [hM] at h; linarith only [h])
  have hB : B * x * S ≤ |B| * x * S := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) hx0.le) hSnn
  have hBe : |B| * Real.exp 1 ≤ K := by rw [hKdef]; linarith only
  have hexp1 : Real.exp (1 - δ * L) = Real.exp (-(δ * L - 1)) := by congr 1; ring
  have hfinal : (V1count x : ℝ) ≤ x * Real.exp (-A) := by
    calc (V1count x : ℝ) ≤ x * Real.exp (-(L ^ 3) / 5) + B * x * S := hV
      _ ≤ x * Real.exp (-(L ^ 3) / 5) + |B| * x * S := add_le_add le_rfl hB
      _ ≤ x * Real.exp (-(L ^ 3) / 5) + |B| * x * (Real.exp 1 * (Real.exp (-a) + Real.exp (1 - δ * L))) := by
          have h1 : S ≤ Real.exp 1 * (Real.exp (-a) + Real.exp (1 - δ * L)) :=
            le_trans hsumR (mul_le_mul_of_nonneg_left hrs' (Real.exp_pos _).le)
          have h0 : 0 ≤ |B| * x := mul_nonneg (abs_nonneg _) hx0.le
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 h0)
      _ = x * (Real.exp (-(L ^ 3 / 5)) + ((|B| * Real.exp 1) * Real.exp (-a) +
            (|B| * Real.exp 1) * Real.exp (-(δ * L - 1)))) := by
          rw [hexp1]; rw [show -(L ^ 3) / 5 = -(L ^ 3 / 5) by ring]; ring
      _ ≤ x * (Real.exp (-A) / 3 + (Real.exp (-A) / 3 + Real.exp (-A) / 3)) := by
          apply mul_le_mul_of_nonneg_left _ hx0.le
          have hb1 : (|B| * Real.exp 1) * Real.exp (-a) ≤ K * Real.exp (-a) :=
            mul_le_mul_of_nonneg_right hBe (Real.exp_pos _).le
          have hb2 : (|B| * Real.exp 1) * Real.exp (-(δ * L - 1)) ≤ K * Real.exp (-(δ * L - 1)) :=
            mul_le_mul_of_nonneg_right hBe (Real.exp_pos _).le
          linarith
      _ = x * Real.exp (-A) := by ring
  have hexpeq : -(1 - 2 * δ) * (kappa0 / 2) * (L / Real.log L ^ 2) = -A := by
    rw [hA, hc₀]; ring
  show (V1count x : ℝ) ≤ x * Real.exp (-(1 - 2 * δ) * (kappa0 / 2) * (L / Real.log L ^ 2))
  rw [hexpeq]
  exact hfinal
