/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.weight_lemma`, Prove2Me theorem abf7b45a-39ed-5c67-b73a-afb5c9530c8d
  https://prove2.me/theorems/abf7b45a-39ed-5c67-b73a-afb5c9530c8d
Submission 70c37f0c-8fbd-427a-9247-58a87d95851c by vincentmele,
  submitted 2026-12-23 07:17 UTC, accepted 2026-12-23 07:18 UTC.
Statement by vincentmele, published 2026-12-22 21:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:18 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_weight_lemma`;
  55 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



namespace WeightLemma
open MeasureTheory Set
open scoped FourierTransform Convolution

private lemma abs_sinc_le_inv {t : ℝ} (ht : t ≠ 0) : |Real.sinc t| ≤ 1 / |t| := by
  rw [Real.sinc_of_ne_zero ht, abs_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (abs_nonneg t)

private lemma factorial_le_stirling (j : ℕ) (hj : 1 ≤ j) :
    (j.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt j * ((j : ℝ) / Real.exp 1) ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have h1 : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one] at h1
  have hpos : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    positivity
  unfold Stirling.stirlingSeq at h1
  rw [div_le_iff₀ hpos] at h1
  have h2 : Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) =
      Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  rw [← h2]; exact h1

private lemma fact_ratio_le (J : ℝ) (hJ : 1 ≤ J) :
    ((⌊J⌋₊.factorial : ℝ) ^ 2) / J ^ (2 * ⌊J⌋₊) ≤ Real.exp 4 * J * Real.exp (-2 * J) := by
  set j := ⌊J⌋₊ with hj
  have hj1 : 1 ≤ j := Nat.le_floor (by simpa using hJ)
  have hjJ : (j : ℝ) ≤ J := Nat.floor_le (by linarith)
  have hJj : J < j + 1 := Nat.lt_floor_add_one J
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hJpos : 0 < J := by linarith
  set δ := J - j with hδ
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ < 1 := by linarith
  have hst := factorial_le_stirling j hj1
  -- q := j!/J^j ≤ e^2 √J e^{-J}
  have hq : (j.factorial : ℝ) / J ^ j ≤ Real.exp 2 * Real.sqrt J * Real.exp (-J) := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : ((j : ℝ) / Real.exp 1) ^ j = (j : ℝ) ^ j * Real.exp (-(j : ℝ)) := by
      rw [div_pow, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
      simp
    have e2 : ((j : ℝ) / J) ^ j ≤ Real.exp (1 - δ) := by
      have h3 : (j : ℝ) / J ≤ Real.exp ((j : ℝ) / J - 1) := by
        have := Real.add_one_le_exp ((j : ℝ) / J - 1); linarith
      calc ((j : ℝ) / J) ^ j ≤ (Real.exp ((j : ℝ) / J - 1)) ^ j :=
            pow_le_pow_left₀ (by positivity) h3 j
        _ = Real.exp (j * ((j : ℝ) / J - 1)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (1 - δ) := by
            apply Real.exp_le_exp.mpr
            have : (j : ℝ) * ((j : ℝ) / J - 1) = -δ + δ ^ 2 / J := by
              rw [hδ]; field_simp; ring
            rw [this]
            have : δ ^ 2 / J ≤ 1 := by
              rw [div_le_one hJpos]; nlinarith
            linarith
    have e3 : (j.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt J * ((j : ℝ) ^ j * Real.exp (-(j : ℝ))) := by
      rw [← e1]
      refine hst.trans ?_
      have : Real.sqrt (j : ℝ) ≤ Real.sqrt J := Real.sqrt_le_sqrt hjJ
      have := mul_le_mul_of_nonneg_left this (Real.exp_pos 1).le
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have e4 : ((j : ℝ) ^ j) = ((j : ℝ) / J) ^ j * J ^ j := by
      rw [div_pow]; field_simp
    calc (j.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt J * ((j : ℝ) ^ j * Real.exp (-(j : ℝ))) := e3
      _ = Real.exp 1 * Real.sqrt J * (((j : ℝ) / J) ^ j * Real.exp (-(j : ℝ))) * J ^ j := by
          rw [e4]; ring
      _ ≤ Real.exp 1 * Real.sqrt J * (Real.exp (1 - δ) * Real.exp (-(j : ℝ))) * J ^ j := by
          gcongr
      _ = Real.exp 2 * Real.sqrt J * Real.exp (-J) * J ^ j := by
          have : Real.exp 1 * (Real.exp (1 - δ) * Real.exp (-(j : ℝ))) =
              Real.exp 2 * Real.exp (-J) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hδ]; ring
          calc _ = Real.sqrt J * (Real.exp 1 * (Real.exp (1 - δ) * Real.exp (-(j : ℝ)))) * J ^ j := by ring
            _ = _ := by rw [this]; ring
  have hq0 : 0 ≤ (j.factorial : ℝ) / J ^ j := by positivity
  have : ((j.factorial : ℝ) ^ 2) / J ^ (2 * j) = ((j.factorial : ℝ) / J ^ j) ^ 2 := by
    rw [div_pow, ← pow_mul, mul_comm j 2]
  rw [this]
  calc ((j.factorial : ℝ) / J ^ j) ^ 2 ≤ (Real.exp 2 * Real.sqrt J * Real.exp (-J)) ^ 2 :=
        pow_le_pow_left₀ hq0 hq 2
    _ = Real.exp 4 * J * Real.exp (-2 * J) := by
        have h5 : Real.sqrt J ^ 2 = J := Real.sq_sqrt hJpos.le
        have h6 : Real.exp 2 ^ 2 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        have h7 : Real.exp (-J) ^ 2 = Real.exp (-2 * J) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        calc (Real.exp 2 * Real.sqrt J * Real.exp (-J)) ^ 2
            = Real.exp 2 ^ 2 * Real.sqrt J ^ 2 * Real.exp (-J) ^ 2 := by ring
          _ = _ := by rw [h5, h6, h7]

private lemma prod_abs_le (J : ℝ) (hJ : 1 ≤ J) (s : ℕ → ℝ) (hs : ∀ j, |s j| ≤ 1)
    (hs2 : ∀ j, j + 1 ≤ ⌊J⌋₊ → |s j| ≤ (((j : ℝ) + 1) ^ 2) / J ^ 2) (n : ℕ) (hn : ⌊J⌋₊ ≤ n) :
    ∏ j ∈ Finset.range n, |s j| ≤ ((⌊J⌋₊.factorial : ℝ) ^ 2) / J ^ (2 * ⌊J⌋₊) := by
  set j0 := ⌊J⌋₊
  rw [← Finset.prod_range_mul_prod_Ico _ hn]
  have h1 : ∏ j ∈ Finset.Ico j0 n, |s j| ≤ 1 :=
    Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hs j)
  have h2 : ∏ j ∈ Finset.range j0, |s j| ≤ ∏ j ∈ Finset.range j0, (((j : ℝ) + 1) ^ 2) / J ^ 2 :=
    Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      (fun j hj => hs2 j (Finset.mem_range.mp hj))
  have h3 : ∏ j ∈ Finset.range j0, (((j : ℝ) + 1) ^ 2) / J ^ 2 =
      ((j0.factorial : ℝ) ^ 2) / J ^ (2 * j0) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_range, ← pow_mul]
    have := Finset.prod_range_add_one_eq_factorial j0
    have h6 : (∏ x ∈ Finset.range j0, ((x : ℝ) + 1)) = (j0.factorial : ℝ) := by
      rw [← this]; push_cast; ring
    rw [h6]
  have h4 : 0 ≤ ∏ j ∈ Finset.range j0, |s j| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have h5 : 0 ≤ ∏ j ∈ Finset.Ico j0 n, |s j| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  calc (∏ j ∈ Finset.range j0, |s j|) * ∏ j ∈ Finset.Ico j0 n, |s j|
      ≤ (∏ j ∈ Finset.range j0, |s j|) * 1 := mul_le_mul_of_nonneg_left h1 h4
    _ ≤ _ := by rw [mul_one, ← h3]; exact h2



private lemma sqrt_exp_tail (c : ℝ) (hc : 0 < c) (T : ℝ) (hT : 0 < T) :
    IntegrableOn (fun ω : ℝ => Real.sqrt (c * ω) * Real.exp (-(2 * Real.sqrt (c * ω)))) (Ioi T) ∧
    ∫ ω in Ioi T, Real.sqrt (c * ω) * Real.exp (-(2 * Real.sqrt (c * ω))) =
      (1 / c) * Real.exp (-(2 * Real.sqrt (c * T))) *
        (Real.sqrt (c * T) ^ 2 + Real.sqrt (c * T) + 1 / 2) := by
  set K : ℝ → ℝ := fun ω => -(1 / c) * Real.exp (-(2 * Real.sqrt (c * ω))) *
    (Real.sqrt (c * ω) ^ 2 + Real.sqrt (c * ω) + 1 / 2) with hK
  have hderiv0 : ∀ x : ℝ, 0 < x → HasDerivAt K
      (Real.sqrt (c * x) * Real.exp (-(2 * Real.sqrt (c * x)))) x := by
    intro x hx0
    have hcx : 0 < c * x := mul_pos hc hx0
    have hu : HasDerivAt (fun y : ℝ => Real.sqrt (c * y)) (c / (2 * Real.sqrt (c * x))) x := by
      have := ((hasDerivAt_id x).const_mul c).sqrt hcx.ne'
      simpa using this
    have hs : 0 < Real.sqrt (c * x) := Real.sqrt_pos.mpr hcx
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (-(2 * Real.sqrt (c * y))))
        (Real.exp (-(2 * Real.sqrt (c * x))) * (-(2 * (c / (2 * Real.sqrt (c * x)))))) x :=
      ((hu.const_mul 2).neg).exp
    have h2 : HasDerivAt (fun y : ℝ => Real.sqrt (c * y) ^ 2 + Real.sqrt (c * y) + 1 / 2)
        (2 * Real.sqrt (c * x) * (c / (2 * Real.sqrt (c * x))) + c / (2 * Real.sqrt (c * x))) x := by
      have := ((hu.pow 2).add hu).add_const (1 / 2 : ℝ)
      simpa using this
    have h3 := (h1.const_mul (-(1 / c))).mul h2
    refine h3.congr_deriv ?_
    field_simp
    ring
  have hderiv : ∀ x ∈ Ioi T, HasDerivAt K
      (Real.sqrt (c * x) * Real.exp (-(2 * Real.sqrt (c * x)))) x :=
    fun x hx => hderiv0 x (lt_trans hT hx)
  have hlim : Tendsto K atTop (𝓝 0) := by
    have hu : Tendsto (fun ω : ℝ => 2 * Real.sqrt (c * ω)) atTop atTop := by
      apply Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      exact Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hc)
    have F : ∀ n : ℕ, Tendsto (fun ω : ℝ => (2 * Real.sqrt (c * ω)) ^ n *
        Real.exp (-(2 * Real.sqrt (c * ω)))) atTop (𝓝 0) := fun n =>
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hu
    have := (((F 2).const_mul (1 / 4 : ℝ)).add ((F 1).const_mul (1 / 2 : ℝ))).add
      ((F 0).const_mul (1 / 2 : ℝ))
    have := this.const_mul (-(1 / c))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun ω => ?_)
    simp only [hK]
    ring
  have hcont : ContinuousWithinAt K (Ici T) T :=
    (hderiv0 T hT |>.continuousAt).continuousWithinAt
  have hpos : ∀ x ∈ Ioi T, 0 ≤ Real.sqrt (c * x) * Real.exp (-(2 * Real.sqrt (c * x))) :=
    fun x _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim]
  simp only [hK]; ring

private lemma integrableOn_Iic_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) {T : ℝ}
    (h : IntegrableOn f (Ioi T)) : IntegrableOn f (Iic (-T)) := by
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  have m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
  rw [m.integrableOn_map_iff]
  simp_rw [Function.comp_def, hf, neg_preimage, neg_Iic, neg_neg]
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr h

private lemma setIntegral_Iic_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (T : ℝ) :
    ∫ x in Iic (-T), f x = ∫ x in Ioi T, f x := by
  rw [← integral_comp_neg_Ioi T f]
  simp_rw [hf]

/-- Integrability of `Φ` and the tail bound (d), from the pointwise bound (c). -/
private lemma integrable_and_tail (h : ℝ) (hh : 0 < h) (Φ : ℝ → ℝ) (hcont : Continuous Φ)
    (heven : ∀ ω, Φ (-ω) = Φ ω)
    (hc : ∀ ω : ℝ, 1 ≤ Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) →
          |Φ ω| ≤ h / 2 * Real.exp 4 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) *
            Real.exp (-(2 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2))))) :
    MeasureTheory.Integrable Φ ∧
      (∀ T : ℝ, 0 < T → 1 ≤ Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) →
          ∫ ω in {ω : ℝ | T < |ω|}, |Φ ω| ≤
            10 ^ 3 * (Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) + 1) ^ 2 *
              Real.exp (-(2 * Real.sqrt (3 * h * T / (2 * Real.pi ^ 2))))) := by
  set c : ℝ := 3 * h / (2 * Real.pi ^ 2) with hcdef
  have hc0 : 0 < c := by positivity
  have hcc : ∀ x : ℝ, 3 * h * x / (2 * Real.pi ^ 2) = c * x := fun x => by rw [hcdef]; ring
  simp_rw [hcc] at hc
  -- domination on Ioi T
  have key : ∀ T : ℝ, 0 < T → 1 ≤ Real.sqrt (c * T) →
      IntegrableOn Φ (Ioi T) ∧ IntegrableOn (fun ω => |Φ ω|) (Ioi T) ∧
      ∫ ω in Ioi T, |Φ ω| ≤ 2⁻¹ * h * Real.exp 4 * ((1 / c) * Real.exp (-(2 * Real.sqrt (c * T))) *
        (Real.sqrt (c * T) ^ 2 + Real.sqrt (c * T) + 1 / 2)) := by
    intro T hT hJ
    obtain ⟨hint, hval⟩ := sqrt_exp_tail c hc0 T hT
    have hb : IntegrableOn (fun ω : ℝ => (h / 2 * Real.exp 4) *
        (Real.sqrt (c * ω) * Real.exp (-(2 * Real.sqrt (c * ω))))) (Ioi T) := hint.const_mul _
    have hpt : ∀ ω ∈ Ioi T, |Φ ω| ≤ (h / 2 * Real.exp 4) *
        (Real.sqrt (c * ω) * Real.exp (-(2 * Real.sqrt (c * ω)))) := by
      intro ω hω
      have hω0 : 0 < ω := lt_trans hT hω
      have hJω : 1 ≤ Real.sqrt (c * ω) := by
        refine hJ.trans (Real.sqrt_le_sqrt ?_)
        exact mul_le_mul_of_nonneg_left (le_of_lt hω) hc0.le
      have := hc ω (by rw [abs_of_pos hω0]; exact hJω)
      rw [abs_of_pos hω0] at this
      calc |Φ ω| ≤ _ := this
        _ = _ := by ring
    have hI2 : IntegrableOn (fun ω => |Φ ω|) (Ioi T) := by
      refine Integrable.mono' hb (hcont.abs.aestronglyMeasurable) ?_
      exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun ω hω => by
        rw [Real.norm_eq_abs, abs_abs]; exact hpt ω hω))
    have hI1 : IntegrableOn Φ (Ioi T) := by
      refine Integrable.mono' hb hcont.aestronglyMeasurable ?_
      exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun ω hω => by
        rw [Real.norm_eq_abs]; exact hpt ω hω))
    refine ⟨hI1, hI2, ?_⟩
    calc ∫ ω in Ioi T, |Φ ω| ≤ ∫ ω in Ioi T, (h / 2 * Real.exp 4) *
          (Real.sqrt (c * ω) * Real.exp (-(2 * Real.sqrt (c * ω)))) :=
          setIntegral_mono_on hI2 hb measurableSet_Ioi hpt
      _ = _ := by rw [integral_const_mul, hval]; ring
  have hT0 : 0 < 1 / c := by positivity
  have hsq1 : Real.sqrt (c * (1 / c)) = 1 := by
    rw [mul_one_div_cancel hc0.ne']; exact Real.sqrt_one
  obtain ⟨hI1, -, -⟩ := key (1 / c) hT0 hsq1.ge
  have hI1' : IntegrableOn Φ (Iic (-(1 / c))) := integrableOn_Iic_of_even heven hI1
  have hmid : IntegrableOn Φ (Icc (-(1 / c)) (1 / c)) := hcont.integrableOn_Icc
  have huniv : (univ : Set ℝ) = Iic (-(1 / c)) ∪ Icc (-(1 / c)) (1 / c) ∪ Ioi (1 / c) := by
    ext x
    simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
    by_cases h1 : x ≤ -(1 / c)
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ≤ 1 / c
      · exact Or.inl (Or.inr ⟨le_of_lt (not_le.mp h1), h2⟩)
      · exact Or.inr (not_le.mp h2)
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, huniv]
    exact (hI1'.union hmid).union hI1
  · intro T hT hJ
    rw [hcc] at hJ ⊢
    obtain ⟨hA1, hA2, hA3⟩ := key T hT hJ
    have hA2' : IntegrableOn (fun ω => |Φ ω|) (Iic (-T)) :=
      integrableOn_Iic_of_even (f := fun ω => |Φ ω|) (fun x => by simp [heven]) hA2
    have hA2'' : IntegrableOn (fun ω => |Φ ω|) (Iio (-T)) :=
      (integrableOn_Iic_iff_integrableOn_Iio).mp hA2'
    have hset : {ω : ℝ | T < |ω|} = Ioi T ∪ Iio (-T) := by
      ext ω
      simp only [mem_setOf_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (by linarith)
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (by linarith)
    have hdisj : Disjoint (Ioi T) (Iio (-T)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [mem_Ioi, mem_Iio] at hx1 hx2
      linarith
    rw [hset, setIntegral_union hdisj measurableSet_Iio hA2 hA2'']
    have hneg : ∫ ω in Iio (-T), |Φ ω| = ∫ ω in Ioi T, |Φ ω| := by
      rw [← integral_Iic_eq_integral_Iio]
      exact setIntegral_Iic_of_even (f := fun ω => |Φ ω|) (fun x => by simp [heven]) T
    rw [hneg]
    set u := Real.sqrt (c * T) with hu
    have hu0 : 1 ≤ u := hJ
    have hhc : h / c = 2 * Real.pi ^ 2 / 3 := by rw [hcdef]; field_simp
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have he : Real.exp 4 < 55 := by
      have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 := Real.exp_one_lt_d9
      have h3 := Real.exp_pos 1
      rw [h1]
      calc Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := by gcongr
        _ < 55 := by norm_num
    have hep : 0 < Real.exp (-(2 * u)) := Real.exp_pos _
    have e1 : 2⁻¹ * h * Real.exp 4 * ((1 / c) * Real.exp (-(2 * u)) * (u ^ 2 + u + 1 / 2)) =
        (h / c) * Real.exp 4 / 2 * (u ^ 2 + u + 1 / 2) * Real.exp (-(2 * u)) := by ring
    have e2 : (h / c) * Real.exp 4 / 2 ≤ 500 := by
      rw [hhc]
      have : Real.pi ^ 2 < 9.93 := by nlinarith
      have h4 : 0 < Real.exp 4 := Real.exp_pos 4
      nlinarith
    have e3 : 0 ≤ u ^ 2 + u + 1 / 2 := by positivity
    have e4 : u ^ 2 + u + 1 / 2 ≤ (u + 1) ^ 2 := by nlinarith
    calc (∫ ω in Ioi T, |Φ ω|) + ∫ ω in Ioi T, |Φ ω|
        ≤ 2 * (2⁻¹ * h * Real.exp 4 * ((1 / c) * Real.exp (-(2 * u)) * (u ^ 2 + u + 1 / 2))) := by
          linarith
      _ = 2 * ((h / c) * Real.exp 4 / 2 * (u ^ 2 + u + 1 / 2) * Real.exp (-(2 * u))) := by rw [e1]
      _ ≤ 10 ^ 3 * (u + 1) ^ 2 * Real.exp (-(2 * u)) := by
          have : (h / c) * Real.exp 4 / 2 * (u ^ 2 + u + 1 / 2) ≤ 500 * (u + 1) ^ 2 :=
            mul_le_mul e2 e4 e3 (by norm_num)
          nlinarith [this, hep]



/-- Moving average of `f` over the window `[x - w/2, x + w/2]`. -/
private noncomputable def avg (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / w) * ∫ s in (x - w / 2)..(x + w / 2), f s

section avg
variable {f : ℝ → ℝ} {w : ℝ}

private lemma ii (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall (fun x => by simpa using hb x)

private lemma avg_eq (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) (w x : ℝ) :
    avg w f x = (1 / w) * ((∫ s in (0 : ℝ)..(x + w / 2), f s) - ∫ s in (0 : ℝ)..(x - w / 2), f s) := by
  unfold avg
  rw [intervalIntegral.integral_interval_sub_left (ii hm hb _ _) (ii hm hb _ _)]

private lemma prim_lip (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) (a b : ℝ) :
    |(∫ s in (0 : ℝ)..b, f s) - ∫ s in (0 : ℝ)..a, f s| ≤ |b - a| := by
  rw [intervalIntegral.integral_interval_sub_left (ii hm hb _ _) (ii hm hb _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1) (f := f)
    (fun x _ => by simpa using hb x)
  simpa using this

private lemma avg_continuous (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) (w : ℝ) :
    Continuous (avg w f) := by
  have hI : Continuous fun t : ℝ => ∫ s in (0 : ℝ)..t, f s :=
    intervalIntegral.continuous_primitive (fun a b => ii hm hb a b) 0
  have : avg w f = fun x => (1 / w) * ((∫ s in (0 : ℝ)..(x + w / 2), f s) -
      ∫ s in (0 : ℝ)..(x - w / 2), f s) := funext (avg_eq hm hb w)
  rw [this]
  exact continuous_const.mul ((hI.comp (continuous_id.add continuous_const)).sub
    (hI.comp (continuous_id.sub continuous_const)))

private lemma avg_lip_one (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hw : 0 < w) (x y : ℝ) :
    |avg w f x - avg w f y| ≤ (2 / w) * |x - y| := by
  rw [avg_eq hm hb, avg_eq hm hb, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / w)]
  have h1 := prim_lip hm hb (y + w / 2) (x + w / 2)
  have h2 := prim_lip hm hb (y - w / 2) (x - w / 2)
  have e1 : x + w / 2 - (y + w / 2) = x - y := by ring
  have e2 : x - w / 2 - (y - w / 2) = x - y := by ring
  rw [e1] at h1; rw [e2] at h2
  have h3 : |((∫ s in (0 : ℝ)..(x + w / 2), f s) - ∫ s in (0 : ℝ)..(x - w / 2), f s) -
      ((∫ s in (0 : ℝ)..(y + w / 2), f s) - ∫ s in (0 : ℝ)..(y - w / 2), f s)| ≤ 2 * |x - y| := by
    have := abs_sub (((∫ s in (0 : ℝ)..(x + w / 2), f s) - ∫ s in (0 : ℝ)..(y + w / 2), f s))
      (((∫ s in (0 : ℝ)..(x - w / 2), f s) - ∫ s in (0 : ℝ)..(y - w / 2), f s))
    have e : ((∫ s in (0 : ℝ)..(x + w / 2), f s) - ∫ s in (0 : ℝ)..(x - w / 2), f s) -
      ((∫ s in (0 : ℝ)..(y + w / 2), f s) - ∫ s in (0 : ℝ)..(y - w / 2), f s) =
      ((∫ s in (0 : ℝ)..(x + w / 2), f s) - ∫ s in (0 : ℝ)..(y + w / 2), f s) -
      ((∫ s in (0 : ℝ)..(x - w / 2), f s) - ∫ s in (0 : ℝ)..(y - w / 2), f s) := by ring
    rw [e]; linarith
  calc 1 / w * |_| ≤ 1 / w * (2 * |x - y|) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 / w * |x - y| := by ring

private lemma avg_lip_pres (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hw : 0 < w) {L : ℝ}
    (hL : ∀ x y, |f x - f y| ≤ L * |x - y|) (x y : ℝ) :
    |avg w f x - avg w f y| ≤ L * |x - y| := by
  unfold avg
  have hshift : (∫ s in (y - w / 2)..(y + w / 2), f (s + (x - y))) =
      ∫ s in (x - w / 2)..(x + w / 2), f s := by
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  rw [← mul_sub, ← hshift, ← intervalIntegral.integral_sub]
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / w)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y - w / 2) (b := y + w / 2)
      (C := L * |x - y|) (f := fun s => f (s + (x - y)) - f s) (fun s _ => by
        simp only [Real.norm_eq_abs]
        have := hL (s + (x - y)) s
        simpa using this)
    have e : |y + w / 2 - (y - w / 2)| = w := by
      rw [abs_of_pos (by linarith)]; ring
    rw [e] at this
    calc 1 / w * |∫ s in (y - w / 2)..(y + w / 2), (f (s + (x - y)) - f s)|
        ≤ 1 / w * (L * |x - y| * w) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa using this
      _ = L * |x - y| := by field_simp
  · exact ii (hm.comp (measurable_add_const (x - y))) (fun s => hb _) _ _
  · exact ii hm hb _ _

private lemma avg_close (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hw : 0 < w) {L : ℝ}
    (hL : ∀ x y, |f x - f y| ≤ L * |x - y|) (x : ℝ) :
    |avg w f x - f x| ≤ L * w / 2 := by
  unfold avg
  have h1 : (∫ s in (x - w / 2)..(x + w / 2), (f s - f x)) =
      (∫ s in (x - w / 2)..(x + w / 2), f s) - w * f x := by
    rw [intervalIntegral.integral_sub (ii hm hb _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    congr 1; ring
  have h2 : 1 / w * (∫ s in (x - w / 2)..(x + w / 2), f s) - f x =
      1 / w * ∫ s in (x - w / 2)..(x + w / 2), (f s - f x) := by
    rw [h1]; field_simp
  rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 1 / w)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - w / 2) (b := x + w / 2)
    (C := L * (w / 2)) (f := fun s => f s - f x) (fun s hs => by
      simp only [Real.norm_eq_abs]
      have h3 := hL s x
      have hs' : x - w / 2 < s ∧ s ≤ x + w / 2 := by
        rw [Set.uIoc_of_le (by linarith)] at hs; exact hs
      have h4 : |s - x| ≤ w / 2 := by rw [abs_le]; constructor <;> linarith [hs'.1, hs'.2]
      have hL0 : 0 ≤ L := by
        have := hL (x + 1) x
        simp at this
        linarith [abs_nonneg (f (x + 1) - f x)]
      calc |f s - f x| ≤ L * |s - x| := h3
        _ ≤ L * (w / 2) := mul_le_mul_of_nonneg_left h4 hL0)
  have e : |x + w / 2 - (x - w / 2)| = w := by
    rw [abs_of_pos (by linarith)]; ring
  rw [e] at this
  calc 1 / w * |∫ s in (x - w / 2)..(x + w / 2), (f s - f x)|
      ≤ 1 / w * (L * (w / 2) * w) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa using this
    _ = L * w / 2 := by field_simp

private lemma avg_mem (hm : Measurable f) (hw : 0 < w) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (x : ℝ) :
    0 ≤ avg w f x ∧ avg w f x ≤ 1 := by
  have hb : ∀ x, |f x| ≤ 1 := fun x => by rw [abs_of_nonneg (h0 x)]; exact h1 x
  unfold avg
  have hle : (x - w / 2) ≤ x + w / 2 := by linarith
  constructor
  · exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hle (fun u _ => h0 u))
  · have := intervalIntegral.integral_mono_on hle (ii hm hb _ _) (intervalIntegrable_const (c := (1 : ℝ)))
      (fun u _ => h1 u)
    rw [intervalIntegral.integral_const] at this
    simp only [smul_eq_mul, mul_one] at this
    have e : x + w / 2 - (x - w / 2) = w := by ring
    rw [e] at this
    calc 1 / w * (∫ s in (x - w / 2)..(x + w / 2), f s) ≤ 1 / w * w :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := by field_simp

private lemma avg_even (hw : 0 < w) (hf : ∀ x, f (-x) = f x) (x : ℝ) : avg w f (-x) = avg w f x := by
  unfold avg
  congr 1
  have : (∫ s in (-x - w / 2)..(-x + w / 2), f s) = ∫ s in (x - w / 2)..(x + w / 2), f (-s) := by
    rw [intervalIntegral.integral_comp_neg]
    congr 1 <;> ring
  rw [this]
  simp_rw [hf]

private lemma avg_support (hw : 0 < w) {r : ℝ} (hf : ∀ s, r < |s| → f s = 0) (x : ℝ)
    (hx : r + w / 2 < |x|) : avg w f x = 0 := by
  unfold avg
  have : (∫ s in (x - w / 2)..(x + w / 2), f s) = ∫ s in (x - w / 2)..(x + w / 2), (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    apply hf
    have h1 : |x| ≤ |s| + |x - s| := by
      calc |x| = |s + (x - s)| := by ring_nf
        _ ≤ |s| + |x - s| := abs_add_le _ _
    have h2 : |x - s| ≤ w / 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    linarith
  rw [this]; simp

end avg



private noncomputable def aj (h : ℝ) (n : ℕ) : ℝ := 3 * h / (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)

private lemma aj_pos {h : ℝ} (hh : 0 < h) (n : ℕ) : 0 < aj h n := by unfold aj; positivity

private lemma sum_aj_le {h : ℝ} (hh : 0 < h) (n : ℕ) : ∑ k ∈ Finset.range n, aj h k ≤ h / 2 := by
  have h1 : ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
    sum_le_hasSum _ (fun i _ => by positivity) hasSum_zeta_two
  rw [Finset.sum_range_succ'] at h1
  have h1' : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 / 6 := by
    simpa using h1
  have hpi : 0 < Real.pi := Real.pi_pos
  have : ∑ k ∈ Finset.range n, aj h k =
      (3 * h / Real.pi ^ 2) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; unfold aj; field_simp
  rw [this]
  calc (3 * h / Real.pi ^ 2) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2
      ≤ (3 * h / Real.pi ^ 2) * (Real.pi ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left h1' (by positivity)
    _ = h / 2 := by field_simp; ring

private noncomputable def G0 (h : ℝ) : ℝ → ℝ := Set.indicator (Icc (-(h / 4)) (h / 4)) (fun _ => (1 : ℝ))

private noncomputable def Gs (h : ℝ) : ℕ → ℝ → ℝ
  | 0 => G0 h
  | n + 1 => avg (aj h n) (Gs h n)

private lemma Gs_succ (h : ℝ) (n : ℕ) : Gs h (n + 1) = avg (aj h n) (Gs h n) := rfl

private lemma Gs_inv {h : ℝ} (hh : 0 < h) : ∀ n : ℕ, Measurable (Gs h n) ∧
    (∀ x, 0 ≤ Gs h n x ∧ Gs h n x ≤ 1) ∧ (∀ x, Gs h n (-x) = Gs h n x) ∧
    (∀ x, h / 4 + (∑ k ∈ Finset.range n, aj h k) / 2 < |x| → Gs h n x = 0)
  | 0 => by
    refine ⟨measurable_const.indicator measurableSet_Icc, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
    · by_cases hx : x ∈ Icc (-(h / 4)) (h / 4) <;> simp [Gs, G0, hx]
    · simp only [Gs, G0, Set.indicator_apply, mem_Icc]
      apply if_congr _ rfl rfl
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    · simp only [Finset.range_zero, Finset.sum_empty, zero_div, add_zero] at hx
      have : x ∉ Icc (-(h / 4)) (h / 4) := by
        intro hx'
        have := abs_le.mpr ⟨hx'.1, hx'.2⟩
        linarith
      simp [Gs, G0, this]
  | n + 1 => by
    obtain ⟨hm, h01, hev, hsup⟩ := Gs_inv hh n
    have hb : ∀ x, |Gs h n x| ≤ 1 := fun x => by rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2
    have hw := aj_pos hh n
    refine ⟨?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
    · rw [Gs_succ]; exact (avg_continuous hm hb _).measurable
    · rw [Gs_succ]; exact avg_mem hm hw (fun x => (h01 x).1) (fun x => (h01 x).2) x
    · rw [Gs_succ]; exact avg_even hw hev x
    · rw [Gs_succ]
      refine avg_support hw hsup x ?_
      rw [Finset.sum_range_succ] at hx
      linarith

private lemma Gs_bound {h : ℝ} (hh : 0 < h) (n : ℕ) (x : ℝ) : |Gs h n x| ≤ 1 := by
  rw [abs_of_nonneg ((Gs_inv hh n).2.1 x).1]
  exact ((Gs_inv hh n).2.1 x).2

private lemma Gs_lip {h : ℝ} (hh : 0 < h) : ∀ (n : ℕ) (x y : ℝ),
    |Gs h (n + 1) x - Gs h (n + 1) y| ≤ (2 / aj h 0) * |x - y|
  | 0, x, y => by
    rw [Gs_succ]
    exact avg_lip_one (Gs_inv hh 0).1 (Gs_bound hh 0) (aj_pos hh 0) x y
  | n + 1, x, y => by
    rw [Gs_succ h (n + 1)]
    exact avg_lip_pres (Gs_inv hh (n + 1)).1 (Gs_bound hh (n + 1)) (aj_pos hh (n + 1))
      (L := 2 / aj h 0) (fun x y => Gs_lip hh n x y) x y

private lemma Gs_close {h : ℝ} (hh : 0 < h) (n : ℕ) (x : ℝ) :
    |Gs h (n + 2) x - Gs h (n + 1) x| ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
  rw [Gs_succ h (n + 1)]
  have := avg_close (Gs_inv hh (n + 1)).1 (Gs_bound hh (n + 1)) (aj_pos hh (n + 1))
    (L := 2 / aj h 0) (Gs_lip hh n) x
  refine this.trans (le_of_eq ?_)
  unfold aj
  push_cast
  have hpi : 0 < Real.pi := Real.pi_pos
  field_simp
  ring

private noncomputable def Hb {h : ℝ} (hh : 0 < h) (n : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (Gs h (n + 1))
    (by rw [Gs_succ]; exact avg_continuous (Gs_inv hh n).1 (Gs_bound hh n) _) 1
    (fun x => by rw [Real.norm_eq_abs]; exact Gs_bound hh _ x)

private lemma exists_limit {h : ℝ} (hh : 0 < h) :
    ∃ G : ℝ → ℝ, Continuous G ∧ ∀ x, Tendsto (fun n => Gs h (n + 1) x) atTop (𝓝 (G x)) := by
  have hdist : ∀ n, dist (Hb hh n) (Hb hh (n + 1)) ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro x
    rw [Real.dist_eq, abs_sub_comm]
    exact Gs_close hh n x
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) := by
    have := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  have hcs : CauchySeq (Hb hh) :=
    cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun n => dist_nonneg) hdist hsum)
  obtain ⟨Gb, hGb⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨Gb, Gb.continuous, fun x => ?_⟩
  have := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hGb).tendsto_at x
  simpa [Hb] using this

private lemma exists_G {h : ℝ} (hh : 0 < h) :
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ x, 0 ≤ G x ∧ G x ≤ 1) ∧ (∀ x, G (-x) = G x) ∧
      (∀ x, h / 2 < |x| → G x = 0) ∧
      ∀ x, Tendsto (fun n => Gs h (n + 1) x) atTop (𝓝 (G x)) := by
  obtain ⟨G, hGc, hlim⟩ := exists_limit hh
  refine ⟨G, hGc, fun x => ⟨?_, ?_⟩, fun x => ?_, fun x hx => ?_, hlim⟩
  · exact ge_of_tendsto' (hlim x) (fun n => ((Gs_inv hh (n + 1)).2.1 x).1)
  · exact le_of_tendsto' (hlim x) (fun n => ((Gs_inv hh (n + 1)).2.1 x).2)
  · refine tendsto_nhds_unique ?_ (hlim x)
    have := hlim (-x)
    simpa [(Gs_inv hh _).2.2.1] using this
  · have h0 : ∀ n, Gs h (n + 1) x = 0 := fun n =>
      (Gs_inv hh (n + 1)).2.2.2 x (by have := sum_aj_le hh (n + 1); linarith)
    refine tendsto_nhds_unique (hlim x) ?_
    simpa [h0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))



private lemma integrable_of_bound {f : ℝ → ℝ} (hm : Measurable f) {R : ℝ}
    (hb : ∀ x, |f x| ≤ Set.indicator (Icc (-R) R) (fun _ => (1 : ℝ)) x) : Integrable f := by
  have h1 : Integrable (Set.indicator (Icc (-R) R) (fun _ => (1 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  exact h1.mono' hm.aestronglyMeasurable (Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs]; exact hb x))

/-- The normalised box of width `w`. -/
private noncomputable def box (w : ℝ) : ℝ → ℂ :=
  Set.indicator (Icc (-(w / 2)) (w / 2)) (fun _ => ((1 / w : ℝ) : ℂ))

private lemma ft_def (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ v : ℝ, Complex.exp (↑(-2 * π * v * ξ) * Complex.I) * f v := by
  rw [Real.fourier_real_eq_integral_exp_smul]; simp only [smul_eq_mul]

private lemma box_integrable (w : ℝ) : Integrable (box w) := by
  unfold box
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by simp)

private lemma ft_box {w : ℝ} (hw : 0 < w) (ξ : ℝ) : 𝓕 (box w) ξ = ((Real.sinc (π * w * ξ) : ℝ) : ℂ) := by
  rw [ft_def]
  have h1 : ∀ v : ℝ, Complex.exp (↑(-2 * π * v * ξ) * Complex.I) * box w v =
      Set.indicator (Icc (-(w / 2)) (w / 2))
        (fun v : ℝ => Complex.exp (↑(-2 * π * v * ξ) * Complex.I) * ((1 / w : ℝ) : ℂ)) v := by
    intro v
    by_cases hv : v ∈ Icc (-(w / 2)) (w / 2)
    · simp [box, hv]
    · simp [box, hv]
  simp_rw [h1]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_mul_const]
  by_cases hξ : ξ = 0
  · subst hξ
    have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    simp [hw']
  · have hfun : (fun v : ℝ => Complex.exp (↑(-2 * π * v * ξ) * Complex.I)) =
        fun v : ℝ => Complex.exp (((-2 * π * ξ : ℝ) : ℂ) * Complex.I * (v : ℂ)) := by
      funext v; congr 1; push_cast; ring
    rw [hfun]
    have hc : ((-2 * π * ξ : ℝ) : ℂ) * Complex.I ≠ 0 := by
      have : (-2 * π * ξ : ℝ) ≠ 0 := by
        have := Real.pi_pos
        intro h; rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h <;> [norm_num at h; linarith]
        · exact hξ h
      exact mul_ne_zero (by exact_mod_cast this) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hθ : π * w * ξ ≠ 0 := by
      have := Real.pi_pos
      positivity
    rw [Real.sinc_of_ne_zero hθ]
    push_cast
    have e1 : ((-2 * (π : ℂ) * ξ) * Complex.I * ((w : ℂ) / 2)) = -((π : ℂ) * w * ξ) * Complex.I := by ring
    have e2 : ((-2 * (π : ℂ) * ξ) * Complex.I * (-((w : ℂ) / 2))) = ((π : ℂ) * w * ξ) * Complex.I := by ring
    rw [e1, e2, Complex.sin]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    have hξ' : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
    field_simp
    ring_nf
    simp [Complex.I_sq]



private lemma cavg {f : ℝ → ℝ} {w : ℝ} (hw : 0 < w) (x : ℝ) :
    ((avg w f x : ℝ) : ℂ) =
      ((fun t => (f t : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ] box w) x := by
  rw [MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have h1 : ∀ t : ℝ, (f t : ℂ) * box w (x - t) =
      Set.indicator (Icc (x - w / 2) (x + w / 2)) (fun t => ((f t * (1 / w) : ℝ) : ℂ)) t := by
    intro t
    have hiff : x - t ∈ Icc (-(w / 2)) (w / 2) ↔ t ∈ Icc (x - w / 2) (x + w / 2) := by
      simp only [mem_Icc]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    by_cases ht : t ∈ Icc (x - w / 2) (x + w / 2)
    · have := hiff.mpr ht
      simp [box, this, ht]
    · have := mt hiff.mp ht
      simp [box, this, ht]
  simp_rw [h1]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_ofReal,
    intervalIntegral.integral_mul_const]
  unfold avg
  congr 1
  ring

private lemma ft_step {f : ℝ → ℝ} {w : ℝ} (hint : Integrable f) (hw : 0 < w) (ξ : ℝ) :
    𝓕 (fun x => ((avg w f x : ℝ) : ℂ)) ξ =
      𝓕 (fun x => (f x : ℂ)) ξ * ((Real.sinc (π * w * ξ) : ℝ) : ℂ) := by
  have e : (fun x => ((avg w f x : ℝ) : ℂ)) =
      (fun t => (f t : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ] box w := funext (cavg hw)
  have key := Real.fourier_smul_convolution_eq (E := ℝ) (F₁ := ℂ) (hint.ofReal (𝕜 := ℂ))
    (box_integrable w) ξ
  rw [e]
  refine Eq.trans key ?_
  rw [ft_box hw, smul_eq_mul]
  rfl

private lemma ft_const_mul (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ) : 𝓕 (fun x => c * f x) ξ = c * 𝓕 f ξ := by
  simp_rw [ft_def]
  rw [← integral_const_mul]
  congr 1; funext v; ring

private lemma G0_eq (h : ℝ) (hh : 0 < h) (x : ℝ) : ((G0 h x : ℝ) : ℂ) = ((h / 2 : ℝ) : ℂ) * box (h / 2) x := by
  have e : h / 2 / 2 = h / 4 := by ring
  have hne : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  by_cases hx : x ∈ Icc (-(h / 4)) (h / 4)
  · simp only [G0, box, e, Set.indicator_of_mem hx]
    push_cast
    field_simp
  · simp [G0, box, e, hx]

private lemma ft_G0 {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    𝓕 (fun x => ((G0 h x : ℝ) : ℂ)) ξ = (((h / 2) * Real.sinc (π * (h / 2) * ξ) : ℝ) : ℂ) := by
  have : (fun x => ((G0 h x : ℝ) : ℂ)) = fun x => ((h / 2 : ℝ) : ℂ) * box (h / 2) x :=
    funext (G0_eq h hh)
  rw [this, ft_const_mul, ft_box (by positivity)]
  push_cast; rfl

private noncomputable def P (h : ℝ) (n : ℕ) (ξ : ℝ) : ℝ :=
  (h / 2) * Real.sinc (π * (h / 2) * ξ) * ∏ j ∈ Finset.range n, Real.sinc (π * aj h j * ξ)

private lemma Gs_integrable {h : ℝ} (hh : 0 < h) (n : ℕ) : Integrable (Gs h n) := by
  refine integrable_of_bound (R := h / 2) (Gs_inv hh n).1 (fun x => ?_)
  by_cases hx : x ∈ Icc (-(h / 2)) (h / 2)
  · rw [Set.indicator_of_mem hx]; exact Gs_bound hh n x
  · rw [Set.indicator_of_notMem hx]
    have : h / 2 < |x| := by
      by_contra hcon
      exact hx (abs_le.mp (not_lt.mp hcon))
    have := (Gs_inv hh n).2.2.2 x (by have := sum_aj_le hh n; linarith)
    rw [this]; simp

private lemma ft_Gs {h : ℝ} (hh : 0 < h) : ∀ (n : ℕ) (ξ : ℝ),
    𝓕 (fun x => ((Gs h n x : ℝ) : ℂ)) ξ = ((P h n ξ : ℝ) : ℂ)
  | 0, ξ => by
    have := ft_G0 hh ξ
    simpa [Gs, P] using this
  | n + 1, ξ => by
    have h1 : (fun x => ((Gs h (n + 1) x : ℝ) : ℂ)) = fun x => ((avg (aj h n) (Gs h n) x : ℝ) : ℂ) :=
      rfl
    rw [h1, ft_step (Gs_integrable hh n) (aj_pos hh n), ft_Gs hh n ξ]
    simp only [P, Finset.prod_range_succ]
    push_cast; ring

private lemma ft_limit {h : ℝ} (hh : 0 < h) {G : ℝ → ℝ} (hlim : ∀ x, Tendsto (fun n => Gs h (n + 1) x) atTop (𝓝 (G x)))
    (ξ : ℝ) :
    Tendsto (fun n => ((P h (n + 1) ξ : ℝ) : ℂ)) atTop (𝓝 (𝓕 (fun x => (G x : ℂ)) ξ)) := by
  simp_rw [← ft_Gs hh]
  simp_rw [ft_def]
  have hind : Integrable (Set.indicator (Icc (-(h / 2)) (h / 2)) (fun _ => (1 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  refine tendsto_integral_of_dominated_convergence
    (Set.indicator (Icc (-(h / 2)) (h / 2)) (fun _ => (1 : ℝ))) (fun n => ?_) hind (fun n => ?_)
    (Eventually.of_forall (fun v => ?_))
  · exact (((Complex.continuous_exp.comp (by fun_prop)).measurable.mul
      (Complex.measurable_ofReal.comp (Gs_inv hh (n + 1)).1))).aestronglyMeasurable
  · refine Eventually.of_forall (fun v => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : v ∈ Icc (-(h / 2)) (h / 2)
    · rw [Set.indicator_of_mem hx]; exact Gs_bound hh _ v
    · rw [Set.indicator_of_notMem hx]
      have : h / 2 < |v| := by
        by_contra hcon
        exact hx (abs_le.mp (not_lt.mp hcon))
      have := (Gs_inv hh (n + 1)).2.2.2 v (by have := sum_aj_le hh (n + 1); linarith)
      rw [this]; simp
  · exact ((Complex.continuous_ofReal.tendsto _).comp (hlim v)).const_mul _



private lemma G_integrable {h : ℝ} {G : ℝ → ℝ} (hGc : Continuous G) (hG01 : ∀ x, 0 ≤ G x ∧ G x ≤ 1)
    (hGsupp : ∀ x, h / 2 < |x| → G x = 0) : Integrable G := by
  refine integrable_of_bound (R := h / 2) hGc.measurable (fun x => ?_)
  by_cases hx : x ∈ Icc (-(h / 2)) (h / 2)
  · rw [Set.indicator_of_mem hx, abs_of_nonneg (hG01 x).1]; exact (hG01 x).2
  · rw [Set.indicator_of_notMem hx]
    have : h / 2 < |x| := by
      by_contra hcon
      exact hx (abs_le.mp (not_lt.mp hcon))
    rw [hGsupp x this]; simp

private lemma G_boundary {h : ℝ} {G : ℝ → ℝ} (hGc : Continuous G)
    (hGsupp : ∀ x, h / 2 < |x| → G x = 0) : ∀ x, h / 2 ≤ |x| → G x = 0 := by
  intro x hx
  have hcl : IsClosed {y : ℝ | G y = 0} := isClosed_eq hGc continuous_const
  rcases hx.lt_or_eq with hx | hx
  · exact hGsupp x hx
  · have hx' : x = h / 2 ∨ x = -(h / 2) := by
      rcases abs_choice x with h1 | h1
      · left; rw [h1] at hx; exact hx.symm
      · right; rw [h1] at hx; linarith
    rcases hx' with rfl | rfl
    · have hsub : Ioi (h / 2) ⊆ {y : ℝ | G y = 0} := fun y hy =>
        hGsupp y (lt_of_lt_of_le hy (le_abs_self y))
      have := hcl.closure_subset_iff.mpr hsub
      exact this (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
    · have hsub : Iio (-(h / 2)) ⊆ {y : ℝ | G y = 0} := fun y hy =>
        hGsupp y (lt_of_lt_of_le (by have : y < -(h / 2) := hy; linarith) (neg_le_abs y))
      have := hcl.closure_subset_iff.mpr hsub
      exact this (by rw [closure_Iio]; exact Set.mem_Iic.mpr le_rfl)

private lemma P_neg (h : ℝ) (n : ℕ) (ξ : ℝ) : P h n (-ξ) = P h n ξ := by
  simp [P, mul_neg, Real.sinc_neg]

private lemma phi_facts {h : ℝ} (hh : 0 < h) : ∃ G Φ : ℝ → ℝ,
    Continuous G ∧ (∀ x, 0 ≤ G x ∧ G x ≤ 1) ∧ (∀ x, h / 2 ≤ |x| → G x = 0) ∧
    Continuous Φ ∧ (∀ ω, Φ (-ω) = Φ ω) ∧
    (∀ ω : ℝ, ∫ v : ℝ, (G v : ℂ) * Complex.exp (-(Complex.I * ω * v)) = (Φ ω : ℂ)) ∧
    (∀ ω : ℝ, Tendsto (fun n => P h n (ω / (2 * Real.pi))) atTop (𝓝 (Φ ω))) := by
  obtain ⟨G, hGc, hG01, -, hGsupp, hlim⟩ := exists_G hh
  have hGi : Integrable G := G_integrable hGc hG01 hGsupp
  have hFTc := fun ξ => ft_limit hh hlim ξ
  set Fc : ℝ → ℂ := fun ξ => 𝓕 (fun x => (G x : ℂ)) ξ with hFc
  have hre : ∀ ξ, Tendsto (fun n => P h n ξ) atTop (𝓝 (Fc ξ).re) := by
    intro ξ
    have h1 := (Complex.continuous_re.tendsto _).comp (hFTc ξ)
    simp only [Function.comp_def, Complex.ofReal_re] at h1
    exact (tendsto_add_atTop_iff_nat 1).mp h1
  have hreal : ∀ ξ, Fc ξ = (((Fc ξ).re : ℝ) : ℂ) := by
    intro ξ
    have h2 : Tendsto (fun n => ((P h (n + 1) ξ : ℝ) : ℂ)) atTop (𝓝 (((Fc ξ).re : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((tendsto_add_atTop_iff_nat 1).mpr (hre ξ))
    exact tendsto_nhds_unique (hFTc ξ) h2
  have hFcc : Continuous Fc :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hGi.ofReal
  refine ⟨G, fun ω => (Fc (ω / (2 * Real.pi))).re, hGc, hG01, G_boundary hGc hGsupp,
    ?_, ?_, ?_, ?_⟩
  · exact Complex.continuous_re.comp (hFcc.comp (continuous_id.div_const _))
  · intro ω
    have : ∀ ξ, (Fc (-ξ)).re = (Fc ξ).re := fun ξ =>
      tendsto_nhds_unique (hre (-ξ)) (by simpa [P_neg] using hre ξ)
    simp only
    rw [neg_div, this]
  · intro ω
    have := hreal (ω / (2 * Real.pi))
    rw [← this]
    simp only [hFc]
    rw [ft_def]
    congr 1; funext v
    rw [mul_comm]; congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  · intro ω; exact hre _



private lemma inversion_formula (G Φ : ℝ → ℝ) (hGc : Continuous G) (hGi : Integrable G)
    (hΦi : Integrable Φ)
    (hF : ∀ ω : ℝ, ∫ v : ℝ, (G v : ℂ) * Complex.exp (-(Complex.I * ω * v)) = (Φ ω : ℂ)) (x : ℝ) :
    (G x : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ ω : ℝ, (Φ ω : ℂ) * Complex.exp (Complex.I * ω * x) := by
  set f : ℝ → ℂ := fun v => (G v : ℂ) with hf
  have hfc : Continuous f := Complex.continuous_ofReal.comp hGc
  have hfi : Integrable f := hGi.ofReal
  have hpi : (2 * Real.pi) ≠ 0 := by have := Real.pi_pos; positivity
  have hFT : ∀ ξ : ℝ, 𝓕 f ξ = (Φ (2 * Real.pi * ξ) : ℂ) := by
    intro ξ
    rw [ft_def, ← hF]
    congr 1; funext v
    rw [mul_comm]; congr 2; push_cast; ring
  have hint : Integrable (𝓕 f) := by
    have : 𝓕 f = fun ξ => ((Φ (2 * Real.pi * ξ) : ℝ) : ℂ) := funext hFT
    rw [this]
    exact (hΦi.comp_mul_left' hpi).ofReal
  have hinv := Continuous.fourierInv_fourier_eq hfc hfi hint
  have hx := congrFun hinv x
  rw [Real.fourierInv_eq'] at hx
  have e1 : ∀ ξ : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) • 𝓕 f ξ =
      (fun ω : ℝ => (Φ ω : ℂ) * Complex.exp (Complex.I * ω * x)) (2 * Real.pi * ξ) := by
    intro ξ
    rw [hFT, smul_eq_mul, mul_comm]
    congr 2
    simp [real_inner_eq_re_inner]
    push_cast; ring
  simp_rw [e1] at hx
  rw [MeasureTheory.Measure.integral_comp_mul_left (fun ω : ℝ => (Φ ω : ℂ) * Complex.exp (Complex.I * ω * x))
    (2 * Real.pi)] at hx
  rw [show (G x : ℂ) = f x from rfl, ← hx, Complex.real_smul]
  congr 1
  rw [abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  push_cast
  field_simp



private lemma exp_form (ω v : ℝ) :
    Complex.exp (-(Complex.I * ω * v)) = Complex.exp (((-(ω * v) : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

private theorem weight_main (h : ℝ) (hh : 0 < h) :
    ∃ Ψ Φ : ℝ → ℝ, Continuous Ψ ∧ (∀ v, 0 ≤ Ψ v ∧ Ψ v ≤ 1) ∧ (∀ v, v ∉ Set.Ioo 0 h → Ψ v = 0) ∧
      Continuous Φ ∧ (∀ ω, Φ (-ω) = Φ ω) ∧ MeasureTheory.Integrable Φ ∧
      -- (a)
      (∀ ω : ℝ, ∫ v : ℝ, (Ψ v : ℂ) * Complex.exp (-(Complex.I * ω * v)) =
          Complex.exp (-(Complex.I * ω * h / 2)) * (Φ ω : ℂ)) ∧
      -- (b)
      (∀ ω : ℝ, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω) ∧
      -- (c)
      (∀ ω : ℝ, 1 ≤ Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) →
          |Φ ω| ≤ h / 2 * Real.exp 4 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) *
            Real.exp (-(2 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2))))) ∧
      -- (d)
      (∀ T : ℝ, 0 < T → 1 ≤ Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) →
          ∫ ω in {ω : ℝ | T < |ω|}, |Φ ω| ≤
            10 ^ 3 * (Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) + 1) ^ 2 *
              Real.exp (-(2 * Real.sqrt (3 * h * T / (2 * Real.pi ^ 2))))) ∧
      -- (e)
      (∀ v : ℝ, (Ψ v : ℂ) =
          (1 / (2 * Real.pi) : ℝ) * ∫ ω : ℝ, (Φ ω : ℂ) * Complex.exp (Complex.I * ω * (v - h / 2))) := by
  obtain ⟨G, Φ, hGc, hG01, hGb, hΦc, hΦe, hFT, hPlim⟩ := phi_facts hh
  have hGsupp : ∀ x, h / 2 < |x| → G x = 0 := fun x hx => hGb x hx.le
  have hGi : Integrable G := G_integrable hGc hG01 hGsupp
  have hpi := Real.pi_pos
  -- the cosine formula
  have hint_c : ∀ ω : ℝ, Integrable (fun v : ℝ => (G v : ℂ) * Complex.exp (-(Complex.I * ω * v))) := by
    intro ω
    refine Integrable.mono' hGi ?_ (Eventually.of_forall (fun v => ?_))
    · exact (Complex.continuous_ofReal.comp hGc).aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    · rw [norm_mul, exp_form, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hG01 v).1]
  have hcos : ∀ ω : ℝ, Φ ω = ∫ v : ℝ, G v * Real.cos (ω * v) := by
    intro ω
    calc Φ ω = ((Φ ω : ℝ) : ℂ).re := (Complex.ofReal_re _).symm
      _ = (∫ v : ℝ, (G v : ℂ) * Complex.exp (-(Complex.I * ω * v))).re := by rw [hFT ω]
      _ = ∫ v : ℝ, ((G v : ℂ) * Complex.exp (-(Complex.I * ω * v))).re :=
          (integral_re (hint_c ω)).symm
      _ = ∫ v : ℝ, G v * Real.cos (ω * v) := by
          congr 1; funext v
          rw [exp_form, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have h0 : Φ 0 = h / 2 := by
    refine tendsto_nhds_unique (hPlim 0) (tendsto_const_nhds.congr (fun n => ?_))
    simp [P]
  have hmass : ∫ v : ℝ, G v = h / 2 := by
    have := hcos 0
    simp only [zero_mul, Real.cos_zero, mul_one] at this
    rw [← this, h0]
  have hGcosi : ∀ ω : ℝ, Integrable (fun v : ℝ => G v * Real.cos (ω * v)) := by
    intro ω
    refine Integrable.mono' hGi ?_ (Eventually.of_forall (fun v => ?_))
    · exact (hGc.mul (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hG01 v).1]
      calc G v * |Real.cos (ω * v)| ≤ G v * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hG01 v).1
        _ = G v := mul_one _
  -- (b)
  have hb : ∀ ω : ℝ, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω := by
    intro ω
    constructor
    · rw [hcos ω, ← hmass, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hGi (Eventually.of_forall (fun v => ?_))
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hG01 v).1]
      calc G v * |Real.cos (ω * v)| ≤ G v * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hG01 v).1
        _ = G v := mul_one _
    · rw [hcos ω]
      calc h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) = ∫ v : ℝ, G v * (1 - ω ^ 2 * h ^ 2 / 8) := by
            rw [integral_mul_const, hmass]
        _ ≤ ∫ v : ℝ, G v * Real.cos (ω * v) := by
            refine integral_mono (hGi.mul_const _) (hGcosi ω) (fun v => ?_)
            by_cases hv : h / 2 ≤ |v|
            · rw [hGb v hv]; simp
            · have hv' : |v| < h / 2 := not_le.mp hv
              have h1 : v ^ 2 ≤ (h / 2) ^ 2 := by
                have := sq_abs v
                nlinarith [abs_nonneg v]
              have h2 := Real.one_sub_sq_div_two_le_cos (x := ω * v)
              have h3 : 1 - ω ^ 2 * h ^ 2 / 8 ≤ 1 - (ω * v) ^ 2 / 2 := by
                have : (ω * v) ^ 2 = ω ^ 2 * v ^ 2 := by ring
                rw [this]
                have : ω ^ 2 * v ^ 2 ≤ ω ^ 2 * (h / 2) ^ 2 :=
                  mul_le_mul_of_nonneg_left h1 (sq_nonneg ω)
                nlinarith
              exact mul_le_mul_of_nonneg_left (h3.trans h2) (hG01 v).1
  -- (c)
  have hc : ∀ ω : ℝ, 1 ≤ Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) →
      |Φ ω| ≤ h / 2 * Real.exp 4 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) *
        Real.exp (-(2 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)))) := by
    intro ω hJ
    set J := Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) with hJdef
    have hJ2 : J ^ 2 = 3 * h * |ω| / (2 * Real.pi ^ 2) := Real.sq_sqrt (by positivity)
    have hω : ω ≠ 0 := by
      intro h0'
      rw [h0'] at hJ2
      simp at hJ2
      nlinarith
    have habs : 0 < |ω| := abs_pos.mpr hω
    have hs : ∀ j : ℕ, |Real.sinc (π * aj h j * (ω / (2 * π)))| ≤ 1 := fun j =>
      Real.abs_sinc_le_one _
    have hs2 : ∀ j : ℕ, j + 1 ≤ ⌊J⌋₊ →
        |Real.sinc (π * aj h j * (ω / (2 * π)))| ≤ (((j : ℝ) + 1) ^ 2) / J ^ 2 := by
      intro j _
      have e : π * aj h j * (ω / (2 * π)) = ω * (3 * h / (2 * π ^ 2 * ((j : ℝ) + 1) ^ 2)) := by
        unfold aj; field_simp
      have habs' : |π * aj h j * (ω / (2 * π))| = J ^ 2 / ((j : ℝ) + 1) ^ 2 := by
        rw [e, abs_mul, abs_of_pos (by positivity : 0 < 3 * h / (2 * π ^ 2 * ((j : ℝ) + 1) ^ 2)), hJ2]
        field_simp
      have hne : π * aj h j * (ω / (2 * π)) ≠ 0 := by
        intro h0'
        rw [h0', abs_zero] at habs'
        have : 0 < J ^ 2 / ((j : ℝ) + 1) ^ 2 := by
          have : 0 < J := by linarith
          positivity
        linarith
      refine (abs_sinc_le_inv hne).trans (le_of_eq ?_)
      rw [habs']
      field_simp
    have hJ1 : 1 ≤ J := hJ
    have hbound : ∀ n : ℕ, ⌊J⌋₊ ≤ n → |P h n (ω / (2 * π))| ≤
        h / 2 * (Real.exp 4 * J * Real.exp (-2 * J)) := by
      intro n hn
      have h1 := prod_abs_le J hJ1 (fun j => Real.sinc (π * aj h j * (ω / (2 * π)))) hs hs2 n hn
      have h2 := fact_ratio_le J hJ1
      have h3 : |P h n (ω / (2 * π))| ≤ h / 2 * ∏ j ∈ Finset.range n,
          |Real.sinc (π * aj h j * (ω / (2 * π)))| := by
        unfold P
        rw [abs_mul, abs_mul, Finset.abs_prod, abs_of_pos (by positivity : 0 < h / 2)]
        have := Real.abs_sinc_le_one (π * (h / 2) * (ω / (2 * π)))
        have hp : 0 ≤ ∏ j ∈ Finset.range n, |Real.sinc (π * aj h j * (ω / (2 * π)))| :=
          Finset.prod_nonneg (fun _ _ => abs_nonneg _)
        calc h / 2 * |Real.sinc (π * (h / 2) * (ω / (2 * π)))| *
              ∏ j ∈ Finset.range n, |Real.sinc (π * aj h j * (ω / (2 * π)))|
            ≤ h / 2 * 1 * ∏ j ∈ Finset.range n, |Real.sinc (π * aj h j * (ω / (2 * π)))| := by
              gcongr
          _ = _ := by ring
      calc |P h n (ω / (2 * π))| ≤ h / 2 * ∏ j ∈ Finset.range n,
            |Real.sinc (π * aj h j * (ω / (2 * π)))| := h3
        _ ≤ h / 2 * (((⌊J⌋₊.factorial : ℝ) ^ 2) / J ^ (2 * ⌊J⌋₊)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hlim := (hPlim ω).abs
    have := le_of_tendsto hlim (eventually_atTop.mpr ⟨⌊J⌋₊, hbound⟩)
    calc |Φ ω| ≤ h / 2 * (Real.exp 4 * J * Real.exp (-2 * J)) := this
      _ = h / 2 * Real.exp 4 * J * Real.exp (-(2 * J)) := by
          rw [show -2 * J = -(2 * J) by ring]; ring
  obtain ⟨hΦi, hd⟩ := integrable_and_tail h hh Φ hΦc hΦe hc
  -- the weight
  refine ⟨fun v => G (v - h / 2), Φ, hGc.comp (continuous_id.sub continuous_const),
    fun v => hG01 _, ?_, hΦc, hΦe, hΦi, ?_, hb, hc, hd, ?_⟩
  · intro v hv
    apply hGb
    rw [Set.mem_Ioo, not_and_or] at hv
    rcases hv with hv | hv
    · exact le_abs.mpr (Or.inr (by linarith [not_lt.mp hv]))
    · exact le_abs.mpr (Or.inl (by linarith [not_lt.mp hv]))
  · intro ω
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun v : ℝ => ((G (v - h / 2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * v))) (h / 2)
    rw [← hshift]
    have : ∀ x : ℝ, ((G (x + h / 2 - h / 2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * ((x + h / 2 : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * ω * h / 2)) * ((G x : ℂ) * Complex.exp (-(Complex.I * ω * x))) := by
      intro x
      rw [add_sub_cancel_right]
      have : Complex.exp (-(Complex.I * ω * ((x + h / 2 : ℝ) : ℂ))) =
          Complex.exp (-(Complex.I * ω * h / 2)) * Complex.exp (-(Complex.I * ω * x)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    simp only [this]
    rw [integral_const_mul, hFT ω]
  · intro v
    have := inversion_formula G Φ hGc hGi hΦi hFT (v - h / 2)
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat] at this
    show ((G (v - h / 2) : ℝ) : ℂ) = _
    rw [this]
    push_cast
    ring



end WeightLemma

namespace CarmichaelShort

private theorem weight_lemma_main (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) :
    ∃ Ψ Φ : ℝ → ℝ, Continuous Ψ ∧ (∀ v, 0 ≤ Ψ v ∧ Ψ v ≤ 1) ∧ (∀ v, v ∉ Set.Ioo 0 h → Ψ v = 0) ∧
      Continuous Φ ∧ (∀ ω, Φ (-ω) = Φ ω) ∧ MeasureTheory.Integrable Φ ∧
      -- (a)
      (∀ ω : ℝ, ∫ v : ℝ, (Ψ v : ℂ) * Complex.exp (-(Complex.I * ω * v)) =
          Complex.exp (-(Complex.I * ω * h / 2)) * (Φ ω : ℂ)) ∧
      -- (b)
      (∀ ω : ℝ, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω) ∧
      -- (c)
      (∀ ω : ℝ, 1 ≤ Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) →
          |Φ ω| ≤ h / 2 * Real.exp 4 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) *
            Real.exp (-(2 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2))))) ∧
      -- (d)
      (∀ T : ℝ, 0 < T → 1 ≤ Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) →
          ∫ ω in {ω : ℝ | T < |ω|}, |Φ ω| ≤
            10 ^ 3 * (Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) + 1) ^ 2 *
              Real.exp (-(2 * Real.sqrt (3 * h * T / (2 * Real.pi ^ 2))))) ∧
      -- (e)
      (∀ v : ℝ, (Ψ v : ℂ) =
          (1 / (2 * Real.pi) : ℝ) * ∫ ω : ℝ, (Φ ω : ℂ) * Complex.exp (Complex.I * ω * (v - h / 2))) := by
  exact WeightLemma.weight_main h hh

end CarmichaelShort

private theorem solution_local (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) :
    ∃ Ψ Φ : ℝ → ℝ, Continuous Ψ ∧ (∀ v, 0 ≤ Ψ v ∧ Ψ v ≤ 1) ∧ (∀ v, v ∉ Set.Ioo 0 h → Ψ v = 0) ∧
      Continuous Φ ∧ (∀ ω, Φ (-ω) = Φ ω) ∧ MeasureTheory.Integrable Φ ∧
      -- (a)
      (∀ ω : ℝ, ∫ v : ℝ, (Ψ v : ℂ) * Complex.exp (-(Complex.I * ω * v)) =
          Complex.exp (-(Complex.I * ω * h / 2)) * (Φ ω : ℂ)) ∧
      -- (b)
      (∀ ω : ℝ, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω) ∧
      -- (c)
      (∀ ω : ℝ, 1 ≤ Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) →
          |Φ ω| ≤ h / 2 * Real.exp 4 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) *
            Real.exp (-(2 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2))))) ∧
      -- (d)
      (∀ T : ℝ, 0 < T → 1 ≤ Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) →
          ∫ ω in {ω : ℝ | T < |ω|}, |Φ ω| ≤
            10 ^ 3 * (Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) + 1) ^ 2 *
              Real.exp (-(2 * Real.sqrt (3 * h * T / (2 * Real.pi ^ 2))))) ∧
      -- (e)
      (∀ v : ℝ, (Ψ v : ℂ) =
          (1 / (2 * Real.pi) : ℝ) * ∫ ω : ℝ, (Φ ω : ℂ) * Complex.exp (Complex.I * ω * (v - h / 2))) :=
  CarmichaelShort.weight_lemma_main h hh hh1


theorem _root_.P2MRelease.sol_CarmichaelShort_weight_lemma (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) :
    ∃ Ψ Φ : ℝ → ℝ, Continuous Ψ ∧ (∀ v, 0 ≤ Ψ v ∧ Ψ v ≤ 1) ∧ (∀ v, v ∉ Set.Ioo 0 h → Ψ v = 0) ∧
      Continuous Φ ∧ (∀ ω, Φ (-ω) = Φ ω) ∧ MeasureTheory.Integrable Φ ∧
      -- (a)
      (∀ ω : ℝ, ∫ v : ℝ, (Ψ v : ℂ) * Complex.exp (-(Complex.I * ω * v)) =
          Complex.exp (-(Complex.I * ω * h / 2)) * (Φ ω : ℂ)) ∧
      -- (b)
      (∀ ω : ℝ, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω) ∧
      -- (c)
      (∀ ω : ℝ, 1 ≤ Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) →
          |Φ ω| ≤ h / 2 * Real.exp 4 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2)) *
            Real.exp (-(2 * Real.sqrt (3 * h * |ω| / (2 * Real.pi ^ 2))))) ∧
      -- (d)
      (∀ T : ℝ, 0 < T → 1 ≤ Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) →
          ∫ ω in {ω : ℝ | T < |ω|}, |Φ ω| ≤
            10 ^ 3 * (Real.sqrt (3 * h * T / (2 * Real.pi ^ 2)) + 1) ^ 2 *
              Real.exp (-(2 * Real.sqrt (3 * h * T / (2 * Real.pi ^ 2))))) ∧
      -- (e)
      (∀ v : ℝ, (Ψ v : ℂ) =
          (1 / (2 * Real.pi) : ℝ) * ∫ ω : ℝ, (Φ ω : ℂ) * Complex.exp (Complex.I * ω * (v - h / 2))) := by
  exact CarmichaelShort.weight_lemma_main h hh hh1
