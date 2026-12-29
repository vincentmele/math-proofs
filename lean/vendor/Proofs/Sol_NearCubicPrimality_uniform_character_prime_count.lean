/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `NearCubicPrimality.uniform_character_prime_count`, Prove2Me theorem 3faa251d-94bd-5d76-b22c-6dbba600cdfb
  https://prove2.me/theorems/3faa251d-94bd-5d76-b22c-6dbba600cdfb
Submission 47166142-465c-4ecf-9a91-70c44c56d473 by Chengu Wang,
  submitted 2026-12-20 07:38 UTC, accepted 2026-12-20 07:48 UTC.
Statement by Chengu Wang, published 2026-12-20 07:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-20 07:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_NearCubicPrimality_uniform_character_prime_count`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Theorems.Thm_NearCubicPrimality_uniform_character_theta_count
import Mathlib.NumberTheory.AbelSummation

open NearCubicPrimality MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 1200000

theorem _root_.P2MRelease.sol_NearCubicPrimality_uniform_character_prime_count (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (x : ℝ), 4 ≤ x →
      let P := (Finset.range (⌊x⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ x/2 < (r:ℝ) ∧ (r:ℝ) ≤ x)
      ‖(∑ r ∈ P, χ (r : ZMod M)) - (if χ = 1 then ((∫ v in x/2..x, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt x * Real.log ((M:ℝ)*x) := by
  classical
  obtain ⟨C,hC,hθ⟩ := uniform_character_theta_count hGRH
  refine ⟨4*C,by positivity,?_⟩
  intro M inst χ x hx
  let y := x/2
  have hy : 2 ≤ y := by dsimp[y]; linarith
  have hyx : y ≤ x := by dsimp[y]; linarith
  have hyp : 0 < y := by linarith
  have hxp : 0 < x := by linarith
  have hMp : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hlogMx : 0 ≤ Real.log ((M:ℝ)*x) := Real.log_nonneg (by nlinarith [mul_nonneg (show 0 ≤ (M:ℝ)-1 by linarith) hxp.le])
  let P := (Finset.range (⌊x⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ y < (r:ℝ) ∧ (r:ℝ) ≤ x)
  let c (r : ℕ) : ℂ := if Nat.Prime r then ((Real.log r:ℝ):ℂ)*χ (r:ZMod M) else 0
  let T (t : ℝ) : ℂ := ∑ r ∈ Finset.Icc 0 ⌊t⌋₊, c r
  let f (t : ℝ) : ℂ := ((Real.log t)⁻¹:ℝ)
  let f' (t : ℝ) : ℂ := ((-t⁻¹/(Real.log t)^2):ℝ)
  let δ : ℂ := if χ=1 then 1 else 0
  let A (t : ℝ) : ℂ := δ*(t:ℂ)
  let E (t : ℝ) : ℂ := T t-A t
  have hE (t : ℝ) (ht : 2 ≤ t) : ‖E t‖ ≤ C*Real.sqrt t*Real.log t*Real.log ((M:ℝ)*t) := by
    simpa [E,T,A,c,δ,ite_mul] using hθ M χ t ht
  have hlog (t : ℝ) (ht : t ∈ Set.Icc y x) : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  have hf' (t : ℝ) (ht : t ∈ Set.Icc y x) : HasDerivAt f (f' t) t := by
    have h := (Real.hasDerivAt_log (show t ≠ 0 by linarith [ht.1])).inv (hlog t ht).ne'
    exact h.ofReal_comp
  have hfc : ContinuousOn f' (Set.Icc y x) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have htlog : Real.log t ≠ 0 := (hlog t ht).ne'
    apply ContinuousAt.continuousWithinAt
    unfold f'
    apply Complex.continuous_ofReal.continuousAt.comp
    have hlog2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero _ htlog
    fun_prop
  have hderiv : Set.EqOn (deriv f) f' (Set.Icc y x) := fun t ht => (hf' t ht).deriv
  have hfint : IntegrableOn (deriv f) (Set.Icc y x) := hfc.integrableOn_Icc.congr_fun (fun t ht => (hderiv ht).symm) measurableSet_Icc
  have hAbel := sum_mul_eq_sub_sub_integral_mul c hyp.le hyx (fun t ht => (hf' t ht).differentiableAt) hfint
  rw [← intervalIntegral.integral_of_le hyx] at hAbel
  have hintEq : (∫ t in y..x, deriv f t * T t) = ∫ t in y..x, f' t * T t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hyx] at ht
    change deriv f t * T t = f' t * T t
    rw [hderiv ht]
  change (∑ r ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊, f r*c r) = f x*T x - f y*T y - ∫ t in y..x, deriv f t*T t at hAbel
  rw [hintEq] at hAbel
  have hP : P = (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime := by
    ext r
    simp only [P,Finset.mem_filter,Finset.mem_range,Finset.mem_Ioc,Nat.lt_succ_iff,
      Nat.floor_lt hyp.le,Nat.le_floor_iff hxp.le]
    tauto
  have hsum : (∑ r ∈ P, χ (r:ZMod M)) = f x*T x - f y*T y - ∫ t in y..x, f' t*T t := by
    rw [hP,Finset.sum_filter,← hAbel]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hp : Nat.Prime r
    · have h := Real.log_ne_zero_of_pos_of_ne_one (x := (r:ℝ)) (by exact_mod_cast hp.pos) (by exact_mod_cast hp.ne_one)
      simp only [hp,if_true,c,f]
      push_cast
      rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast h),one_mul]
    · simp [hp,c]
  have hfi : IntervalIntegrable f' volume y x := by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyx]; exact hfc.integrableOn_Icc
  have hfA : IntervalIntegrable (fun t => f' t * A t) volume y x := by
    have hAc : ContinuousOn A (Set.uIcc y x) := by unfold A; fun_prop
    have hfc' : ContinuousOn f' (Set.uIcc y x) := by rwa [Set.uIcc_of_le hyx]
    exact (hfc'.mul hAc).intervalIntegrable
  have hfT : IntervalIntegrable (fun t => f' t*T t) volume y x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyx]
    exact integrableOn_mul_sum_Icc c hyp.le hfc.integrableOn_Icc
  have hmain : δ*((∫ t in y..x, (Real.log t)⁻¹ : ℝ):ℂ) = f x*A x - f y*A y - ∫ t in y..x, f' t*A t := by
    have hAd (t : ℝ) : HasDerivAt A δ t := by
      have h := (hasDerivAt_id t).ofReal_comp.const_mul δ
      simpa [A] using h
    have hfi' : ∀ t ∈ Set.uIcc y x, HasDerivAt f (f' t) t := by simpa [Set.uIcc_of_le hyx] using hf'
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hfi' (fun t _ => hAd t) hfi (continuous_const.intervalIntegrable _ _)
    rw [show (fun t : ℝ => f t*δ) = (fun t => δ*f t) from funext (fun t => mul_comm _ _),intervalIntegral.integral_const_mul] at h
    unfold f at h
    rwa [intervalIntegral.integral_ofReal] at h
  have hdelta : (if χ=1 then ((∫ t in y..x, (Real.log t)⁻¹ : ℝ):ℂ) else 0) = δ*((∫ t in y..x, (Real.log t)⁻¹ : ℝ):ℂ) := by simp [δ,ite_mul]
  have heq : (∑ r ∈ P, χ (r:ZMod M)) - (if χ=1 then ((∫ t in y..x, (Real.log t)⁻¹ : ℝ):ℂ) else 0) =
      f x*E x - f y*E y - ∫ t in y..x, f' t*E t := by
    rw [hsum,hdelta,hmain]
    unfold E
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hfT hfA]
    ring
  let R := C*Real.sqrt x*Real.log ((M:ℝ)*x)
  have hR : 0 ≤ R := by dsimp[R]; positivity
  have hprod (t : ℝ) (ht : t ∈ Set.Icc y x) : C*Real.sqrt t*Real.log ((M:ℝ)*t) ≤ R := by
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have htlog : 0 ≤ Real.log ((M:ℝ)*t) := Real.log_nonneg (by nlinarith [mul_nonneg (show 0 ≤ (M:ℝ)-1 by linarith) ht0.le])
    dsimp[R]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) hC.le
    · exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left ht.2 hMp.le)
    · exact htlog
    · positivity
  have hbound (t : ℝ) (ht : t ∈ Set.Icc y x) : ‖f t*E t‖ ≤ R := by
    have hlogt := hlog t ht
    rw [norm_mul,show ‖f t‖=(Real.log t)⁻¹ by unfold f; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hlogt)]]
    calc
      _ ≤ (Real.log t)⁻¹*(C*Real.sqrt t*Real.log t*Real.log ((M:ℝ)*t)) := mul_le_mul_of_nonneg_left (hE t (by linarith [ht.1])) (by positivity)
      _ = C*Real.sqrt t*Real.log ((M:ℝ)*t) := by field_simp
      _ ≤ _ := hprod t ht
  have hbound' (t : ℝ) (ht : t ∈ Set.uIoc y x) : ‖f' t*E t‖ ≤ 2*R/y := by
    rw [Set.uIoc_of_le hyx] at ht
    have ht' : t ∈ Set.Icc y x := ⟨ht.1.le,ht.2⟩
    have ht0 : 0 < t := by linarith [ht.1]
    have hlogt := hlog t ht'
    have hlog2 : 1/2 ≤ Real.log t := by
      have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)) (show 2 ≤ t by linarith [ht.1])
      linarith [Real.log_two_gt_d9]
    have hnorm : ‖f' t‖ = (t*(Real.log t)^2)⁻¹ := by
      unfold f'; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr ht0.le)) (sq_nonneg _)),neg_div,neg_neg]
      field_simp
    rw [norm_mul,hnorm]
    calc
      _ ≤ (t*(Real.log t)^2)⁻¹*(C*Real.sqrt t*Real.log t*Real.log ((M:ℝ)*t)) :=
          mul_le_mul_of_nonneg_left (hE t (by linarith [ht.1])) (by positivity)
      _ = (C*Real.sqrt t*Real.log ((M:ℝ)*t))/(t*Real.log t) := by field_simp
      _ ≤ R/(y/2) := by
        have hden : y/2 ≤ t*Real.log t := by nlinarith [mul_le_mul ht.1.le hlog2 (by norm_num : 0 ≤ (1:ℝ)/2) ht0.le]
        gcongr
        exact hprod t ht'
      _ = _ := by ring
  have hI : ‖∫ t in y..x, f' t*E t‖ ≤ 2*R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound'
    rw [abs_of_nonneg (sub_nonneg.mpr hyx),show x-y=y by dsimp[y]; ring] at h
    simpa [div_mul_cancel₀ _ hyp.ne'] using h
  change ‖(∑ r ∈ P, χ (r:ZMod M)) - (if χ=1 then ((∫ t in y..x, (Real.log t)⁻¹ : ℝ):ℂ) else 0)‖ ≤ _
  rw [heq]
  have htri := norm_sub_le (f x*E x - f y*E y) (∫ t in y..x, f' t*E t)
  have htri' := norm_sub_le (f x*E x) (f y*E y)
  have hxB := hbound x ⟨hyx,le_rfl⟩
  have hyB := hbound y ⟨le_rfl,hyx⟩
  dsimp[R] at *
  linarith
