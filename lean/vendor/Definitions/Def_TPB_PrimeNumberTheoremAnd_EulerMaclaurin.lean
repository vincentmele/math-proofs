/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_PrimeNumberTheoremAnd_EulerMaclaurin`, Prove2Me definition bddc21c0-dc52-5c5f-9524-ca3db977b8b4
  https://prove2.me/api/v1/definitions/bddc21c0-dc52-5c5f-9524-ca3db977b8b4
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:59 UTC.)
Mechanical edits: this comment, and the renames of `B1` listed in
  `lean/vendor/CHANGES-FROM-PROVE2ME.md`. Otherwise the bundle, byte for byte.
-/
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.AbelSummation

section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
/-- The 1st Bernoulli function. -/
noncomputable def B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2
@[fun_prop]
lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin := by
  unfold B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin
  apply Measurable.aestronglyMeasurable
  exact (measurable_id.sub ((measurable_of_countable (f := (fun n : ℕ => (n : ℝ)))).comp measurable_id.nat_floor)).sub measurable_const
lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin x| ≤ 1 / 2 := by
  unfold B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]
lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp
lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)
lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin t) := by
    congr
    ext
    simp only [B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]
theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin a - f b * B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1_vendored_Def_TPB_PrimeNumberTheoremAnd_EulerMaclaurin
  push_cast
  ring
end
