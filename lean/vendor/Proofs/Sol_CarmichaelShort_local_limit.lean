/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.local_limit`, Prove2Me theorem 73c46099-e39f-5a85-a886-4b762783ee75
  https://prove2.me/theorems/73c46099-e39f-5a85-a886-4b762783ee75
Submission da424cab-9904-4022-82f9-cb54de7ba03d by vincentmele,
  submitted 2026-12-23 07:13 UTC, accepted 2026-12-23 07:16 UTC.
Statement by vincentmele, published 2026-12-22 21:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:16 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_local_limit`;
  24 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



section
open Complex
namespace LltAux

/-- One factor: `e^{-iρv}(1-ρ+ρe^{iv}) = exp(-ρ(1-ρ)v²/2 + r)` with `|r| ≤ ρ|v|³`, for `|v| ≤ 1/10`. -/
private theorem factor_expansion {ρ v : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (hv : |v| ≤ 1 / 10) :
    ∃ r : ℂ, ‖r‖ ≤ ρ * |v| ^ 3 ∧
      Complex.exp (-(I * ((ρ : ℂ) * (v : ℂ)))) * (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * Complex.exp (I * (v : ℂ))) =
        Complex.exp (((-(ρ * (1 - ρ) * v ^ 2 / 2) : ℝ) : ℂ) + r) := by
  set a : ℝ := |v| with ha
  have ha0 : 0 ≤ a := abs_nonneg v
  set s : ℂ := Complex.exp (I * (v : ℂ)) - 1 with hs
  have hs_norm : ‖s‖ ≤ a := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := v)
    simpa [hs, ha] using this
  set w : ℂ := (ρ : ℂ) * s with hw
  have hw_norm : ‖w‖ ≤ ρ * a := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0]
    exact mul_le_mul_of_nonneg_left hs_norm hρ0
  have hρa : ρ * a ≤ 1 / 20 := by nlinarith
  have hw1 : ‖w‖ < 1 := by linarith
  -- the third-order remainder of exp
  set u : ℂ := Complex.exp (I * (v : ℂ)) - (1 + I * (v : ℂ) - ((v : ℂ) ^ 2) / 2) with hu
  have hu_norm : ‖u‖ ≤ 2 / 9 * a ^ 3 := by
    have hx : ‖I * (v : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]; linarith
    have := Complex.exp_bound hx (n := 3) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 3, (I * (v : ℂ)) ^ m / (m.factorial : ℂ) =
        1 + I * (v : ℂ) - ((v : ℂ) ^ 2) / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hsum] at this
    have hn : ‖I * (v : ℂ)‖ = a := by
      rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]; simp [ha]
    rw [hn] at this
    simp only [Nat.succ_eq_add_one, Nat.factorial] at this
    norm_num at this
    linarith
  set t : ℂ := u - (v : ℂ) ^ 2 / 2 with ht
  have hts : s = I * (v : ℂ) + t := by
    rw [ht, hu, hs]; ring
  have ht_norm : ‖t‖ ≤ 0.53 * a ^ 2 := by
    have h1 : ‖t‖ ≤ ‖u‖ + ‖((v : ℂ) ^ 2 / 2)‖ := by
      rw [ht]; exact norm_sub_le _ _
    have h2 : ‖((v : ℂ) ^ 2 / 2)‖ = a ^ 2 / 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      simp [ha]
    rw [h2] at h1
    have : a ^ 3 ≤ a ^ 2 / 10 := by nlinarith
    nlinarith
  -- the logarithm
  have hne : (1 : ℂ) + w ≠ 0 := by
    intro h
    have : ‖w‖ = 1 := by
      have : w = -1 := by linear_combination h
      rw [this]; simp
    linarith
  set T : ℂ := Complex.log (1 + w) - (w - w ^ 2 / 2) with hT
  have hT_norm : ‖T‖ ≤ ‖w‖ ^ 3 / 2 := by
    have := Complex.norm_log_sub_logTaylor_le 2 hw1
    have htay : Complex.logTaylor 3 w = w - w ^ 2 / 2 := by
      simp [Complex.logTaylor, Finset.sum_range_succ]
      ring
    rw [htay] at this
    have hpos : 0 < 1 - ‖w‖ := by linarith
    have : ‖T‖ ≤ ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / 3 := by
      calc ‖T‖ = ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ := rfl
        _ ≤ ‖w‖ ^ (2 + 1) * (1 - ‖w‖)⁻¹ / (((2 : ℕ) : ℝ) + 1) := this
        _ = ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / 3 := by norm_num
    have hinv : (1 - ‖w‖)⁻¹ ≤ 20 / 19 := by
      rw [inv_le_comm₀ hpos (by norm_num)]; linarith
    have hw3 : 0 ≤ ‖w‖ ^ 3 := by positivity
    calc ‖T‖ ≤ ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / 3 := this
      _ ≤ ‖w‖ ^ 3 * (20 / 19) / 3 := by gcongr
      _ ≤ ‖w‖ ^ 3 / 2 := by nlinarith
  refine ⟨(ρ : ℂ) * u - (ρ : ℂ) ^ 2 * (I * (v : ℂ) * t) - (ρ : ℂ) ^ 2 * t ^ 2 / 2 + T, ?_, ?_⟩
  · have e1 : ‖(ρ : ℂ) * u‖ ≤ ρ * (2 / 9 * a ^ 3) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0]
      exact mul_le_mul_of_nonneg_left hu_norm hρ0
    have e2 : ‖(ρ : ℂ) ^ 2 * (I * (v : ℂ) * t)‖ ≤ ρ ^ 2 * (a * (0.53 * a ^ 2)) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0, norm_mul, norm_mul,
        Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, ← ha]
      gcongr
    have e3 : ‖(ρ : ℂ) ^ 2 * t ^ 2 / 2‖ ≤ ρ ^ 2 * (0.53 * a ^ 2) ^ 2 / 2 := by
      rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0]
      norm_num
      have : ‖t‖ ^ 2 ≤ (0.53 * a ^ 2) ^ 2 := by gcongr
      nlinarith [sq_nonneg ρ]
    have e4 : ‖T‖ ≤ (ρ * a) ^ 3 / 2 := by
      calc ‖T‖ ≤ ‖w‖ ^ 3 / 2 := hT_norm
        _ ≤ (ρ * a) ^ 3 / 2 := by gcongr
    calc ‖(ρ : ℂ) * u - (ρ : ℂ) ^ 2 * (I * (v : ℂ) * t) - (ρ : ℂ) ^ 2 * t ^ 2 / 2 + T‖
        ≤ ‖(ρ : ℂ) * u‖ + ‖(ρ : ℂ) ^ 2 * (I * (v : ℂ) * t)‖ + ‖(ρ : ℂ) ^ 2 * t ^ 2 / 2‖ + ‖T‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ ρ * (2 / 9 * a ^ 3) + ρ ^ 2 * (a * (0.53 * a ^ 2)) + ρ ^ 2 * (0.53 * a ^ 2) ^ 2 / 2
            + (ρ * a) ^ 3 / 2 := by linarith
      _ ≤ ρ * a ^ 3 := by
          have h3 : 0 ≤ a ^ 3 := by positivity
          have hρ2 : ρ ^ 2 ≤ ρ / 2 := by nlinarith
          have hρ3 : ρ ^ 3 ≤ ρ / 4 := by nlinarith [sq_nonneg ρ]
          have ha4 : a ^ 4 ≤ a ^ 3 / 10 := by nlinarith
          nlinarith [mul_nonneg hρ0 h3, mul_nonneg hρ0 (sq_nonneg ρ), mul_nonneg (sq_nonneg ρ) h3,
            mul_nonneg hρ0 (sub_nonneg.2 ha4), mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 ha4),
            mul_nonneg h3 (sub_nonneg.2 hρ2), mul_nonneg h3 (sub_nonneg.2 hρ3)]
  · have h1 : (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * Complex.exp (I * (v : ℂ))) = 1 + w := by
      rw [hw, hs]; push_cast; ring
    rw [h1, ← Complex.exp_log hne, ← Complex.exp_add]
    congr 1
    have hlog : Complex.log (1 + w) = (w - w ^ 2 / 2) + T := by rw [hT]; ring
    rw [hlog, hw, hts]
    push_cast
    rw [ht]
    linear_combination (-((ρ : ℂ) ^ 2 * (v : ℂ) ^ 2 / 2)) * Complex.I_sq


private theorem prod_exp_remainder {ι : Type*} [DecidableEq ι] (s : Finset ι) (f c : ι → ℂ) (B : ι → ℝ)
    (h : ∀ i ∈ s, ∃ r : ℂ, ‖r‖ ≤ B i ∧ f i = Complex.exp (c i + r)) :
    ∃ r : ℂ, ‖r‖ ≤ ∑ i ∈ s, B i ∧ ∏ i ∈ s, f i = Complex.exp (∑ i ∈ s, c i + r) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r1, h1, e1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨r2, h2, e2⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨r1 + r2, (norm_add_le _ _).trans ?_, ?_⟩
    · rw [Finset.sum_insert ha]; linarith
    · rw [Finset.prod_insert ha, Finset.sum_insert ha, e1, e2, ← Complex.exp_add]
      congr 1; ring

private noncomputable def phi (ρ v : ℝ) : ℂ :=
  Complex.exp (-(I * ((ρ : ℂ) * (v : ℂ)))) * (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * Complex.exp (I * (v : ℂ)))

private theorem phi_expansion {ρ v : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (hv : |v| ≤ 1 / 10) :
    ∃ r : ℂ, ‖r‖ ≤ ρ * |v| ^ 3 ∧ phi ρ v = Complex.exp (((-(ρ * (1 - ρ) * v ^ 2 / 2) : ℝ) : ℂ) + r) :=
  factor_expansion hρ0 hρ hv

private theorem phi_norm {ρ v : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (hv : |v| ≤ 1 / 10) :
    ‖phi ρ v‖ ≤ Real.exp (-(ρ * (1 - ρ) * v ^ 2 / 4)) := by
  obtain ⟨r, hr, e⟩ := phi_expansion hρ0 hρ hv
  rw [e, Complex.norm_exp, Real.exp_le_exp]
  have hre : (((-(ρ * (1 - ρ) * v ^ 2 / 2) : ℝ) : ℂ) + r).re ≤ -(ρ * (1 - ρ) * v ^ 2 / 2) + ‖r‖ := by
    rw [Complex.add_re, Complex.ofReal_re]
    have := Complex.re_le_norm r
    linarith
  refine hre.trans ?_
  set a : ℝ := |v| with ha
  have ha0 : 0 ≤ a := abs_nonneg v
  have hsq : v ^ 2 = a ^ 2 := by rw [ha]; exact (sq_abs v).symm
  rw [hsq]
  have : ρ * a ^ 3 ≤ ρ * (1 - ρ) * a ^ 2 / 4 := by
    have h1 : a ^ 3 ≤ (1 - ρ) * a ^ 2 / 4 := by nlinarith [sq_nonneg a, mul_nonneg ha0 (sq_nonneg a)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hρ0]
  linarith

private theorem cpow_nat_eq (n : ℕ) (hn : n ≠ 0) (ω : ℝ) :
    ((n : ℂ)) ^ ((ω : ℂ) * I) = Complex.exp (I * ((ω * Real.log n : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn)]
  congr 1
  rw [← Complex.natCast_log]
  push_cast; ring

private theorem E_eq {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (hP : ∀ p ∈ P', p ≠ 0) (hq : ∀ j, qs j ≠ 0)
    (ρ ω : ℝ) :
    Complex.exp (-(I * (ω : ℂ) * ((ρ * ∑ p ∈ P', Real.log p + 1 / 2 * ∑ j, Real.log (qs j) : ℝ) : ℂ))) *
      ((∏ p ∈ P', (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * ((p : ℂ) ^ ((ω : ℂ) * I)))) *
        ∏ j, (1 + ((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * I)) / 2)
      = (∏ p ∈ P', phi ρ (ω * Real.log p)) * ∏ j, phi (1 / 2) (ω * Real.log (qs j)) := by
  have h1 : ∏ p ∈ P', (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * ((p : ℂ) ^ ((ω : ℂ) * I))) =
      ∏ p ∈ P', (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * Complex.exp (I * ((ω * Real.log p : ℝ) : ℂ))) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [cpow_nat_eq p (hP p hp)]
  have h2 : ∏ j, (1 + ((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * I)) / 2 =
      ∏ j, (((1 - 1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.exp (I * ((ω * Real.log (qs j) : ℝ) : ℂ))) := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [cpow_nat_eq (qs j) (hq j)]
    push_cast; ring
  have h3 : Complex.exp (-(I * (ω : ℂ) * ((ρ * ∑ p ∈ P', Real.log p + 1 / 2 * ∑ j, Real.log (qs j) : ℝ) : ℂ))) =
      (∏ p ∈ P', Complex.exp (-(I * ((ρ : ℂ) * ((ω * Real.log p : ℝ) : ℂ))))) *
        ∏ j, Complex.exp (-(I * (((1 / 2 : ℝ) : ℂ) * ((ω * Real.log (qs j) : ℝ) : ℂ)))) := by
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    push_cast
    have e1 : ∑ x ∈ P', -(I * ((ρ : ℂ) * ((ω : ℂ) * Complex.log (x : ℂ)))) =
        -(I * (ω : ℂ) * ∑ i ∈ P', (ρ : ℂ) * Complex.log (i : ℂ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have e2 : ∑ x : Fin k, -(I * ((1 / 2 : ℂ) * ((ω : ℂ) * Complex.log ((qs x : ℕ) : ℂ)))) =
        -(I * (ω : ℂ) * ∑ i : Fin k, (1 / 2 : ℂ) * Complex.log ((qs i : ℕ) : ℂ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e1, e2, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [h1, h2, h3]
  simp only [phi, Finset.prod_mul_distrib]
  ring


private theorem sum_identity {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ ω c : ℝ) :
    (∑ p ∈ P', -(ρ * (1 - ρ) * (ω * Real.log p) ^ 2 / c)) +
      ∑ j : Fin k, -(1 / 2 * (1 - 1 / 2) * (ω * Real.log (qs j)) ^ 2 / c) =
    -(ω ^ 2 * (ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 + 1 / 4 * ∑ j, Real.log (qs j) ^ 2) / c) := by
  have e1 : ∑ p ∈ P', -(ρ * (1 - ρ) * (ω * Real.log p) ^ 2 / c) =
      -(ω ^ 2 * (ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2) / c) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have e2 : ∑ j : Fin k, -(1 / 2 * (1 - 1 / 2) * (ω * Real.log (qs j)) ^ 2 / c) =
      -(ω ^ 2 * (1 / 4 * ∑ j, Real.log (qs j) ^ 2) / c) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e1, e2]; ring

private theorem E_form {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ L ω : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (hP : ∀ p ∈ P', 0 ≤ Real.log p ∧ Real.log p ≤ L) (hq : ∀ j, 0 ≤ Real.log (qs j) ∧ Real.log (qs j) ≤ L)
    (hω : |ω| * L ≤ 1 / 10) :
    ∃ R : ℂ, ‖R‖ ≤ (ρ * P'.card + k / 2) * (|ω| ^ 3 * L ^ 3) ∧
      (∏ p ∈ P', phi ρ (ω * Real.log p)) * ∏ j, phi (1 / 2) (ω * Real.log (qs j)) =
        Complex.exp (((-(ω ^ 2 * (ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 +
          1 / 4 * ∑ j, Real.log (qs j) ^ 2) / 2) : ℝ) : ℂ) + R) := by
  have hv : ∀ x, 0 ≤ x → x ≤ L → |ω * x| ≤ 1 / 10 := by
    intro x hx0 hxL
    rw [abs_mul, abs_of_nonneg hx0]
    calc |ω| * x ≤ |ω| * L := mul_le_mul_of_nonneg_left hxL (abs_nonneg ω)
      _ ≤ 1 / 10 := hω
  have hb : ∀ x, 0 ≤ x → x ≤ L → |ω * x| ^ 3 ≤ |ω| ^ 3 * L ^ 3 := by
    intro x hx0 hxL
    rw [abs_mul, abs_of_nonneg hx0, mul_pow]
    gcongr
  obtain ⟨r1, hr1, e1⟩ := prod_exp_remainder P' (fun p => phi ρ (ω * Real.log p))
      (fun p => (((-(ρ * (1 - ρ) * (ω * Real.log p) ^ 2 / 2) : ℝ)) : ℂ))
      (fun p => ρ * |ω * Real.log p| ^ 3)
      (fun p hp => phi_expansion hρ0 hρ (hv _ (hP p hp).1 (hP p hp).2))
  obtain ⟨r2, hr2, e2⟩ := prod_exp_remainder (Finset.univ : Finset (Fin k))
      (fun j => phi (1 / 2) (ω * Real.log (qs j)))
      (fun j => (((-(1 / 2 * (1 - 1 / 2) * (ω * Real.log (qs j)) ^ 2 / 2) : ℝ)) : ℂ))
      (fun j => 1 / 2 * |ω * Real.log (qs j)| ^ 3)
      (fun j _ => phi_expansion (by norm_num) le_rfl (hv _ (hq j).1 (hq j).2))
  refine ⟨r1 + r2, ?_, ?_⟩
  · have s1 : ∑ p ∈ P', ρ * |ω * Real.log p| ^ 3 ≤ P'.card * (ρ * (|ω| ^ 3 * L ^ 3)) := by
      have := Finset.sum_le_card_nsmul P' (fun p => ρ * |ω * Real.log p| ^ 3) (ρ * (|ω| ^ 3 * L ^ 3))
        (fun p hp => mul_le_mul_of_nonneg_left (hb _ (hP p hp).1 (hP p hp).2) hρ0)
      simpa using this
    have s2 : ∑ j : Fin k, 1 / 2 * |ω * Real.log (qs j)| ^ 3 ≤ k * (1 / 2 * (|ω| ^ 3 * L ^ 3)) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin k))
        (fun j => 1 / 2 * |ω * Real.log (qs j)| ^ 3) (1 / 2 * (|ω| ^ 3 * L ^ 3))
        (fun j _ => mul_le_mul_of_nonneg_left (hb _ (hq j).1 (hq j).2) (by norm_num))
      simpa using this
    calc ‖r1 + r2‖ ≤ ‖r1‖ + ‖r2‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · rw [e1, e2, ← Complex.exp_add]
    congr 1
    have : (∑ p ∈ P', (((-(ρ * (1 - ρ) * (ω * Real.log p) ^ 2 / 2) : ℝ)) : ℂ)) +
        ∑ j : Fin k, (((-(1 / 2 * (1 - 1 / 2) * (ω * Real.log (qs j)) ^ 2 / 2) : ℝ)) : ℂ) =
        (((-(ω ^ 2 * (ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 +
          1 / 4 * ∑ j, Real.log (qs j) ^ 2) / 2) : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_add, sum_identity]
    rw [← this]; ring

private theorem E_norm {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ L ω : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (hP : ∀ p ∈ P', 0 ≤ Real.log p ∧ Real.log p ≤ L) (hq : ∀ j, 0 ≤ Real.log (qs j) ∧ Real.log (qs j) ≤ L)
    (hω : |ω| * L ≤ 1 / 10) :
    ‖(∏ p ∈ P', phi ρ (ω * Real.log p)) * ∏ j, phi (1 / 2) (ω * Real.log (qs j))‖ ≤
      Real.exp (-(ω ^ 2 * (ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 +
          1 / 4 * ∑ j, Real.log (qs j) ^ 2) / 4)) := by
  have hv : ∀ x, 0 ≤ x → x ≤ L → |ω * x| ≤ 1 / 10 := by
    intro x hx0 hxL
    rw [abs_mul, abs_of_nonneg hx0]
    calc |ω| * x ≤ |ω| * L := mul_le_mul_of_nonneg_left hxL (abs_nonneg ω)
      _ ≤ 1 / 10 := hω
  rw [norm_mul, norm_prod, norm_prod, ← sum_identity P' qs ρ ω 4, Real.exp_add, Real.exp_sum, Real.exp_sum]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
  · exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun p hp => phi_norm hρ0 hρ (hv _ (hP p hp).1 (hP p hp).2))
  · exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun j _ => phi_norm (by norm_num) le_rfl (hv _ (hq j).1 (hq j).2))

open MeasureTheory in
private theorem gauss_moment3_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => |x| ^ 3 * Real.exp (-b * x ^ 2)) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := 3) (by norm_num)).norm
  refine h.congr (Filter.Eventually.of_forall (fun x => ?_))
  simp [Real.rpow_ofNat, Real.abs_exp]

open MeasureTheory in
private theorem gauss_moment3 {b : ℝ} (hb : 0 < b) : ∫ x : ℝ, |x| ^ 3 * Real.exp (-b * x ^ 2) = 1 / b ^ 2 := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := b) (by norm_num) (by norm_num) hb
  have e : ∫ x : ℝ, |x| ^ 3 * Real.exp (-b * x ^ 2) =
      2 * ∫ x in Set.Ioi (0 : ℝ), x ^ 3 * Real.exp (-b * x ^ 2) := by
    have := integral_comp_abs (f := fun x : ℝ => x ^ 3 * Real.exp (-b * x ^ 2))
    simpa [sq_abs] using this
  rw [e]
  have e2 : ∫ x in Set.Ioi (0 : ℝ), x ^ 3 * Real.exp (-b * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (3 : ℝ) * Real.exp (-b * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp [Real.rpow_ofNat]
  rw [e2, h]
  have : b ^ (-(3 + 1) / (2 : ℝ)) = 1 / b ^ 2 := by
    rw [show (-(3 + 1) / (2 : ℝ)) = -(2 : ℕ) by norm_num, Real.rpow_neg hb.le, Real.rpow_natCast, one_div]
  rw [this]
  norm_num [Real.Gamma_two]
  ring

open MeasureTheory in
private theorem gauss_lower {V ω₁ S A c₀ κ : ℝ} (hV : 0 < V) (hω₁ : 0 < ω₁) (hS : ω₁ ≤ S) (hA : 0 ≤ A)
    (hc0 : c₀ ≤ 1) (hκ : 0 ≤ κ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-S) S))
    (hlow : ∀ ω ∈ Set.Icc (-S) S,
      κ * (c₀ * Real.exp (-(V / 2) * ω ^ 2) - A * (|ω| ^ 3 * Real.exp (-(V / 2) * ω ^ 2)) -
        3 * (Real.exp (-(ω₁ ^ 2 * V / 8)) * Real.exp (-(V / 8) * ω ^ 2))) ≤ f ω) :
    κ * (c₀ * Real.sqrt (2 * Real.pi / V) - A * (4 / V ^ 2) -
      6 * Real.exp (-(ω₁ ^ 2 * V / 8)) * Real.sqrt (2 * Real.pi / V)) ≤ ∫ ω in Set.Icc (-S) S, f ω := by
  set e0 : ℝ := Real.exp (-(ω₁ ^ 2 * V / 8)) with he0
  have hV2 : 0 < V / 2 := by positivity
  have hV8 : 0 < V / 8 := by positivity
  have iG : Integrable (fun ω : ℝ => Real.exp (-(V / 2) * ω ^ 2)) := integrable_exp_neg_mul_sq hV2
  have iM : Integrable (fun ω : ℝ => |ω| ^ 3 * Real.exp (-(V / 2) * ω ^ 2)) :=
    gauss_moment3_integrable hV2
  have iT : Integrable (fun ω : ℝ => e0 * Real.exp (-(V / 8) * ω ^ 2)) :=
    (integrable_exp_neg_mul_sq hV8).const_mul e0
  set g : ℝ → ℝ := fun ω => κ * (c₀ * Real.exp (-(V / 2) * ω ^ 2) -
    A * (|ω| ^ 3 * Real.exp (-(V / 2) * ω ^ 2)) - 3 * (e0 * Real.exp (-(V / 8) * ω ^ 2))) with hg
  have ig : Integrable g :=
    (((iG.const_mul c₀).sub (iM.const_mul A)).sub (iT.const_mul 3)).const_mul κ
  have hint : ∫ ω, g ω = κ * (c₀ * Real.sqrt (2 * Real.pi / V) - A * (4 / V ^ 2) -
      6 * e0 * Real.sqrt (2 * Real.pi / V)) := by
    have h1 : ∫ ω : ℝ, Real.exp (-(V / 2) * ω ^ 2) = Real.sqrt (2 * Real.pi / V) := by
      rw [integral_gaussian]; congr 1; field_simp
    have h2 : ∫ ω : ℝ, |ω| ^ 3 * Real.exp (-(V / 2) * ω ^ 2) = 4 / V ^ 2 := by
      rw [gauss_moment3 hV2]; field_simp; ring
    have h3 : ∫ ω : ℝ, Real.exp (-(V / 8) * ω ^ 2) = 2 * Real.sqrt (2 * Real.pi / V) := by
      rw [integral_gaussian]
      have : Real.pi / (V / 8) = 2 ^ 2 * (2 * Real.pi / V) := by field_simp; ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    simp only [hg]
    rw [integral_const_mul, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, h1, h2, h3]
    · ring
    · exact iG.const_mul c₀
    · exact iM.const_mul A
    · exact (iG.const_mul c₀).sub (iM.const_mul A)
    · exact iT.const_mul 3
  have hmono : ∫ ω in Set.Icc (-S) S, g ω ≤ ∫ ω in Set.Icc (-S) S, f ω := by
    refine setIntegral_mono_on ig.integrableOn (hf.integrableOn_Icc) measurableSet_Icc ?_
    intro ω hω
    exact hlow ω hω
  have hcompl : ∫ ω in (Set.Icc (-S) S)ᶜ, g ω ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Icc.compl (fun ω hω => ?_)
    have hSω : S < |ω| := by
      by_contra hcon
      exact hω ⟨by linarith [(abs_le.1 (not_lt.1 hcon)).1], by linarith [(abs_le.1 (not_lt.1 hcon)).2]⟩
    have hsq : ω₁ ^ 2 ≤ ω ^ 2 := by
      have : ω₁ ≤ |ω| := by linarith
      calc ω₁ ^ 2 ≤ |ω| ^ 2 := by gcongr
        _ = ω ^ 2 := sq_abs ω
    have hGT : Real.exp (-(V / 2) * ω ^ 2) ≤ e0 * Real.exp (-(V / 8) * ω ^ 2) := by
      rw [he0, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg hV.le (sub_nonneg.2 hsq), mul_nonneg hV.le (sq_nonneg ω)]
    have hGpos : 0 < Real.exp (-(V / 2) * ω ^ 2) := Real.exp_pos _
    have hMnn : 0 ≤ A * (|ω| ^ 3 * Real.exp (-(V / 2) * ω ^ 2)) := by positivity
    simp only [hg]
    have : c₀ * Real.exp (-(V / 2) * ω ^ 2) - A * (|ω| ^ 3 * Real.exp (-(V / 2) * ω ^ 2)) -
        3 * (e0 * Real.exp (-(V / 8) * ω ^ 2)) ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos hκ this
  have hsplit : ∫ ω, g ω = (∫ ω in Set.Icc (-S) S, g ω) + ∫ ω in (Set.Icc (-S) S)ᶜ, g ω :=
    (integral_add_compl measurableSet_Icc ig).symm
  rw [← hint]
  linarith

private theorem pointwise_low {V ω₁ ω h κ Φ A c₀ : ℝ} {Eω : ℂ} (hV : 0 < V) (hω₁ : 0 ≤ ω₁) (hκ : κ = h / 2) (hh : 0 < h)
    (hh1 : h ≤ 1) (hΦ1 : |Φ| ≤ κ) (hΦ2 : κ * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ)
    (hω8 : ω ^ 2 * h ^ 2 / 8 ≤ 1) (hA : 0 ≤ A) (hc0 : c₀ = 1 - ω₁ ^ 2 / 8)
    (hnorm : ‖Eω‖ ≤ Real.exp (-(ω ^ 2 * V / 4)))
    (hsmall : |ω| ≤ ω₁ → ∃ R : ℂ, ‖R‖ ≤ 1 ∧ 2 * ‖R‖ ≤ A * |ω| ^ 3 ∧
      Eω = Complex.exp (((-(ω ^ 2 * V / 2) : ℝ) : ℂ) + R)) :
    κ * (c₀ * Real.exp (-(V / 2) * ω ^ 2) - A * (|ω| ^ 3 * Real.exp (-(V / 2) * ω ^ 2)) -
        3 * (Real.exp (-(ω₁ ^ 2 * V / 8)) * Real.exp (-(V / 8) * ω ^ 2))) ≤ Φ * Eω.re := by
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hG : 0 < Real.exp (-(V / 2) * ω ^ 2) := Real.exp_pos _
  have hΘ : 0 < Real.exp (-(ω₁ ^ 2 * V / 8)) * Real.exp (-(V / 8) * ω ^ 2) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hΦ0 : 0 ≤ Φ := le_trans (by nlinarith) hΦ2
  have hΦκ : Φ ≤ κ := (le_abs_self _).trans hΦ1
  have hre_ge : -‖Eω‖ ≤ Eω.re := by
    have := Complex.abs_re_le_norm Eω
    linarith [(abs_le.1 this).1]
  by_cases hcase : |ω| ≤ ω₁
  · obtain ⟨R, hR1, hR2, hE⟩ := hsmall hcase
    set G := Real.exp (-(V / 2) * ω ^ 2) with hGdef
    have hE' : Eω = (G : ℂ) * Complex.exp R := by
      rw [hE, Complex.exp_add, ← Complex.ofReal_exp]
      have : Real.exp (-(ω ^ 2 * V / 2)) = G := by rw [hGdef]; congr 1; ring
      rw [this]
    have hdiff : ‖Eω - G‖ ≤ G * (A * |ω| ^ 3) := by
      rw [hE']
      have : (G : ℂ) * Complex.exp R - G = G * (Complex.exp R - 1) := by ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hG.le]
      gcongr
      exact (Complex.norm_exp_sub_one_le hR1).trans hR2
    have hre : G - G * (A * |ω| ^ 3) ≤ Eω.re := by
      have h1 : Eω.re = G + (Eω - G).re := by simp
      have := Complex.abs_re_le_norm (Eω - G)
      have := (abs_le.1 this).1
      linarith
    have hω2 : ω ^ 2 ≤ ω₁ ^ 2 := by
      calc ω ^ 2 = |ω| ^ 2 := (sq_abs ω).symm
        _ ≤ ω₁ ^ 2 := by gcongr
    have hΦc : κ * c₀ ≤ Φ := by
      have : ω ^ 2 * h ^ 2 / 8 ≤ ω₁ ^ 2 / 8 := by
        have : ω ^ 2 * h ^ 2 ≤ ω ^ 2 := by
          have : h ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ω]
        linarith
      rw [hc0]; nlinarith
    have ha : 0 ≤ A * |ω| ^ 3 := by positivity
    have hΘ' := hΘ
    calc _ ≤ κ * (c₀ * G - A * (|ω| ^ 3 * G)) := by nlinarith [mul_nonneg hκ0.le hΘ.le]
      _ ≤ Φ * (G - G * (A * |ω| ^ 3)) := by
          have e1 : κ * c₀ * G ≤ Φ * G := mul_le_mul_of_nonneg_right hΦc hG.le
          have e2 : Φ * (G * (A * |ω| ^ 3)) ≤ κ * (G * (A * |ω| ^ 3)) :=
            mul_le_mul_of_nonneg_right hΦκ (by positivity)
          nlinarith
      _ ≤ Φ * Eω.re := mul_le_mul_of_nonneg_left hre hΦ0
  · replace hcase := not_le.1 hcase
    have hω2 : ω₁ ^ 2 ≤ ω ^ 2 := by
      calc ω₁ ^ 2 ≤ |ω| ^ 2 := by gcongr
        _ = ω ^ 2 := sq_abs ω
    have h1 : Real.exp (-(ω ^ 2 * V / 4)) ≤ Real.exp (-(ω₁ ^ 2 * V / 8)) * Real.exp (-(V / 8) * ω ^ 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg hV.le (sub_nonneg.2 hω2)]
    have h2 : Real.exp (-(V / 2) * ω ^ 2) ≤ Real.exp (-(ω ^ 2 * V / 4)) := by
      rw [Real.exp_le_exp]; nlinarith [mul_nonneg hV.le (sq_nonneg ω)]
    have hc1 : c₀ ≤ 1 := by rw [hc0]; nlinarith [sq_nonneg ω₁]
    have hAn : 0 ≤ A * (|ω| ^ 3 * Real.exp (-(V / 2) * ω ^ 2)) := by positivity
    have e1 : Φ * (-‖Eω‖) ≤ Φ * Eω.re := mul_le_mul_of_nonneg_left hre_ge hΦ0
    have e2 : Φ * ‖Eω‖ ≤ κ * ‖Eω‖ := mul_le_mul_of_nonneg_right hΦκ (norm_nonneg _)
    have e3 : κ * ‖Eω‖ ≤ κ * (Real.exp (-(ω₁ ^ 2 * V / 8)) * Real.exp (-(V / 8) * ω ^ 2)) :=
      mul_le_mul_of_nonneg_left (hnorm.trans h1) hκ0.le
    have e4 : κ * (c₀ * Real.exp (-(V / 2) * ω ^ 2) - A * (|ω| ^ 3 * Real.exp (-(V / 2) * ω ^ 2)) -
        3 * (Real.exp (-(ω₁ ^ 2 * V / 8)) * Real.exp (-(V / 8) * ω ^ 2))) ≤
        -(κ * (Real.exp (-(ω₁ ^ 2 * V / 8)) * Real.exp (-(V / 8) * ω ^ 2))) := by
      have : c₀ * Real.exp (-(V / 2) * ω ^ 2) ≤ Real.exp (-(ω ^ 2 * V / 4)) := by
        have := mul_le_mul_of_nonneg_right hc1 hG.le
        linarith
      have : c₀ * Real.exp (-(V / 2) * ω ^ 2) - A * (|ω| ^ 3 * Real.exp (-(V / 2) * ω ^ 2)) -
        3 * (Real.exp (-(ω₁ ^ 2 * V / 8)) * Real.exp (-(V / 8) * ω ^ 2)) ≤
        -(Real.exp (-(ω₁ ^ 2 * V / 8)) * Real.exp (-(V / 8) * ω ^ 2)) := by linarith
      nlinarith
    nlinarith


private theorem final_numeric {t V L M ω₁ e0 A : ℝ} (ht : 14 ≤ t) (hL : 1 ≤ L) (hM : M = t ^ 8) (hV0 : 0 < V)
    (hVl : M * L ^ 2 / 4 ≤ V) (hVu : V ≤ 2 * M * L ^ 2) (hω : ω₁ ^ 2 ≤ 1 / t ^ 4)
    (he0 : e0 ≤ 8 / t ^ 2) (hA : A = 3 * M * L ^ 3) :
    Real.sqrt (2 * Real.pi / V) * (1 - 10 / t) ≤
      (1 - ω₁ ^ 2 / 8) * Real.sqrt (2 * Real.pi / V) - A * (4 / V ^ 2) -
        6 * e0 * Real.sqrt (2 * Real.pi / V) := by
  obtain ⟨J, hJ⟩ : ∃ J, J = Real.sqrt (2 * Real.pi / V) := ⟨_, rfl⟩
  rw [← hJ]
  have ht0 : 0 < t := by linarith
  have hL0 : 0 < L := by linarith
  have hM0 : 0 < M := by rw [hM]; positivity
  have hJ0 : 0 ≤ J := by rw [hJ]; exact Real.sqrt_nonneg _
  have hJl : 1 / (t ^ 4 * L) ≤ J := by
    have h1 : (1 / (t ^ 4 * L)) ^ 2 ≤ 2 * Real.pi / V := by
      have h2 : (1 / (t ^ 4 * L)) ^ 2 = 1 / (M * L ^ 2) := by
        rw [hM]; field_simp
      rw [h2, div_le_div_iff₀ (by positivity) hV0]
      have : 0 ≤ M * L ^ 2 := by positivity
      nlinarith [Real.pi_gt_three, hVu]
    rw [hJ]
    calc 1 / (t ^ 4 * L) = Real.sqrt ((1 / (t ^ 4 * L)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (2 * Real.pi / V) := Real.sqrt_le_sqrt h1
  have hA1 : A * (4 / V ^ 2) ≤ 192 / (M * L) := by
    have h1 : (M * L ^ 2 / 4) ^ 2 ≤ V ^ 2 := by gcongr
    have h2 : 4 / V ^ 2 ≤ 4 / (M * L ^ 2 / 4) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
    have h3 : A * (4 / V ^ 2) ≤ A * (4 / (M * L ^ 2 / 4) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by rw [hA]; positivity)
    have h4 : A * (4 / (M * L ^ 2 / 4) ^ 2) = 192 / (M * L) := by
      rw [hA]; field_simp; ring
    linarith
  have hA2 : 192 / (M * L) ≤ 1 / (t ^ 5 * L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), hM]
    have : (192 : ℝ) ≤ t ^ 3 := by nlinarith [sq_nonneg t, mul_pos ht0 ht0]
    have h5 : 0 < t ^ 5 * L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h5.le]
  have hA3 : A * (4 / V ^ 2) ≤ J / t := by
    have : 1 / (t ^ 5 * L) ≤ J / t := by
      have : 1 / (t ^ 5 * L) = (1 / (t ^ 4 * L)) / t := by field_simp
      rw [this]; gcongr
    linarith
  have hu0 : 0 ≤ 1 / t := by positivity
  have hω8 : ω₁ ^ 2 / 8 * J ≤ (1 / t) * J := by
    have : ω₁ ^ 2 / 8 ≤ 1 / t := by
      have h0 : t ≤ t ^ 4 := by nlinarith [pow_pos ht0 3, mul_pos ht0 (pow_pos ht0 3)]
      have h1 : 1 / t ^ 4 ≤ 1 / t := one_div_le_one_div_of_le ht0 h0
      linarith
    gcongr
  have hA4 : A * (4 / V ^ 2) ≤ (1 / t) * J := by
    calc A * (4 / V ^ 2) ≤ J / t := hA3
      _ = (1 / t) * J := by ring
  have he : 6 * e0 * J ≤ 4 * (1 / t) * J := by
    have : 6 * e0 ≤ 4 * (1 / t) := by
      have h1 : 6 * e0 ≤ 48 / t ^ 2 := by
        calc 6 * e0 ≤ 6 * (8 / t ^ 2) := by gcongr
          _ = 48 / t ^ 2 := by ring
      have h2 : 48 / t ^ 2 ≤ 4 * (1 / t) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) ht0]; nlinarith
      linarith
    gcongr
  have e1 : (1 - ω₁ ^ 2 / 8) * J = J - ω₁ ^ 2 / 8 * J := by ring
  have e2 : J * (1 - 10 / t) = J - 10 * (1 / t) * J := by ring
  rw [e1, e2]
  nlinarith [mul_nonneg hu0 hJ0]

private theorem log_facts {X : ℝ} (hX : 16 ≤ X) {P' : Finset ℕ}
    (hP : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X) {k : ℕ} (qs : Fin k → ℕ)
    (hq : ∀ j, (qs j).Prime ∧ X / 3 < qs j ∧ (qs j : ℝ) ≤ X) :
    1 ≤ Real.log X ∧ (∀ p ∈ P', 3 * Real.log X / 4 ≤ Real.log p ∧ Real.log p ≤ Real.log X) ∧
      (∀ j, 0 ≤ Real.log (qs j) ∧ Real.log (qs j) ≤ Real.log X) := by
  have hX0 : 0 < X := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hL4 : 4 * Real.log 2 ≤ Real.log X := by
    have h1 : Real.log ((2 : ℝ) ^ 4) ≤ Real.log X :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpp, hp1, hp2⟩ := hP p hp
    have hXh : (0 : ℝ) < X / 2 := by linarith
    have hp0 : (0 : ℝ) < p := by linarith
    refine ⟨?_, Real.log_le_log hp0 hp2⟩
    have h1 : Real.log (X / 2) ≤ Real.log p := Real.log_le_log hXh hp1.le
    rw [Real.log_div hX0.ne' (by norm_num)] at h1
    linarith
  · intro j
    obtain ⟨hqp, hq1, hq2⟩ := hq j
    have h1 : (1 : ℝ) ≤ (qs j : ℝ) := by exact_mod_cast hqp.one_lt.le
    have hq0 : (0 : ℝ) < (qs j : ℝ) := by linarith
    exact ⟨Real.log_nonneg h1, Real.log_le_log hq0 hq2⟩

private theorem V_bounds {L ρ M : ℝ} {P' : Finset ℕ} {k : ℕ} (qs : Fin k → ℕ) (hL : 1 ≤ L) (hρ0 : 0 < ρ)
    (hρ : ρ ≤ 1 / 2) (hM : M = ρ * P'.card) (hMk : (k : ℝ) ≤ M)
    (hP' : ∀ p ∈ P', 3 * L / 4 ≤ Real.log p ∧ Real.log p ≤ L)
    (hq' : ∀ j, 0 ≤ Real.log (qs j) ∧ Real.log (qs j) ≤ L) :
    1 / 4 * M * L ^ 2 ≤ ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 + 1 / 4 * ∑ j, Real.log (qs j) ^ 2 ∧
    ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 + 1 / 4 * ∑ j, Real.log (qs j) ^ 2 ≤ 2 * M * L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hcard0 : (0 : ℝ) ≤ P'.card := Nat.cast_nonneg _
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hs1 : (P'.card : ℝ) * (3 * L / 4) ^ 2 ≤ ∑ p ∈ P', Real.log p ^ 2 := by
    have := Finset.card_nsmul_le_sum P' (fun p => Real.log p ^ 2) ((3 * L / 4) ^ 2)
      (fun p hp => by
        have := (hP' p hp).1
        have h0 : 0 ≤ 3 * L / 4 := by linarith
        exact pow_le_pow_left₀ h0 this 2)
    simpa using this
  have hs2 : ∑ p ∈ P', Real.log p ^ 2 ≤ (P'.card : ℝ) * L ^ 2 := by
    have := Finset.sum_le_card_nsmul P' (fun p => Real.log p ^ 2) (L ^ 2)
      (fun p hp => pow_le_pow_left₀ (by linarith [(hP' p hp).1]) (hP' p hp).2 2)
    simpa using this
  have hs3 : ∑ j, Real.log (qs j) ^ 2 ≤ (k : ℝ) * L ^ 2 := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin k)) (fun j => Real.log (qs j) ^ 2)
      (L ^ 2) (fun j _ => pow_le_pow_left₀ (hq' j).1 (hq' j).2 2)
    simpa using this
  have hs4 : 0 ≤ ∑ j, Real.log (qs j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hs5 : 0 ≤ ∑ p ∈ P', Real.log p ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have e3 : 0 ≤ M * L ^ 2 := by positivity
  constructor
  · have hρ1 : ρ / 2 ≤ ρ * (1 - ρ) := by nlinarith
    have e1 : (ρ / 2) * ((P'.card : ℝ) * (3 * L / 4) ^ 2) = 9 / 32 * M * L ^ 2 := by
      rw [hM]; ring
    have e2 : (ρ / 2) * ((P'.card : ℝ) * (3 * L / 4) ^ 2) ≤ ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 :=
      mul_le_mul hρ1 hs1 (by positivity) (by nlinarith)
    nlinarith
  · have e1 : ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 ≤ ρ * ((P'.card : ℝ) * L ^ 2) := by
      have : ρ * (1 - ρ) ≤ ρ := by nlinarith
      calc ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 ≤ ρ * (1 - ρ) * ((P'.card : ℝ) * L ^ 2) :=
            mul_le_mul_of_nonneg_left hs2 (by nlinarith)
        _ ≤ ρ * ((P'.card : ℝ) * L ^ 2) := mul_le_mul_of_nonneg_right this (by positivity)
    have e2 : ρ * ((P'.card : ℝ) * L ^ 2) = M * L ^ 2 := by rw [hM]; ring
    have e4 : (k : ℝ) * L ^ 2 ≤ M * L ^ 2 := mul_le_mul_of_nonneg_right hMk (by positivity)
    nlinarith

private theorem consts {M V L ωs : ℝ} (hL : 1 ≤ L) (hM : (14 : ℝ) ^ 8 ≤ M) (hVl : M * L ^ 2 / 4 ≤ V)
    (hωs : ωs = 1 / (10 * L)) :
    ∃ t ω₁ : ℝ, 14 ≤ t ∧ M = t ^ 8 ∧ M ^ (-(1 / 8 : ℝ)) = 1 / t ∧ 0 < ω₁ ∧
      ω₁ ≤ 2 / (t ^ 3 * L) ∧ ω₁ ≤ ωs ∧ ω₁ ^ 2 ≤ 1 / t ^ 4 ∧ ω₁ ^ 2 * V = t ^ 2 ∧
      Real.exp (-(ω₁ ^ 2 * V / 8)) ≤ 8 / t ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hVl
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = M ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have ht8 : t ^ 8 = M := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
  have ht0 : 0 ≤ t := by rw [htdef]; exact Real.rpow_nonneg hMpos.le _
  have ht14 : 14 ≤ t := by
    by_contra hlt
    have hlt' : t < 14 := not_le.1 hlt
    have : t ^ 8 < 14 ^ 8 := by gcongr
    linarith
  have htpos : 0 < t := by linarith
  have hMt : M = t ^ 8 := ht8.symm
  have hnegpow : M ^ (-(1 / 8 : ℝ)) = 1 / t := by
    rw [htdef, Real.rpow_neg hMpos.le]
    exact (one_div _).symm
  obtain ⟨sV, hsVdef⟩ : ∃ sV : ℝ, sV = Real.sqrt V := ⟨_, rfl⟩
  have hsV2 : sV ^ 2 = V := by rw [hsVdef]; exact Real.sq_sqrt hVpos.le
  have hsVpos : 0 < sV := by rw [hsVdef]; exact Real.sqrt_pos.2 hVpos
  have hsVge : t ^ 4 * L / 2 ≤ sV := by
    have h1 : (t ^ 4 * L / 2) ^ 2 ≤ V := by
      have : (t ^ 4 * L / 2) ^ 2 = M * L ^ 2 / 4 := by rw [hMt]; ring
      rw [this]; linarith
    rw [hsVdef]
    calc t ^ 4 * L / 2 = Real.sqrt ((t ^ 4 * L / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt V := Real.sqrt_le_sqrt h1
  have hω₁pos : 0 < t / sV := by positivity
  have hω₁le : t / sV ≤ 2 / (t ^ 3 * L) := by
    have : t / sV ≤ t / (t ^ 4 * L / 2) :=
      div_le_div_of_nonneg_left htpos.le (by positivity) hsVge
    calc t / sV ≤ t / (t ^ 4 * L / 2) := this
      _ = 2 / (t ^ 3 * L) := by field_simp
  have hω₁t2 : t / sV ≤ 1 / t ^ 2 := by
    refine hω₁le.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 ≤ t * L := by nlinarith
    nlinarith [pow_pos htpos 2]
  have hω₁sq : (t / sV) ^ 2 ≤ 1 / t ^ 4 := by
    calc (t / sV) ^ 2 ≤ (1 / t ^ 2) ^ 2 := pow_le_pow_left₀ hω₁pos.le hω₁t2 2
      _ = 1 / t ^ 4 := by field_simp
  have hωS : t / sV ≤ ωs := by
    refine hω₁le.trans ?_
    rw [hωs, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (20 : ℝ) ≤ t ^ 3 := by nlinarith [pow_pos htpos 2, mul_pos htpos htpos]
    nlinarith
  have hω₁V : (t / sV) ^ 2 * V = t ^ 2 := by
    rw [div_pow, hsV2]; field_simp
  have he0 : Real.exp (-((t / sV) ^ 2 * V / 8)) ≤ 8 / t ^ 2 := by
    rw [hω₁V]
    have h1 : t ^ 2 / 8 ≤ Real.exp (t ^ 2 / 8) := by linarith [Real.add_one_le_exp (t ^ 2 / 8)]
    have h2 : Real.exp (-(t ^ 2 / 8)) = (Real.exp (t ^ 2 / 8))⁻¹ := by
      rw [← Real.exp_neg]
    rw [h2]
    calc (Real.exp (t ^ 2 / 8))⁻¹ ≤ (t ^ 2 / 8)⁻¹ := inv_anti₀ (by positivity) h1
      _ = 8 / t ^ 2 := by field_simp
  exact ⟨t, t / sV, ht14, hMt, hnegpow, hω₁pos, hω₁le, hωS, hω₁sq, hω₁V, he0⟩

private theorem small_R {M L t ω₁ ω : ℝ} {R : ℂ} (hL : 0 < L) (ht : 14 ≤ t) (hM : M = t ^ 8)
    (hω₁ : ω₁ ≤ 2 / (t ^ 3 * L)) (hω : |ω| ≤ ω₁) (hR : ‖R‖ ≤ 3 / 2 * M * (|ω| ^ 3 * L ^ 3)) :
    ‖R‖ ≤ 1 ∧ 2 * ‖R‖ ≤ 3 * M * L ^ 3 * |ω| ^ 3 := by
  have htpos : 0 < t := by linarith
  refine ⟨?_, by nlinarith [pow_nonneg (abs_nonneg ω) 3, pow_pos hL 3]⟩
  have hu : L * |ω| ≤ 2 / t ^ 3 := by
    calc L * |ω| ≤ L * ω₁ := mul_le_mul_of_nonneg_left hω hL.le
      _ ≤ L * (2 / (t ^ 3 * L)) := mul_le_mul_of_nonneg_left hω₁ hL.le
      _ = 2 / t ^ 3 := by field_simp
  have hu3 : (L * |ω|) ^ 3 ≤ (2 / t ^ 3) ^ 3 := pow_le_pow_left₀ (by positivity) hu 3
  have e1 : |ω| ^ 3 * L ^ 3 = (L * |ω|) ^ 3 := by ring
  have e2 : 3 / 2 * M * (2 / t ^ 3) ^ 3 = 12 / t := by rw [hM]; field_simp; ring
  have : 3 / 2 * M * (|ω| ^ 3 * L ^ 3) ≤ 12 / t := by
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left hu3 (by rw [hM]; positivity)
  have h12 : 12 / t ≤ 1 := by rw [div_le_one htpos]; linarith
  linarith

private theorem W_identity {V : ℝ} (hV : 0 < V) :
    (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) = (1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / V) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul hpi.le,
    Real.sqrt_div hpi.le]
  have h3 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt hpi.le
  have h4 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 hpi
  have h5 : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
  field_simp
  nlinarith [h3]

private theorem integral_conv {a b c : ℝ} {Φ : ℝ → ℝ} {Ec : ℝ → ℂ} (hΦ : Continuous Φ) (hE : Continuous Ec)
    (F1 F2 : ℝ → ℂ) (h12 : ∀ ω, F1 ω * F2 ω = Ec ω) :
    ((c : ℂ) * ∫ ω in Set.Icc a b, (Φ ω : ℂ) * F1 ω * F2 ω).re =
      c * ∫ ω in Set.Icc a b, Φ ω * (Ec ω).re := by
  have hg_int : MeasureTheory.IntegrableOn (fun ω : ℝ => (Φ ω : ℂ) * Ec ω) (Set.Icc a b) :=
    (((Complex.continuous_ofReal.comp hΦ).mul hE).continuousOn).integrableOn_Icc
  have hre_int : (∫ ω in Set.Icc a b, (Φ ω : ℂ) * Ec ω).re =
      ∫ ω in Set.Icc a b, Φ ω * (Ec ω).re := by
    have := integral_re (μ := MeasureTheory.volume.restrict (Set.Icc a b)) (𝕜 := ℂ) hg_int
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at this
    exact this.symm
  rw [Complex.re_ofReal_mul]
  congr 1
  rw [← hre_int]
  congr 2
  ext ω
  rw [mul_assoc, h12]

private theorem iii_abstract {V L M h ωs : ℝ} {Φ : ℝ → ℝ} {Ec : ℝ → ℂ} (hL : 1 ≤ L)
    (hM14 : (14 : ℝ) ^ 8 ≤ M) (hVl : M * L ^ 2 / 4 ≤ V) (hVu : V ≤ 2 * M * L ^ 2)
    (hωs : ωs = 1 / (10 * L)) (hh : 0 < h) (hh1 : h ≤ 1) (hΦc : Continuous Φ)
    (hΦb : ∀ ω, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω) (hEc : Continuous Ec)
    (hnorm : ∀ ω : ℝ, |ω| ≤ ωs → ‖Ec ω‖ ≤ Real.exp (-(ω ^ 2 * V / 4)))
    (hform : ∀ ω : ℝ, |ω| ≤ ωs → ∃ R : ℂ, ‖R‖ ≤ 3 / 2 * M * (|ω| ^ 3 * L ^ 3) ∧
      Ec ω = Complex.exp (((-(ω ^ 2 * V / 2) : ℝ) : ℂ) + R)) :
    h / 2 * (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) * (1 - 10 * M ^ (-(1 / 8 : ℝ))) ≤
      (1 / (2 * Real.pi)) * ∫ ω in Set.Icc (-ωs) ωs, Φ ω * (Ec ω).re := by
  have hL0 : 0 < L := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM14
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hVl
  obtain ⟨t, ω₁, ht14, hMt, hnegpow, hω₁pos, hω₁le, hωS, hω₁sq, hω₁V, he0⟩ :=
    consts hL hM14 hVl hωs
  have htpos : 0 < t := by linarith
  have hωs0 : ωs ≤ 1 := by
    rw [hωs, div_le_one (by positivity)]; linarith
  have hfcont : Continuous (fun ω : ℝ => Φ ω * (Ec ω).re) :=
    hΦc.mul (Complex.continuous_re.comp hEc)
  have hlow := gauss_lower (V := V) (ω₁ := ω₁) (S := ωs) (A := 3 * M * L ^ 3)
    (c₀ := 1 - ω₁ ^ 2 / 8) (κ := h / 2) hVpos hω₁pos hωS (by positivity)
    (by nlinarith [sq_nonneg ω₁]) (by positivity) (f := fun ω => Φ ω * (Ec ω).re)
    hfcont.continuousOn (by
      intro ω hω
      have hωa : |ω| ≤ ωs := abs_le.2 ⟨hω.1, hω.2⟩
      have hω8 : ω ^ 2 * h ^ 2 / 8 ≤ 1 := by
        have h1 : ω ^ 2 ≤ 1 := by
          have : |ω| ≤ 1 := hωa.trans hωs0
          nlinarith [sq_abs ω, abs_nonneg ω]
        have h2 : h ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ω, sq_nonneg h]
      refine pointwise_low (Eω := Ec ω) hVpos hω₁pos.le rfl hh hh1 (hΦb ω).1 (hΦb ω).2 hω8
        (by positivity) rfl (hnorm ω hωa) ?_
      intro hωω₁
      obtain ⟨R, hR, hEq⟩ := hform ω hωa
      obtain ⟨hR1, hR2⟩ := small_R hL0 ht14 hMt hω₁le hωω₁ hR
      exact ⟨R, hR1, hR2, hEq⟩)
  have hnum := final_numeric (t := t) (V := V) (L := L) (M := M) (ω₁ := ω₁)
    (e0 := Real.exp (-(ω₁ ^ 2 * V / 8))) (A := 3 * M * L ^ 3) ht14 hL hMt hVpos
    hVl hVu hω₁sq he0 rfl
  rw [W_identity hVpos, hnegpow]
  have hpi2 : 0 < 1 / (2 * Real.pi) := by positivity
  have hκ0 : 0 ≤ h / 2 := by positivity
  calc h / 2 * ((1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / V)) * (1 - 10 * (1 / t))
      = (1 / (2 * Real.pi)) * (h / 2 * (Real.sqrt (2 * Real.pi / V) * (1 - 10 / t))) := by ring
    _ ≤ (1 / (2 * Real.pi)) * (h / 2 * ((1 - ω₁ ^ 2 / 8) * Real.sqrt (2 * Real.pi / V) -
        3 * M * L ^ 3 * (4 / V ^ 2) - 6 * Real.exp (-(ω₁ ^ 2 * V / 8)) * Real.sqrt (2 * Real.pi / V))) := by
        gcongr
    _ ≤ (1 / (2 * Real.pi)) * ∫ ω in Set.Icc (-ωs) ωs, Φ ω * (Ec ω).re := by
        gcongr

end LltAux
end

namespace CarmichaelShort

private theorem local_limit_main :
    ∃ M₀ C₄ : ℝ, 1 ≤ M₀ ∧ ∀ X : ℝ, 16 ≤ X →
    ∀ P' : Finset ℕ, (∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X) →
    ∀ (k : ℕ) (qs : Fin k → ℕ), (∀ j, (qs j).Prime ∧ X / 3 < qs j ∧ (qs j : ℝ) ≤ X) →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → max (k : ℝ) M₀ ≤ ρ * P'.card →
    let M : ℝ := ρ * P'.card
    let F₀ : ℝ → ℂ := fun ω =>
      (∏ p ∈ P', ((1 - ρ : ℝ) + (ρ : ℂ) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)))) *
        ∏ j, (1 + ((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I)) / 2
    let μ : ℝ := ρ * ∑ p ∈ P', Real.log p + 1 / 2 * ∑ j, Real.log (qs j)
    let V : ℝ := ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 + 1 / 4 * ∑ j, Real.log (qs j) ^ 2
    let ωs : ℝ := 1 / (10 * Real.log X)
    -- (i)
    (1 / 4 * M * Real.log X ^ 2 ≤ V ∧ V ≤ 2 * M * Real.log X ^ 2) ∧
    -- (ii)
    (∀ ω : ℝ, |ω| ≤ ωs → ‖F₀ ω‖ ≤ Real.exp (-(ω ^ 2 * V / 4))) ∧
    -- (iii), for every Φ with the properties of Lemma 4.1 that the proof uses (see the formalization note)
    (∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Φ : ℝ → ℝ, Continuous Φ → (∀ ω, Φ (-ω) = Φ ω) →
      (∀ ω, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω) →
      h / 2 * (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) * (1 - C₄ * M ^ (-(1 / 8 : ℝ))) ≤
        ((1 / (2 * Real.pi) : ℝ) *
          ∫ ω in Set.Icc (-ωs) ωs, (Φ ω : ℂ) * Complex.exp (-(Complex.I * ω * μ)) * F₀ ω).re) := by
  refine ⟨(14 : ℝ) ^ 8, 10, by norm_num, ?_⟩
  intro X hX P' hP k qs hq ρ hρ0 hρ hM
  intro M F₀ μ V ωs
  have hMk : (k : ℝ) ≤ M := (le_max_left _ _).trans hM
  have hM14 : (14 : ℝ) ^ 8 ≤ M := (le_max_right _ _).trans hM
  obtain ⟨hL1, hP', hq'⟩ := LltAux.log_facts hX hP qs hq
  have hP'' : ∀ p ∈ P', 0 ≤ Real.log p ∧ Real.log p ≤ Real.log X := fun p hp =>
    ⟨by linarith [(hP' p hp).1], (hP' p hp).2⟩
  have hP0 : ∀ p ∈ P', p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hq0 : ∀ j, qs j ≠ 0 := fun j => (hq j).1.ne_zero
  have hVb := LltAux.V_bounds (L := Real.log X) (ρ := ρ) (M := M) qs hL1 hρ0 hρ rfl hMk hP' hq'
  have hVl : 1 / 4 * M * Real.log X ^ 2 ≤ V := hVb.1
  have hVu : V ≤ 2 * M * Real.log X ^ 2 := hVb.2
  have hL0 : 0 < Real.log X := by linarith
  have hE : ∀ ω : ℝ, Complex.exp (-(Complex.I * ω * μ)) * F₀ ω =
      (∏ p ∈ P', LltAux.phi ρ (ω * Real.log p)) * ∏ j, LltAux.phi (1 / 2) (ω * Real.log (qs j)) :=
    fun ω => LltAux.E_eq P' qs hP0 hq0 ρ ω
  have hEnorm : ∀ ω : ℝ, ‖Complex.exp (-(Complex.I * ω * μ)) * F₀ ω‖ = ‖F₀ ω‖ := by
    intro ω
    rw [norm_mul, Complex.norm_exp]
    simp
  have hωL : ∀ ω : ℝ, |ω| ≤ ωs → |ω| * Real.log X ≤ 1 / 10 := by
    intro ω hω
    calc |ω| * Real.log X ≤ (1 / (10 * Real.log X)) * Real.log X :=
          mul_le_mul_of_nonneg_right hω hL0.le
      _ = 1 / 10 := by field_simp
  have hii : ∀ ω : ℝ, |ω| ≤ ωs → ‖F₀ ω‖ ≤ Real.exp (-(ω ^ 2 * V / 4)) := by
    intro ω hω
    have hn := LltAux.E_norm P' qs ρ (Real.log X) ω hρ0.le hρ hP'' hq' (hωL ω hω)
    rw [← hE ω, hEnorm ω] at hn
    exact hn
  refine ⟨⟨hVl, hVu⟩, hii, ?_⟩
  intro h hh hh1 Φ hΦc hΦe hΦb
  have hEcont : Continuous (fun ω : ℝ => Complex.exp (-(Complex.I * ω * μ)) * F₀ ω) := by
    have : (fun ω : ℝ => Complex.exp (-(Complex.I * ω * μ)) * F₀ ω) =
        fun ω : ℝ => (∏ p ∈ P', LltAux.phi ρ (ω * Real.log p)) *
          ∏ j, LltAux.phi (1 / 2) (ω * Real.log (qs j)) := funext hE
    rw [this]
    have hphi : ∀ (r a : ℝ), Continuous (fun ω : ℝ => LltAux.phi r (ω * a)) := by
      intro r a
      unfold LltAux.phi
      fun_prop
    exact (continuous_finsetProd _ (fun p _ => hphi ρ _)).mul
      (continuous_finsetProd _ (fun j _ => hphi (1 / 2) _))
  have hconv := LltAux.integral_conv (a := -ωs) (b := ωs) (c := 1 / (2 * Real.pi)) hΦc hEcont
    (fun ω : ℝ => Complex.exp (-(Complex.I * ω * μ))) F₀ (fun ω => rfl)
  rw [hconv]
  refine LltAux.iii_abstract (L := Real.log X) hL1 hM14 (by linarith [hVl]) hVu rfl hh hh1 hΦc hΦb
    hEcont (fun ω hω => by rw [hEnorm ω]; exact hii ω hω) ?_
  intro ω hω
  obtain ⟨R, hR, hEq⟩ := LltAux.E_form P' qs ρ (Real.log X) ω hρ0.le hρ hP'' hq' (hωL ω hω)
  have hcoef : ρ * P'.card + k / 2 ≤ 3 / 2 * M := by
    have : M = ρ * P'.card := rfl
    linarith
  exact ⟨R, hR.trans (mul_le_mul_of_nonneg_right hcoef (by positivity)), (hE ω).trans hEq⟩

private theorem solution_local :
    ∃ M₀ C₄ : ℝ, 1 ≤ M₀ ∧ ∀ X : ℝ, 16 ≤ X →
    ∀ P' : Finset ℕ, (∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X) →
    ∀ (k : ℕ) (qs : Fin k → ℕ), (∀ j, (qs j).Prime ∧ X / 3 < qs j ∧ (qs j : ℝ) ≤ X) →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → max (k : ℝ) M₀ ≤ ρ * P'.card →
    let M : ℝ := ρ * P'.card
    let F₀ : ℝ → ℂ := fun ω =>
      (∏ p ∈ P', ((1 - ρ : ℝ) + (ρ : ℂ) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)))) *
        ∏ j, (1 + ((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I)) / 2
    let μ : ℝ := ρ * ∑ p ∈ P', Real.log p + 1 / 2 * ∑ j, Real.log (qs j)
    let V : ℝ := ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 + 1 / 4 * ∑ j, Real.log (qs j) ^ 2
    let ωs : ℝ := 1 / (10 * Real.log X)
    -- (i)
    (1 / 4 * M * Real.log X ^ 2 ≤ V ∧ V ≤ 2 * M * Real.log X ^ 2) ∧
    -- (ii)
    (∀ ω : ℝ, |ω| ≤ ωs → ‖F₀ ω‖ ≤ Real.exp (-(ω ^ 2 * V / 4))) ∧
    -- (iii), for every Φ with the properties of Lemma 4.1 that the proof uses (see the formalization note)
    (∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Φ : ℝ → ℝ, Continuous Φ → (∀ ω, Φ (-ω) = Φ ω) →
      (∀ ω, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω) →
      h / 2 * (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) * (1 - C₄ * M ^ (-(1 / 8 : ℝ))) ≤
        ((1 / (2 * Real.pi) : ℝ) *
          ∫ ω in Set.Icc (-ωs) ωs, (Φ ω : ℂ) * Complex.exp (-(Complex.I * ω * μ)) * F₀ ω).re) := local_limit_main

end CarmichaelShort


theorem _root_.P2MRelease.sol_CarmichaelShort_local_limit :
    ∃ M₀ C₄ : ℝ, 1 ≤ M₀ ∧ ∀ X : ℝ, 16 ≤ X →
    ∀ P' : Finset ℕ, (∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X) →
    ∀ (k : ℕ) (qs : Fin k → ℕ), (∀ j, (qs j).Prime ∧ X / 3 < qs j ∧ (qs j : ℝ) ≤ X) →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → max (k : ℝ) M₀ ≤ ρ * P'.card →
    let M : ℝ := ρ * P'.card
    let F₀ : ℝ → ℂ := fun ω =>
      (∏ p ∈ P', ((1 - ρ : ℝ) + (ρ : ℂ) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)))) *
        ∏ j, (1 + ((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I)) / 2
    let μ : ℝ := ρ * ∑ p ∈ P', Real.log p + 1 / 2 * ∑ j, Real.log (qs j)
    let V : ℝ := ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 + 1 / 4 * ∑ j, Real.log (qs j) ^ 2
    let ωs : ℝ := 1 / (10 * Real.log X)
    -- (i)
    (1 / 4 * M * Real.log X ^ 2 ≤ V ∧ V ≤ 2 * M * Real.log X ^ 2) ∧
    -- (ii)
    (∀ ω : ℝ, |ω| ≤ ωs → ‖F₀ ω‖ ≤ Real.exp (-(ω ^ 2 * V / 4))) ∧
    -- (iii), for every Φ with the properties of Lemma 4.1 that the proof uses (see the formalization note)
    (∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Φ : ℝ → ℝ, Continuous Φ → (∀ ω, Φ (-ω) = Φ ω) →
      (∀ ω, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω) →
      h / 2 * (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) * (1 - C₄ * M ^ (-(1 / 8 : ℝ))) ≤
        ((1 / (2 * Real.pi) : ℝ) *
          ∫ ω in Set.Icc (-ωs) ωs, (Φ ω : ℂ) * Complex.exp (-(Complex.I * ω * μ)) * F₀ ω).re) := by
  exact CarmichaelShort.local_limit_main
