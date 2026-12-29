/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245h_rankin_ratio`, Prove2Me theorem 8fe83b05-b005-5481-8d22-540fc5f3c1ce
  https://prove2.me/theorems/8fe83b05-b005-5481-8d22-540fc5f3c1ce
Submission 710e1d8d-e3dd-41e2-9146-fe8cb1522a33 by vincentmele,
  submitted 2026-12-27 03:16 UTC, accepted 2026-12-27 03:17 UTC.
Statement by vincentmele, published 2026-12-27 03:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245h_rankin_ratio`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

private lemma ratio_exp_le_one_tenth : Real.exp (1 / 10) ≤ 1.12 := by
  have h1 := Real.add_one_le_exp (-(1 / 10 : ℝ))
  have h2 : Real.exp (1 / 10) * Real.exp (-(1 / 10 : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (1 / 10) := Real.exp_pos _
  nlinarith

private lemma ratio_exp_chord {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp t ≤ 1 + 1.72 * t := by
  have := convexOn_exp.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ)) h0 (sub_nonneg.2 h1)
    (by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at this
  have he := Real.exp_one_lt_d9
  nlinarith

private lemma ratio_a_le {p : ℕ} (hp : p.Prime) {v σ : ℝ} (hpv : (p : ℝ) ≤ v) (hσ0 : 0 < σ)
    (hσv : σ * Real.log v ≤ 1) (hσ5 : σ * Real.log 5 ≤ 1 / 10) :
    (p : ℝ) ^ (σ - 1) ≤ 14 / 25 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set t := σ * Real.log p with ht
  have hlogp : 0 < Real.log p := Real.log_pos (by linarith)
  have ht0 : 0 < t := mul_pos hσ0 hlogp
  have ht1 : t ≤ 1 := by
    have : Real.log p ≤ Real.log v := Real.log_le_log hp0 hpv
    nlinarith
  have hexp : (p : ℝ) ^ σ = Real.exp t := by
    rw [Real.rpow_def_of_pos hp0, ht]; ring_nf
  have ha' : (p : ℝ) ^ (σ - 1) = Real.exp t / p := by
    rw [Real.rpow_sub hp0, Real.rpow_one, hexp]
  rw [ha']
  by_cases h7 : (7 : ℝ) ≤ p
  · have : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.2 ht1
    have := Real.exp_one_lt_d9
    rw [div_le_iff₀ hp0]; nlinarith
  · have hp5 : p ≤ 5 := by
      have : p < 7 := by exact_mod_cast not_le.1 h7
      interval_cases p <;> first | omega | (exfalso; revert hp; decide)
    have hlog5 : Real.log p ≤ Real.log 5 :=
      Real.log_le_log hp0 (by exact_mod_cast hp5)
    have : t ≤ 1 / 10 := by nlinarith
    have h1 : Real.exp t ≤ 1.12 := (Real.exp_le_exp.2 this).trans ratio_exp_le_one_tenth
    rw [div_le_iff₀ hp0]; nlinarith

/-- The per-prime inequality. -/
private lemma ratio_prime {p : ℕ} (hp : p.Prime) {v σ : ℝ} (hpv : (p : ℝ) ≤ v) (hσ0 : 0 < σ)
    (hσv : σ * Real.log v ≤ 1) (hσ5 : σ * Real.log 5 ≤ 1 / 10) :
    (1 - (p : ℝ) ^ (σ - 1))⁻¹ ≤
      Real.exp (4 * σ * (Real.log p / p)) * (1 - 1 / (p : ℝ))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set t := σ * Real.log p with ht
  have hlogp : 0 < Real.log p := Real.log_pos (by linarith)
  have ht0 : 0 < t := mul_pos hσ0 hlogp
  have ht1 : t ≤ 1 := by
    have : Real.log p ≤ Real.log v := Real.log_le_log hp0 hpv
    nlinarith
  have hexp : (p : ℝ) ^ σ = Real.exp t := by
    rw [Real.rpow_def_of_pos hp0, ht]; ring_nf
  set a := (p : ℝ) ^ (σ - 1) with ha
  have ha' : a = Real.exp t / p := by
    rw [ha, Real.rpow_sub hp0, Real.rpow_one, hexp]
  have hden : a ≤ 14 / 25 := by
    rw [ha]; exact ratio_a_le hp hpv hσ0 hσv hσ5
  have hnum : a - 1 / p ≤ 1.72 * (t / p) := by
    have h1 : a - 1 / p = (Real.exp t - 1) / p := by rw [ha']; ring
    rw [h1, show 1.72 * (t / (p:ℝ)) = 1.72 * t / p by ring]
    exact div_le_div_of_nonneg_right (by linarith [ratio_exp_chord ht0.le ht1]) hp0.le
  have hu : 0 ≤ t / p := div_nonneg ht0.le hp0.le
  have hexp4 : Real.exp (4 * σ * (Real.log p / p)) = Real.exp (4 * (t / p)) := by
    congr 1; rw [ht]; ring
  rw [hexp4]
  have hc : 1 + 4 * (t / p) ≤ Real.exp (4 * (t / p)) := by
    linarith [Real.add_one_le_exp (4 * (t / p))]
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  set c := Real.exp (4 * (t / p)) with hcdef
  rw [show (1 - a)⁻¹ = 1 / (1 - a) from (one_div _).symm,
    show c * (1 - 1 / (p : ℝ))⁻¹ = c / (1 - 1 / (p : ℝ)) from (div_eq_mul_inv _ _).symm,
    div_le_div_iff₀ h1a h1b]
  have h2 : (1 + 4 * (t / p)) * (1 - a) ≤ c * (1 - a) := mul_le_mul_of_nonneg_right hc h1a.le
  nlinarith [mul_nonneg hu (sub_nonneg.2 hden), mul_nonneg hu h1a.le]

end L2MinusVanishing

open L2MinusVanishing

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245h_rankin_ratio (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (v σ : ℝ) (hv : ∀ p ∈ s, (p : ℝ) ≤ v)
    (hσ0 : 0 < σ) (hσv : σ * Real.log v ≤ 1) (hσ5 : σ * Real.log 5 ≤ 1 / 10) :
    ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹ ≤
      Real.exp (4 * σ * ∑ p ∈ s, Real.log p / p) * ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ := by
  calc ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹
      ≤ ∏ p ∈ s, (Real.exp (4 * σ * (Real.log p / p)) * (1 - 1 / (p : ℝ))⁻¹) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · have := ratio_a_le (hs p hp) (hv p hp) hσ0 hσv hσ5
          exact inv_nonneg.2 (by linarith)
        · exact ratio_prime (hs p hp) (hv p hp) hσ0 hσv hσ5
    _ = Real.exp (4 * σ * ∑ p ∈ s, Real.log p / p) * ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
