import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_cor_5_4_lower_half

/-!
Theorem 1.3(iii) of version 1 (lower bound), from Corollary 5.4 of version 2 (the lower half of Theorem 1.3(ii)).
Corollary 5.4 at `ε = 1` gives, for large `x`, `0 < V₁(x)` and `log (x / V₁(x)) ≤ K g(x)` with `K = κ₀/2 + 1` and
`g(x) = 𝓛 / (log 𝓛)^2`, `𝓛 = log log x`. Since `(log 𝓛)^2 → ∞`, eventually `K / (log 𝓛)^2 ≤ ε`, so
`log (x / V₁(x)) ≤ ε 𝓛`, that is `x (log x)^(-ε) = x e^(-ε 𝓛) ≤ V₁(x)`. The constant is `c = 1`.
-/

open Filter Topology L2MinusVanishing

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → c * x * Real.log x ^ (-ε) ≤ (V1count x : ℝ) := by
  obtain ⟨x₁, hx₁⟩ := cor_5_4_lower_half 1 one_pos
  have hLL : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hsq : Tendsto (fun x : ℝ => Real.log (Real.log (Real.log x)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_log_atTop.comp hLL)
  have hev : ∀ᶠ x : ℝ in atTop,
      (|kappa0 / 2 + 1| / ε + 1 ≤ Real.log (Real.log (Real.log x)) ^ 2 ∧ 0 < Real.log (Real.log x)) ∧
        (x₁ ≤ x ∧ 1 < x) :=
    ((hsq.eventually_ge_atTop _).and (hLL.eventually_gt_atTop 0)).and
      ((eventually_ge_atTop x₁).and (eventually_gt_atTop 1))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hev
  refine ⟨1, one_pos, x₀, fun x hx => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx₀ x hx
  obtain ⟨hV, hlog⟩ := hx₁ x h3
  set K : ℝ := kappa0 / 2 + 1 with hK
  set L : ℝ := Real.log (Real.log x) with hL
  set D : ℝ := Real.log L ^ 2 with hD
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) h1
  have hKD : K / D ≤ ε := by
    have hA : |K| / ε ≤ D := by linarith
    have hB : |K| ≤ D * ε := (div_le_iff₀ hε).1 hA
    rw [div_le_iff₀ hD0]
    calc K ≤ |K| := le_abs_self K
      _ ≤ D * ε := hB
      _ = ε * D := mul_comm _ _
  have hkey : K * (L / D) ≤ ε * L := by
    calc K * (L / D) = (K / D) * L := by ring
      _ ≤ ε * L := mul_le_mul_of_nonneg_right hKD h2.le
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos h4
  have h5 : Real.log (x / (V1count x : ℝ)) ≤ ε * L := hlog.trans hkey
  have h6 : x / (V1count x : ℝ) ≤ Real.exp (ε * L) := (Real.log_le_iff_le_exp (div_pos hx0 hV)).1 h5
  have h7 : x ≤ Real.exp (ε * L) * (V1count x : ℝ) := (div_le_iff₀ hV).1 h6
  have hrp : Real.log x ^ (-ε) = Real.exp (-(ε * L)) := by
    rw [Real.rpow_def_of_pos hlogx, hL]
    congr 1
    ring
  rw [hrp, one_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith [h7]
