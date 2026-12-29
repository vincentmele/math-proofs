/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.least_in_class`, Prove2Me theorem 6a8ea3ac-efbf-5dc4-a070-243c5af9bf9d
  https://prove2.me/theorems/6a8ea3ac-efbf-5dc4-a070-243c5af9bf9d
Submission f149c9ae-9ebc-452f-befa-4fafedc39aad by vincentmele,
  submitted 2026-12-23 05:13 UTC, accepted 2026-12-23 05:15 UTC.
Statement by vincentmele, published 2026-12-22 21:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:15 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_least_in_class`;
  45 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_CarmichaelShort_t12_correction_T0
import Theorems.Thm_CarmichaelShort_t12_induced_primitive
import Theorems.Thm_CarmichaelShort_tuples_prescribed_product
import Theorems.Thm_CarmichaelShort_korselt_lemma
import Theorems.Thm_ACarmichael_lcm_smooth_bound
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort


/-- Conclusion of piece C. -/
private def CorrT0Statement : Prop :=
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * P.card →
    ∀ (Q₀ : Finset ℕ) (k : ℕ), 1 ≤ k →
    (∀ q ∈ Q₀, q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X) →
    1000 * k * (k + Q₀.card) * Real.log X ≤ X →
    8 * (15 * X / (η ^ 2 * P.card * Real.log X)) * (0.77 : ℝ) ^ k ≤ 1 / 2 →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ Q₀) ∧
      ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
        (∀ χ ∈ S, IsPrimCond D χ ∧ χ.1 ≠ 1 ∧ η * P.card ≤ ‖∑ p ∈ P, χ.2 (p : ZMod χ.1)‖) →
        ∑ χ ∈ S, ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖ < 1 / 8

/-- Conclusion of piece D, for every modulus. -/
private def InducedStatement : Prop :=
  ∀ (Q : ℕ) [NeZero Q],
    ∃ F : DirichletCharacter ℂ Q → (Σ f : ℕ, DirichletCharacter ℂ f), Function.Injective F ∧
      ∀ ϑ, 1 ≤ (F ϑ).1 ∧ (F ϑ).1 ∣ Q ∧ (F ϑ).2.IsPrimitive ∧ (ϑ ≠ 1 → (F ϑ).1 ≠ 1) ∧
        ∀ n : ℕ, n.Coprime Q → ϑ (n : ZMod Q) = (F ϑ).2 (n : ZMod (F ϑ).1)

/-- `CarmichaelShort.tuples_prescribed_product` (Proposition 5.2; proved, submission pending). -/
private def TuplesStatement : Prop :=
  ∀ (Q : ℕ), 2 ≤ Q → ∀ (X : ℝ) (P' : Finset ℕ), (∀ p ∈ P', p.Prime ∧ ¬ p ∣ Q ∧ (p : ℝ) ≤ X) →
    ∀ (k : ℕ) (qs : Fin k → ℕ), Function.Injective qs → (∀ j, (qs j).Prime ∧ ¬ qs j ∣ Q ∧ qs j ∉ P') →
    ∀ (t₁ : ℝ), 0 < t₁ → t₁ ≤ 1 → ∀ (𝒳 : Finset (DirichletCharacter ℂ Q)), (∀ ϑ ∈ 𝒳, ϑ ≠ 1) →
    (∀ ϑ : DirichletCharacter ℂ Q, ϑ ≠ 1 → ϑ ∉ 𝒳 → ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ≤ t₁ * P'.card) →
    (∑ ϑ ∈ 𝒳, ∏ j, ‖(1 + ϑ (qs j : ZMod Q)) / 2‖ ≤ 1 / 8) →
    ∀ (r s : ℕ), 1 ≤ r → 2 * r + 2 ≤ s → X ^ r < Q →
    t₁ ^ (s - 2 - 2 * r) * ((Nat.totient Q : ℝ) * r.factorial / (P'.card : ℝ) ^ r) ≤ 1 / 8 →
    (s : ℝ) ^ 2 ≤ P'.card → ∀ (g : ℤ), IsCoprime g (Q : ℤ) →
    ∃ ps : Fin s → ℕ, Function.Injective ps ∧ (∀ i, ps i ∈ P') ∧
      ∃ I : Finset (Fin k), ((((∏ i, ps i) * ∏ j ∈ I, qs j : ℕ) : ℤ) : ZMod Q) = (g : ZMod Q)

/-- `CarmichaelShort.korselt_lemma` (Lemma 1.5, Proved). -/
private def KorseltStatement : Prop :=
  ∀ (n : ℕ), Squarefree n → 1 < n → ¬ n.Prime → (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) → IsCarmichael n

/-- `ACarmichael.lcm_smooth_bound` (Proved, public). -/
private def LcmStatement : Prop :=
  ∀ (S : Finset ℕ) (u : ℕ → ℕ) (y B : ℝ), 0 ≤ y → 1 ≤ B →
    (∀ s ∈ S, u s ≠ 0 ∧ (u s : ℝ) ≤ B ∧ ∀ q ∈ (u s).primeFactors, (q : ℝ) ≤ y) →
    Real.log (S.lcm u : ℕ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log B


/-- Part of `CorrT0Statement` after the choice of the constants. -/
private def CorrBody (C₁ X₀ : ℝ) : Prop :=
    1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * P.card →
    ∀ (Q₀ : Finset ℕ) (k : ℕ), 1 ≤ k →
    (∀ q ∈ Q₀, q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X) →
    1000 * k * (k + Q₀.card) * Real.log X ≤ X →
    8 * (15 * X / (η ^ 2 * P.card * Real.log X)) * (0.77 : ℝ) ^ k ≤ 1 / 2 →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ Q₀) ∧
      ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
        (∀ χ ∈ S, IsPrimCond D χ ∧ χ.1 ≠ 1 ∧ η * P.card ≤ ‖∑ p ∈ P, χ.2 (p : ZMod χ.1)‖) →
        ∑ χ ∈ S, ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖ < 1 / 8

private theorem t12_corr_split (h : CorrT0Statement) : ∃ C₁ X₀ : ℝ, CorrBody C₁ X₀ := h

/-- The numerical facts about `X` used in the assembly (each holds for large `X`). -/
private def PF (τ θ δ C₁ X : ℝ) : Prop :=
  9 ≤ X ∧ 17 ≤ Real.log X ∧
  X ^ (1 / τ) ≤ X ^ (1 - δ) / 2 ∧
  Real.log 3 + X ^ θ * Real.log X + 3 * (Real.log X) ^ 2 ≤ δ * X ^ (1 / τ) ∧
  16 * 10 ^ 4 * C₁ * (Real.log X) ^ 2 ≤ X ^ δ ∧
  X ^ (-((τ - 2) / (4 * τ) - δ)) ≤ 2 / 3 ∧
  3000 * (Real.log X) ^ 2 * (3 * Real.log X + X ^ (1 / τ)) ≤ X ∧
  6 * Real.log X ≤ X ^ (1 - δ) / 6 ∧
  3 + 2 / ((τ - 2) / (4 * τ) - δ) ≤ X ^ (1 / τ) ∧
  ((5 + 2 * (1 / τ + 2 * δ) / ((τ - 2) / (4 * τ) - δ)) * X ^ (1 / τ)) ^ 2 ≤ X ^ (1 - δ) / 3 ∧
  (3 + 2 / ((τ - 2) / (4 * τ) - δ)) * Real.log X + 3 * (Real.log X) ^ 2 ≤ δ * X ^ (1 / τ)

private theorem t12_choose_delta (τ ε : ℝ) (hτ : 2 < τ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < (τ - 2) / (4 * τ) ∧
      (2 + (1 / τ + 2 * δ) / ((τ - 2) / (4 * τ) - δ)) * (1 + δ) + δ ≤ 2 * τ / (τ - 2) + ε := by
  have hτ0 : τ ≠ 0 := by intro h; linarith
  have hτ2 : τ - 2 ≠ 0 := by intro h; linarith
  have hϰ : 0 < (τ - 2) / (4 * τ) := div_pos (by linarith) (by linarith)
  have hne : ((τ - 2) / (4 * τ) - (0 : ℝ)) ≠ 0 := by rw [sub_zero]; exact hϰ.ne'
  have h1 : ContinuousAt (fun δ : ℝ => 1 / τ + 2 * δ) 0 := by fun_prop
  have h2 : ContinuousAt (fun δ : ℝ => (τ - 2) / (4 * τ) - δ) 0 := by fun_prop
  have h3 := h1.div₀ h2 hne
  have h4 : ContinuousAt (fun δ : ℝ => 1 + δ) 0 := by fun_prop
  have hcont : ContinuousAt (fun δ : ℝ =>
      (2 + (1 / τ + 2 * δ) / ((τ - 2) / (4 * τ) - δ)) * (1 + δ) + δ) 0 :=
    ((continuousAt_const.add h3).mul h4).add continuousAt_id
  have h0 : (2 + (1 / τ + 2 * (0 : ℝ)) / ((τ - 2) / (4 * τ) - 0)) * (1 + 0) + 0
      = 2 * τ / (τ - 2) := by
    simp only [mul_zero, add_zero, sub_zero, mul_one]
    field_simp
    try ring
  have hfg : (2 + (1 / τ + 2 * (0 : ℝ)) / ((τ - 2) / (4 * τ) - 0)) * (1 + 0) + 0
      < 2 * τ / (τ - 2) + ε := by rw [h0]; linarith
  have hev : ∀ᶠ δ in nhds (0 : ℝ),
      (2 + (1 / τ + 2 * δ) / ((τ - 2) / (4 * τ) - δ)) * (1 + δ) + δ < 2 * τ / (τ - 2) + ε ∧
        δ < (τ - 2) / (4 * τ) := by
    refine Filter.Eventually.and ?_ ?_
    · exact hcont.eventually_lt continuousAt_const hfg
    · exact gt_mem_nhds hϰ
  obtain ⟨ρ, hρ, hρP⟩ := Metric.eventually_nhds_iff.1 hev
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have key := hρP (y := ρ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ2]; linarith)
  exact ⟨ρ / 2, hρ2, key.2, key.1.le⟩

private theorem t12a_ev_polylog (A : ℝ) (j : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℝ in atTop, A * (Real.log X) ^ j ≤ X ^ s := by
  have hA1 : 0 < |A| + 1 := by positivity
  have hne : |A| + 1 ≠ 0 := hA1.ne'
  have h := (isLittleO_log_rpow_rpow_atTop (j : ℝ) hs).bound (c := 1 / (|A| + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with X hX hX1
  have hl : 0 ≤ Real.log X := Real.log_nonneg hX1.le
  have hX0 : 0 ≤ X := by linarith
  change ‖Real.log X ^ (j : ℝ)‖ ≤ 1 / (|A| + 1) * ‖X ^ s‖ at hX
  have e1 : ‖Real.log X ^ (j : ℝ)‖ = Real.log X ^ j := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl _), Real.rpow_natCast]
  have e2 : ‖X ^ s‖ = X ^ s := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hX0 _)]
  rw [e1, e2] at hX
  have hp : 0 ≤ Real.log X ^ j := pow_nonneg hl j
  calc A * Real.log X ^ j ≤ |A| * Real.log X ^ j :=
        mul_le_mul_of_nonneg_right (le_abs_self A) hp
    _ ≤ (|A| + 1) * Real.log X ^ j := by nlinarith
    _ ≤ (|A| + 1) * (1 / (|A| + 1) * X ^ s) := mul_le_mul_of_nonneg_left hX hA1.le
    _ = X ^ s := by field_simp

private theorem t12a_ev_poly (A : ℝ) (j : ℕ) {u v : ℝ} (huv : u < v) :
    ∀ᶠ X : ℝ in atTop, A * (Real.log X) ^ j * X ^ u ≤ X ^ v := by
  filter_upwards [t12a_ev_polylog A j (sub_pos.2 huv), eventually_gt_atTop (0 : ℝ)] with X h hX
  have e : X ^ v = X ^ (v - u) * X ^ u := by
    rw [← Real.rpow_add hX]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hX.le _)

private theorem t12a_ev_poly_c (A c : ℝ) (hc : 0 < c) (j : ℕ) {u v : ℝ} (huv : u < v) :
    ∀ᶠ X : ℝ in atTop, A * (Real.log X) ^ j * X ^ u ≤ c * X ^ v := by
  have hne : c ≠ 0 := hc.ne'
  filter_upwards [t12a_ev_poly (A / c) j huv] with X h
  have e : A * Real.log X ^ j * X ^ u = c * (A / c * Real.log X ^ j * X ^ u) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h hc.le

private theorem t12_PF_ev (τ θ δ C₁ : ℝ) (hτ : 2 < τ) (hθ : 0 < θ) (hτθ : τ < 1 / θ) (hδ : 0 < δ)
    (hδϰ : δ < (τ - 2) / (4 * τ)) : ∀ᶠ X : ℝ in atTop, PF τ θ δ C₁ X := by
  have hτ0 : 0 < τ := by linarith
  have hτne : τ ≠ 0 := hτ0.ne'
  have hν : 1 / τ < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hτ
  have hν0 : 0 < 1 / τ := by positivity
  have hϰeq : (τ - 2) / (4 * τ) = 1 / 4 - (1 / τ) / 2 := by
    field_simp
    try ring
  have hθτ : θ < 1 / τ := by
    rw [lt_div_iff₀ hτ0]
    rw [lt_div_iff₀ hθ] at hτθ
    linarith
  have h2τ : 2 / τ = 2 * (1 / τ) := by ring
  have hβ : 0 < (τ - 2) / (4 * τ) - δ := by linarith
  have hδ4 : δ < 1 / 4 := by linarith
  -- exponents
  have l1 : 1 / τ < 1 - δ := by linarith
  have l2 : 2 / τ < 1 - δ := by rw [h2τ]; linarith
  have l3 : 1 / τ < (1 : ℝ) := by linarith
  have l4 : 0 < 1 - δ := by linarith
  have e3 : ∀ᶠ X : ℝ in atTop, X ^ (1 / τ) ≤ X ^ (1 - δ) / 2 := by
    filter_upwards [t12a_ev_poly_c 1 (1 / 2) (by norm_num) 0 l1] with X h
    simp only [pow_zero, one_mul, mul_one] at h
    linarith
  have e4a : ∀ᶠ X : ℝ in atTop, Real.log 3 ≤ δ / 3 * X ^ (1 / τ) := by
    filter_upwards [t12a_ev_poly_c (Real.log 3) (δ / 3) (by positivity) 0 hν0] with X h
    simp only [pow_zero, Real.rpow_zero, mul_one] at h
    exact h
  have e4b : ∀ᶠ X : ℝ in atTop, X ^ θ * Real.log X ≤ δ / 3 * X ^ (1 / τ) := by
    filter_upwards [t12a_ev_poly_c 1 (δ / 3) (by positivity) 1 hθτ] with X h
    simp only [pow_one, one_mul] at h
    linarith
  have e4c : ∀ᶠ X : ℝ in atTop, 3 * Real.log X ^ 2 ≤ δ / 3 * X ^ (1 / τ) := by
    filter_upwards [t12a_ev_poly_c 3 (δ / 3) (by positivity) 2 hν0] with X h
    simp only [Real.rpow_zero, mul_one] at h
    exact h
  have e5 : ∀ᶠ X : ℝ in atTop, 16 * 10 ^ 4 * C₁ * Real.log X ^ 2 ≤ X ^ δ := by
    filter_upwards [t12a_ev_poly_c (16 * 10 ^ 4 * C₁) 1 one_pos 2 hδ] with X h
    simp only [Real.rpow_zero, mul_one, one_mul] at h
    exact h
  have e6 : ∀ᶠ X : ℝ in atTop, X ^ (-((τ - 2) / (4 * τ) - δ)) ≤ 2 / 3 := by
    have := (tendsto_rpow_neg_atTop hβ).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2 / 3))
    exact this.mono (fun X hX => hX.le)
  have e7a : ∀ᶠ X : ℝ in atTop, 9000 * Real.log X ^ 3 ≤ 1 / 2 * X := by
    filter_upwards [t12a_ev_poly_c 9000 (1 / 2) (by norm_num) 3 (show (0 : ℝ) < 1 by norm_num)]
      with X h
    simp only [Real.rpow_zero, mul_one, Real.rpow_one] at h
    exact h
  have e7b : ∀ᶠ X : ℝ in atTop, 3000 * Real.log X ^ 2 * X ^ (1 / τ) ≤ 1 / 2 * X := by
    filter_upwards [t12a_ev_poly_c 3000 (1 / 2) (by norm_num) 2 l3] with X h
    simp only [Real.rpow_one] at h
    exact h
  have e8 : ∀ᶠ X : ℝ in atTop, 36 * Real.log X ≤ X ^ (1 - δ) := by
    filter_upwards [t12a_ev_poly_c 36 1 one_pos 1 l4] with X h
    simp only [pow_one, Real.rpow_zero, mul_one, one_mul] at h
    exact h
  have e9 : ∀ᶠ X : ℝ in atTop, 3 + 2 / ((τ - 2) / (4 * τ) - δ) ≤ X ^ (1 / τ) := by
    filter_upwards [t12a_ev_poly_c (3 + 2 / ((τ - 2) / (4 * τ) - δ)) 1 one_pos 0 hν0] with X h
    simp only [pow_zero, Real.rpow_zero, mul_one, one_mul] at h
    exact h
  have e10 : ∀ᶠ X : ℝ in atTop,
      (5 + 2 * (1 / τ + 2 * δ) / ((τ - 2) / (4 * τ) - δ)) ^ 2 * X ^ (2 / τ)
        ≤ 1 / 3 * X ^ (1 - δ) := by
    filter_upwards [t12a_ev_poly_c ((5 + 2 * (1 / τ + 2 * δ) / ((τ - 2) / (4 * τ) - δ)) ^ 2)
      (1 / 3) (by norm_num) 0 l2] with X h
    simp only [pow_zero, mul_one] at h
    exact h
  have e11a : ∀ᶠ X : ℝ in atTop,
      (3 + 2 / ((τ - 2) / (4 * τ) - δ)) * Real.log X ≤ δ / 2 * X ^ (1 / τ) := by
    filter_upwards [t12a_ev_poly_c (3 + 2 / ((τ - 2) / (4 * τ) - δ)) (δ / 2) (by positivity) 1
      hν0] with X h
    simp only [pow_one, Real.rpow_zero, mul_one] at h
    exact h
  have e11b : ∀ᶠ X : ℝ in atTop, 3 * Real.log X ^ 2 ≤ δ / 2 * X ^ (1 / τ) := by
    filter_upwards [t12a_ev_poly_c 3 (δ / 2) (by positivity) 2 hν0] with X h
    simp only [Real.rpow_zero, mul_one] at h
    exact h
  filter_upwards [eventually_ge_atTop (9 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (17 : ℝ),
    e3, e4a, e4b, e4c, e5, e6, e7a, e7b, e8, e9, e10, e11a, e11b]
    with X hX9 hl17 h3 h4a h4b h4c h5 h6 h7a h7b h8 h9 h10 h11a h11b
  have hX0 : 0 < X := by linarith
  have ee : (X ^ (1 / τ)) ^ 2 = X ^ (2 / τ) := by
    rw [← Real.rpow_natCast (X ^ (1 / τ)) 2, ← Real.rpow_mul hX0.le]
    congr 1
    push_cast
    ring
  refine ⟨hX9, hl17, h3, ?_, h5, h6, ?_, ?_, h9, ?_, ?_⟩
  · linarith
  · nlinarith
  · linarith
  · rw [mul_pow, ee]
    linarith
  · linarith

private theorem t12b_exists_r (X Q : ℝ) (hX : 1 < X) (hQ : X < Q) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) * Real.log X < Real.log Q ∧ Real.log Q ≤ ((r : ℝ) + 1) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hℓ : 0 < Real.log X := Real.log_pos hX
  have hlt : Real.log X < Real.log Q := Real.log_lt_log hX0 hQ
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log Q / Real.log X := ⟨_, rfl⟩
  have hx1 : 1 < x := by rw [hx, lt_div_iff₀ hℓ]; linarith
  have hc1 : 1 < ⌈x⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hx1)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ⌈x⌉₊ = r + 1 := ⟨⌈x⌉₊ - 1, by omega⟩
  have h1 : x ≤ (r : ℝ) + 1 := by
    have := Nat.le_ceil x
    rw [hr] at this
    exact_mod_cast this
  have h2 : (r : ℝ) + 1 < x + 1 := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    rw [hr] at this
    exact_mod_cast this
  refine ⟨r, by omega, ?_, ?_⟩
  · have h3 : (r : ℝ) < x := by linarith
    rw [hx, lt_div_iff₀ hℓ] at h3
    exact h3
  · rw [hx, div_le_iff₀ hℓ] at h1
    exact h1

private theorem t12b_phi_bound (X lam W Y N' : ℝ) (hX : 1 ≤ X) (hlam : 0 < lam) (hW : 0 ≤ W) (r Q : ℕ)
    (hr : (r : ℝ) ≤ 2 * lam) (hQ : (Q : ℝ) ≤ X ^ (r + 1)) (hN' : Y / 3 ≤ N')
    (hkey : 6 * lam * X ≤ W * Y) :
    (Nat.totient Q : ℝ) * r.factorial ≤ X * W ^ r * N' ^ r := by
  have h1 : (Nat.totient Q : ℝ) ≤ X ^ (r + 1) := le_trans (by exact_mod_cast Nat.totient_le Q) hQ
  have h2 : (r.factorial : ℝ) ≤ (2 * lam) ^ r := by
    calc (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
      _ ≤ (2 * lam) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg r) hr r
  have h3 : X * (2 * lam) ≤ W * N' := by
    have := mul_le_mul_of_nonneg_left hN' hW
    nlinarith [this, hkey]
  have hX0 : 0 ≤ X := by linarith
  calc (Nat.totient Q : ℝ) * r.factorial ≤ X ^ (r + 1) * (2 * lam) ^ r :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (pow_nonneg hX0 _)
    _ = X * (X * (2 * lam)) ^ r := by rw [pow_succ, mul_pow]; ring
    _ ≤ X * (W * N') ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hX0 (by linarith)) h3 r) hX0
    _ = X * W ^ r * N' ^ r := by rw [mul_pow]; ring

private theorem t12b_final (X c β t₁ φr N' : ℝ) (r u : ℕ) (hX : 8 ≤ X) (hβ : 0 < β) (ht0 : 0 < t₁)
    (ht : t₁ ≤ X ^ (-β)) (hN' : 0 < N') (hφ : φr ≤ X * (X ^ c) ^ r * N' ^ r) (hφ0 : 0 ≤ φr)
    (hu : (r : ℝ) * c + 2 ≤ β * u) :
    t₁ ^ u * (φr / N' ^ r) ≤ 1 / 8 := by
  have hX0 : 0 < X := by linarith
  have hNr : 0 < N' ^ r := pow_pos hN' r
  have h1 : φr / N' ^ r ≤ X * (X ^ c) ^ r := by rw [div_le_iff₀ hNr]; exact hφ
  have h3 : (X ^ c) ^ r = X ^ (c * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
  rw [h3] at h1
  have h2 : t₁ ^ u ≤ X ^ (-(β * u)) := by
    calc t₁ ^ u ≤ (X ^ (-β)) ^ u := pow_le_pow_left₀ ht0.le ht u
      _ = X ^ (-(β * u)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
        congr 1
        ring
  have h4 : X ^ (-(β * u)) ≤ X ^ (-((r : ℝ) * c + 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h5 : t₁ ^ u * (φr / N' ^ r) ≤ X ^ (-((r : ℝ) * c + 2)) * (X * X ^ (c * r)) :=
    mul_le_mul (h2.trans h4) h1 (div_nonneg hφ0 hNr.le) (Real.rpow_nonneg hX0.le _)
  have e : X ^ (-((r : ℝ) * c + 2)) * (X * X ^ (c * r)) = X ^ (-(1 : ℝ)) := by
    have e1 : X ^ (-((r : ℝ) * c + 2)) * X ^ (1 : ℝ) * X ^ (c * r)
        = X ^ (-((r : ℝ) * c + 2) + 1 + c * r) := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
    have e2 : -((r : ℝ) * c + 2) + 1 + c * r = -1 := by ring
    rw [e2, Real.rpow_one] at e1
    rw [← e1]
    ring
  rw [e, Real.rpow_neg_one] at h5
  have h6 : X⁻¹ ≤ 1 / 8 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hX
  linarith

private theorem t12b_rfacts (X Q lam δ : ℝ) (hX1 : 1 < X) (hQ1 : X < Q) (hℓ1 : 1 ≤ Real.log X)
    (hδ1 : δ < 1 / 4) (hlam0 : 0 < lam) (hlogQ : Real.log Q ≤ (1 + δ) * lam) :
    ∃ r : ℕ, 1 ≤ r ∧ X ^ r < Q ∧ Q ≤ X ^ (r + 1) ∧ (r : ℝ) ≤ 2 * lam ∧
      (r : ℝ) * Real.log X ≤ (1 + δ) * lam := by
  have hX0 : 0 < X := by linarith
  have hQ0 : 0 < Q := by linarith
  obtain ⟨r, hr1, hrl, hrQ⟩ := t12b_exists_r X Q hX1 hQ1
  refine ⟨r, hr1, ?_, ?_, ?_, ?_⟩
  · rw [← Real.log_lt_log_iff (pow_pos hX0 r) hQ0, Real.log_pow]; exact hrl
  · rw [← Real.log_le_log_iff hQ0 (pow_pos hX0 _), Real.log_pow]
    push_cast
    exact hrQ
  · have h1 : (r : ℝ) * 1 ≤ r * Real.log X :=
      mul_le_mul_of_nonneg_left hℓ1 (Nat.cast_nonneg r)
    have h2 : (1 + δ) * lam ≤ 2 * lam :=
      mul_le_mul_of_nonneg_right (by linarith) hlam0.le
    linarith
  · linarith

private theorem t12b_key (X c δ τ : ℝ) (hX0 : 0 < X) (hce : c = 1 / τ + 2 * δ) (h6δ : 6 ≤ X ^ δ) :
    6 * X ^ (1 / τ) * X ≤ X ^ c * X ^ (1 - δ) := by
  have hlam0 : 0 < X ^ (1 / τ) := Real.rpow_pos_of_pos hX0 _
  have e1 : X ^ (1 / τ) * X ^ δ * X ^ (1 : ℝ) = X ^ (1 / τ + δ + 1) := by
    rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
  rw [Real.rpow_one] at e1
  have e : X ^ c * X ^ (1 - δ) = X ^ (1 / τ) * X ^ δ * X := by
    rw [e1, ← Real.rpow_add hX0]
    congr 1
    rw [hce]
    ring
  rw [e]
  have := mul_nonneg (mul_nonneg (sub_nonneg.2 h6δ) hlam0.le) hX0.le
  linarith

private theorem t12b_arith (lam ℓ c β δ M : ℝ) (r u s k : ℕ) (hlam0 : 0 < lam) (hℓ0 : 0 < ℓ)
    (hβ : 0 < β) (hc0 : 0 < c) (hrle : (r : ℝ) ≤ 2 * lam) (hrℓ : (r : ℝ) * ℓ ≤ (1 + δ) * lam)
    (hu2 : (u : ℝ) < (r : ℝ) * (c / β) + 2 / β + 1) (hs : s = 2 * r + 2 + u)
    (h9' : 3 + 2 / β ≤ lam) (hM : (2 + c / β) * (1 + δ) + δ ≤ M)
    (h11 : (3 + 2 / β) * ℓ + 3 * ℓ ^ 2 ≤ δ * lam) (hk : (k : ℝ) ≤ 3 * ℓ) :
    (s : ℝ) ≤ (5 + 2 * c / β) * lam ∧ ((s + k : ℕ) : ℝ) * ℓ ≤ M * lam := by
  have hq0 : 0 ≤ c / β := div_nonneg hc0.le hβ.le
  have hsR : (s : ℝ) = 2 * r + 2 + u := by rw [hs]; push_cast; ring
  have hs_lt : (s : ℝ) < (r : ℝ) * (2 + c / β) + (3 + 2 / β) := by
    rw [hsR]; linarith
  have e : 2 * c / β = 2 * (c / β) := by ring
  refine ⟨?_, ?_⟩
  · have h1 : (r : ℝ) * (2 + c / β) ≤ (2 * lam) * (2 + c / β) :=
      mul_le_mul_of_nonneg_right hrle (by linarith)
    rw [e]
    linarith
  · push_cast
    have h1 : (s : ℝ) * ℓ ≤ ((r : ℝ) * (2 + c / β) + (3 + 2 / β)) * ℓ :=
      mul_le_mul_of_nonneg_right hs_lt.le hℓ0.le
    have h2 : ((r : ℝ) * ℓ) * (2 + c / β) ≤ ((1 + δ) * lam) * (2 + c / β) :=
      mul_le_mul_of_nonneg_right hrℓ (by linarith)
    have h3' : (k : ℝ) * ℓ ≤ 3 * ℓ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hk hℓ0.le
      linarith
    have h4' := mul_le_mul_of_nonneg_right hM hlam0.le
    linarith

private theorem t12_numRS (τ θ δ C₁ M X : ℝ) (hτ : 2 < τ) (hδ : 0 < δ) (hδϰ : δ < (τ - 2) / (4 * τ))
    (hC₁ : 1 ≤ C₁) (hPF : PF τ θ δ C₁ X)
    (hM : (2 + (1 / τ + 2 * δ) / ((τ - 2) / (4 * τ) - δ)) * (1 + δ) + δ ≤ M)
    (t₁ : ℝ) (ht₁0 : 0 < t₁) (ht₁ : t₁ ≤ X ^ (-((τ - 2) / (4 * τ) - δ)))
    (k : ℕ) (hk : (k : ℝ) ≤ 3 * Real.log X) (D : ℝ) (hD : Real.log D ≤ (1 + δ) * X ^ (1 / τ))
    (Q : ℕ) (N' : ℝ) (hQ1 : X < Q) (hQD : (Q : ℝ) ≤ D) (hN' : X ^ (1 - δ) / 3 ≤ N') :
    ∃ r s : ℕ, 1 ≤ r ∧ 2 * r + 2 ≤ s ∧ X ^ r < Q ∧
      t₁ ^ (s - 2 - 2 * r) * ((Nat.totient Q : ℝ) * r.factorial / N' ^ r) ≤ 1 / 8 ∧
      (s : ℝ) ^ 2 ≤ N' ∧ ((s + k : ℕ) : ℝ) * Real.log X ≤ M * X ^ (1 / τ) := by
  unfold PF at hPF
  obtain ⟨h9, h17, h3, h4, h5, h6, h7, h8, h9', h10, h11⟩ := hPF
  have hτ0 : 0 < τ := by linarith
  have hX0 : 0 < X := by linarith
  have hℓ1 : 1 ≤ Real.log X := by linarith
  have hℓ0 : 0 < Real.log X := by linarith
  have hlam0 : 0 < X ^ (1 / τ) := Real.rpow_pos_of_pos hX0 _
  have hϰ : (τ - 2) / (4 * τ) < 1 / 4 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hδ1 : δ < 1 / 4 := by linarith
  have hβ : 0 < (τ - 2) / (4 * τ) - δ := by linarith
  have hc0 : 0 < 1 / τ + 2 * δ := by
    have := one_div_pos.2 hτ0
    linarith
  obtain ⟨β, hβe⟩ : ∃ β : ℝ, β = (τ - 2) / (4 * τ) - δ := ⟨_, rfl⟩
  rw [← hβe] at hM ht₁ h9' h10 h11 hβ
  obtain ⟨c, hce⟩ : ∃ c : ℝ, c = 1 / τ + 2 * δ := ⟨_, rfl⟩
  rw [← hce] at hM h10 hc0
  have h6δ : 6 ≤ X ^ δ := by
    have hl2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 17) h17 2
    have hC := mul_le_mul_of_nonneg_right hC₁ (sq_nonneg (Real.log X))
    linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hlogQ : Real.log Q ≤ (1 + δ) * X ^ (1 / τ) :=
    le_trans (Real.log_le_log hQ0 hQD) hD
  obtain ⟨r, hr1, hXr, hQr, hrle, hrℓ⟩ :=
    t12b_rfacts X Q (X ^ (1 / τ)) δ (by linarith) hQ1 hℓ1 hδ1 hlam0 hlogQ
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = ⌈((r : ℝ) * c + 2) / β⌉₊ := ⟨_, rfl⟩
  have hu1 : (r : ℝ) * c + 2 ≤ β * u := by
    have := Nat.le_ceil (((r : ℝ) * c + 2) / β)
    rw [← hu, div_le_iff₀ hβ] at this
    linarith
  have hu2 : (u : ℝ) < (r : ℝ) * (c / β) + 2 / β + 1 := by
    have hnn : 0 ≤ ((r : ℝ) * c + 2) / β :=
      div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg r) hc0.le) (by norm_num)) hβ.le
    have := Nat.ceil_lt_add_one hnn
    rw [← hu] at this
    have e : ((r : ℝ) * c + 2) / β = (r : ℝ) * (c / β) + 2 / β := by ring
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 2 * r + 2 + u := ⟨_, rfl⟩
  have hsu : s - 2 - 2 * r = u := by omega
  obtain ⟨hs_le, hsize⟩ := t12b_arith (X ^ (1 / τ)) (Real.log X) c β δ M r u s k hlam0 hℓ0 hβ hc0
    hrle hrℓ hu2 hs h9' hM h11 hk
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hY0 : 0 < X ^ (1 - δ) := Real.rpow_pos_of_pos hX0 _
  have hN'0 : 0 < N' := by linarith
  have hsN : (s : ℝ) ^ 2 ≤ N' := by
    have := pow_le_pow_left₀ hs0 hs_le 2
    linarith
  have hkey := t12b_key X c δ τ hX0 hce h6δ
  have hφ := t12b_phi_bound X (X ^ (1 / τ)) (X ^ c) (X ^ (1 - δ)) N' (by linarith) hlam0
    (Real.rpow_nonneg hX0.le _) r Q hrle hQr hN' hkey
  have hfin := t12b_final X c β t₁ ((Nat.totient Q : ℝ) * r.factorial) N' r u (by linarith) hβ
    ht₁0 ht₁ hN'0 hφ (by positivity) hu1
  refine ⟨r, s, hr1, by omega, hXr, ?_, hsN, hsize⟩
  rw [hsu]
  exact hfin

private theorem t12c_le_of_sq (a b : ℝ) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 hc) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hb hc) hb)]

private theorem t12_apply_C (τ θ δ C₁ X₀ : ℝ) (hτ : 2 < τ) (hδ : 0 < δ) (hδϰ : δ < (τ - 2) / (4 * τ))
    (hCb : CorrBody C₁ X₀) (X : ℝ) (hX0 : X₀ ≤ X) (hPF : PF τ θ δ C₁ X)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X)
    (hN : X ^ (1 - δ) / 2 ≤ (P.card : ℝ))
    (k : ℕ) (hk1 : 1 ≤ k) (hk3 : (k : ℝ) ≤ 3 * Real.log X)
    (hk77 : (0.77 : ℝ) ^ k ≤ 1 / (36 * Real.sqrt X))
    (Q₀ : Finset ℕ) (hQ₀ : ∀ q ∈ Q₀, q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X)
    (hQ₀c : (Q₀.card : ℝ) ≤ X ^ (1 / τ))
    (D : ℝ) (hD1 : X ≤ D) (hD2 : Real.log (3 * D) ≤ 2 * X ^ (1 / τ)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 3 ∧ 2 * η ≤ X ^ (-((τ - 2) / (4 * τ) - δ)) ∧
      4 * (k : ℝ) ≤ η * P.card ∧
      ∃ qs : Fin k → ℕ, Function.Injective qs ∧
        (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ Q₀) ∧
        ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
          (∀ χ ∈ S, IsPrimCond D χ ∧ χ.1 ≠ 1 ∧ η * P.card ≤ ‖∑ p ∈ P, χ.2 (p : ZMod χ.1)‖) →
          ∑ χ ∈ S, ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖ < 1 / 8 := by
  classical
  obtain ⟨hC₁, hCX⟩ := hCb
  obtain ⟨hX9, hℓ17, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11⟩ := hPF
  have hXpos : 0 < X := by linarith
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hτpos : 0 < τ := by linarith
  have hτ0 : τ ≠ 0 := hτpos.ne'
  have hrpos : 0 < Real.sqrt X := Real.sqrt_pos.2 hXpos
  have hrr : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hXpos.le
  have hr1 : 1 ≤ Real.sqrt X := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos hrpos (sub_pos.2 hc)]
  have hℓ0 : (0:ℝ) < Real.log X := by linarith
  have hlam0 : 0 < X ^ (1 / τ) := Real.rpow_pos_of_pos hXpos _
  have hW0 : 0 < X ^ (1 - δ) := Real.rpow_pos_of_pos hXpos _
  have hNpos : (0:ℝ) < (P.card : ℝ) := by linarith
  have hN1 : (1:ℝ) ≤ (P.card : ℝ) := by
    have : 0 < P.card := Nat.cast_pos.1 hNpos
    exact_mod_cast this
  have hL3 : (1:ℝ) ≤ Real.log (3 * D) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 10 ^ 4 * C₁ *
      (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D)) := ⟨_, rfl⟩
  have hZ1 : Real.sqrt X * (Real.log X) ^ 2 ≤
      Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D) :=
    le_mul_of_one_le_right (by positivity) hL3
  have hZ2 : Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D) ≤
      C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D)) :=
    le_mul_of_one_le_left (le_trans (by positivity) hZ1) hC₁
  have hSge : 10 ^ 4 * (Real.sqrt X * (Real.log X) ^ 2) ≤ S := by
    rw [hS]; linarith [hZ1, hZ2]
  have hSpos : 0 < S := by
    have : 0 < Real.sqrt X * (Real.log X) ^ 2 := mul_pos hrpos (pow_pos hℓ0 2)
    linarith
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = Real.sqrt (S / (P.card : ℝ)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; exact Real.sqrt_pos.2 (div_pos hSpos hNpos)
  have hη2 : η ^ 2 = S / (P.card : ℝ) := by
    rw [hηdef]; exact Real.sq_sqrt (div_nonneg hSpos.le hNpos.le)
  have hη2N : η ^ 2 * (P.card : ℝ) = S := by
    rw [hη2]; field_simp [hNpos.ne']
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = X ^ (-((τ - 2) / (4 * τ) - δ)) := ⟨_, rfl⟩
  rw [← hb] at hC6
  have hbpos : 0 < b := by rw [hb]; exact Real.rpow_pos_of_pos hXpos _
  have hbb : b ^ 2 = X ^ (-((τ - 2) / (4 * τ) - δ) + -((τ - 2) / (4 * τ) - δ)) := by
    rw [sq, hb, ← Real.rpow_add hXpos]
  have hexp : δ + 1 / 2 + 1 / τ =
      -((τ - 2) / (4 * τ) - δ) + -((τ - 2) / (4 * τ) - δ) + (1 - δ) := by
    field_simp
    ring
  have hYT : X ^ δ * (Real.sqrt X * X ^ (1 / τ)) = b ^ 2 * X ^ (1 - δ) := by
    have e1 : X ^ (δ + 1 / 2 + 1 / τ) = X ^ δ * (Real.sqrt X * X ^ (1 / τ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add hXpos, Real.rpow_add hXpos]; ring
    have e2 : X ^ (-((τ - 2) / (4 * τ) - δ) + -((τ - 2) / (4 * τ) - δ) + (1 - δ)) =
        b ^ 2 * X ^ (1 - δ) := by
      rw [Real.rpow_add hXpos, hbb]
    rw [← e1, ← e2, hexp]
  have hA0 : 0 ≤ 4 * 10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hC₁0) (by positivity)
  have h4S : 4 * S ≤ b ^ 2 * (P.card : ℝ) := by
    have e1 : 4 * S = (4 * 10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2)) * Real.log (3 * D) := by
      rw [hS]; ring
    have e2 : (4 * 10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2)) * Real.log (3 * D) ≤
        (4 * 10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2)) * (2 * X ^ (1 / τ)) :=
      mul_le_mul_of_nonneg_left hD2 hA0
    have e3 : (16 * 10 ^ 4 * C₁ * (Real.log X) ^ 2) * (Real.sqrt X * X ^ (1 / τ)) ≤
        X ^ δ * (Real.sqrt X * X ^ (1 / τ)) :=
      mul_le_mul_of_nonneg_right hC5 (mul_nonneg hrpos.le hlam0.le)
    have e4 : b ^ 2 * (X ^ (1 - δ) / 2) ≤ b ^ 2 * (P.card : ℝ) :=
      mul_le_mul_of_nonneg_left hN (sq_nonneg b)
    linarith [e1, e2, e3, e4, hYT]
  have hηb : 2 * η ≤ b := by
    apply t12c_le_of_sq _ _ hbpos.le
    have e1 : (2 * η) ^ 2 = 4 * η ^ 2 := by ring
    rw [e1]
    have e2 : 4 * η ^ 2 * (P.card : ℝ) ≤ b ^ 2 * (P.card : ℝ) := by
      linarith [hη2N, h4S]
    exact le_of_mul_le_mul_right e2 hNpos
  have hη3 : η ≤ 1 / 3 := by linarith [hηb, hC6]
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hq0 : (0:ℝ) ≤ Q₀.card := Nat.cast_nonneg _
  have hηN : 4 * (k : ℝ) ≤ η * P.card := by
    apply t12c_le_of_sq _ _ (mul_nonneg hη0.le hNpos.le)
    have e1 : (η * P.card) ^ 2 = S * P.card := by rw [← hη2N]; ring
    have e2 : S ≤ S * P.card := le_mul_of_one_le_right hSpos.le hN1
    have e3 : (4 * (k : ℝ)) ^ 2 ≤ (12 * Real.log X) ^ 2 := by
      have h : 4 * (k : ℝ) ≤ 12 * Real.log X := by linarith
      exact pow_le_pow_left₀ (by positivity) h 2
    have e4 : (12 * Real.log X) ^ 2 ≤ S := by
      linarith [hSge, mul_nonneg (sub_nonneg.2 hr1) (sq_nonneg (Real.log X)),
        sq_nonneg (Real.log X)]
    calc (4 * (k : ℝ)) ^ 2 ≤ (12 * Real.log X) ^ 2 := e3
      _ ≤ S := e4
      _ ≤ S * P.card := e2
      _ = (η * P.card) ^ 2 := e1.symm
  have hprem6 : 1000 * (k : ℝ) * ((k : ℝ) + (Q₀.card : ℝ)) * Real.log X ≤ X := by
    have ha : 1000 * (k : ℝ) ≤ 1000 * (3 * Real.log X) := by linarith
    have hb' : (k : ℝ) + Q₀.card ≤ 3 * Real.log X + X ^ (1 / τ) := by linarith
    have hab := mul_le_mul ha hb' (by linarith) (by linarith)
    have hab2 := mul_le_mul_of_nonneg_right hab hℓ0.le
    linarith [hab2, hC7]
  have hprem7 : 8 * (15 * X / (η ^ 2 * (P.card : ℝ) * Real.log X)) * (0.77 : ℝ) ^ k ≤ 1 / 2 := by
    rw [hη2N]
    have hq : 15 * X / (S * Real.log X) ≤ Real.sqrt X := by
      rw [div_le_iff₀ (mul_pos hSpos hℓ0)]
      have e1 : Real.sqrt X * (10 ^ 4 * (Real.sqrt X * (Real.log X) ^ 2) * Real.log X) ≤
          Real.sqrt X * (S * Real.log X) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSge hℓ0.le) hrpos.le
      have e3 : Real.sqrt X * (10 ^ 4 * (Real.sqrt X * (Real.log X) ^ 2) * Real.log X) =
          10 ^ 4 * (Real.sqrt X * Real.sqrt X) * (Real.log X) ^ 3 := by ring
      rw [hrr] at e3
      have e2 : 1 ≤ (Real.log X) ^ 3 := one_le_pow₀ (by linarith)
      have e5 : X ≤ X * (Real.log X) ^ 3 := le_mul_of_one_le_right hXpos.le e2
      linarith [e1, e3, e5]
    calc 8 * (15 * X / (S * Real.log X)) * (0.77 : ℝ) ^ k
        ≤ 8 * Real.sqrt X * (1 / (36 * Real.sqrt X)) :=
          mul_le_mul (by linarith) hk77 (by positivity) (by linarith)
      _ = 2 / 9 := by
          rw [mul_one_div, div_eq_iff (mul_pos (by norm_num) hrpos).ne']; ring
      _ ≤ 1 / 2 := by norm_num
  obtain ⟨qs, hqinj, hqprop, hqsum⟩ := hCX X hX0 P hP D η hD1 hη0 hη3
    (le_of_eq (by rw [hη2N, hS])) Q₀ k hk1 hQ₀ hprem6 hprem7
  exact ⟨η, hη0, hη3, by rw [← hb]; exact hηb, hηN, qs, hqinj, hqprop, hqsum⟩

private theorem t12d_one_le_log (Y : ℝ) (hY : 3 ≤ Y) : 1 ≤ Real.log Y := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem t12d_pc_le (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc (Nat.primesLE n).card ≤ (Finset.Icc 1 n).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at hp
        simp only [Finset.mem_Icc]
        exact ⟨hp.2.one_lt.le, by omega⟩
    _ = n := by simp

private theorem t12d_bigprimes (m : ℕ) (hm : m ≠ 0) (Y : ℝ) (hY0 : 0 < Y) (hY : 1 ≤ Real.log Y)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ∣ m ∧ Y < (p : ℝ)) :
    (T.card : ℝ) ≤ Real.log m := by
  have hprod : ∏ p ∈ T, p ∣ m :=
    Finset.prod_primes_dvd m (fun p hp => (hT p hp).1.prime) (fun p hp => (hT p hp).2.1)
  have hle : (∏ p ∈ T, p) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hprod
  have h1 : Y ^ T.card ≤ ∏ p ∈ T, (p : ℝ) := by
    calc Y ^ T.card = ∏ _p ∈ T, Y := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ T, (p : ℝ) :=
        Finset.prod_le_prod (fun _ _ => hY0.le) (fun p hp => (hT p hp).2.2.le)
  have h2 : (∏ p ∈ T, (p : ℝ)) ≤ m := by
    have h := (Nat.cast_le (α := ℝ)).2 hle
    push_cast at h
    exact h
  have h3 : Y ^ T.card ≤ (m : ℝ) := h1.trans h2
  have h4 : Real.log (Y ^ T.card) ≤ Real.log m := Real.log_le_log (pow_pos hY0 _) h3
  rw [Real.log_pow] at h4
  have hc : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hY hc]

private theorem t12d_rpow_le (X θ : ℝ) (hX9 : 9 ≤ X) (hθ' : θ < 1 / 2) : X ^ θ ≤ X / 3 := by
  have hX0 : 0 < X := by linarith
  have h1 : X ^ θ ≤ X ^ (1 / (2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ'.le
  rw [← Real.sqrt_eq_rpow] at h1
  have hsq : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  have hsq2 := Real.sq_sqrt hX0.le
  have hsq3 : 3 ≤ Real.sqrt X := by
    by_contra h
    push_neg at h
    nlinarith
  nlinarith

private theorem t12_Q0 (m : ℕ) (hm : 2 ≤ m) (X : ℝ) (hX9 : 9 ≤ X) :
    ∃ Q₀ : Finset ℕ, (∀ q ∈ Q₀, q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X) ∧
      (Q₀.card : ℝ) ≤ Real.log m ∧
      ∀ q : ℕ, q.Prime → 0.55 * X < q → (q : ℝ) < 0.95 * X → q ∣ m → q ∈ Q₀ := by
  classical
  refine ⟨(Finset.range (⌊X⌋₊ + 1)).filter
    (fun q => q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X ∧ q ∣ m), ?_, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_filter] at hq
    exact ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1⟩
  · apply t12d_bigprimes m (by omega) (X / 3) (by linarith) (t12d_one_le_log _ (by linarith))
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact ⟨hp.2.1, hp.2.2.2.2, by linarith [hp.2.2.1]⟩
  · intro q hq h1 h2 h3
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hq, h1, h2, h3⟩
    have : q ≤ ⌊X⌋₊ := Nat.le_floor (by linarith)
    omega

private theorem t12d_077 : (0.77 : ℝ) ≤ Real.exp (-(1 / 4)) := by
  have hy : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hy0 : 0 < Real.exp (1 / 4) := Real.exp_pos _
  have hyle : Real.exp (1 / 4) ≤ 1.298 := by
    by_contra h
    push_neg at h
    have h4 : (1.298 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 := by gcongr
    rw [hy] at h4
    have hnum : (2.8 : ℝ) < 1.298 ^ 4 := by norm_num
    have := Real.exp_one_lt_d9
    linarith
  have hz : 0 < Real.exp (-(1 / 4)) := Real.exp_pos _
  have hzy : Real.exp (-(1 / 4)) * Real.exp (1 / 4) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [mul_nonneg hz.le (sub_nonneg.2 hyle)]

private theorem t12d_log36 : Real.log 36 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h1 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  calc (36 : ℝ) ≤ 2.7 ^ 4 := by norm_num
    _ ≤ Real.exp 1 ^ 4 := by gcongr

private theorem t12_kfacts (X : ℝ) (hX9 : 9 ≤ X) (hX : 17 ≤ Real.log X) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 3 * Real.log X ∧ (0.77 : ℝ) ^ k ≤ 1 / (36 * Real.sqrt X) := by
  have hX0 : 0 < X := by linarith
  have hsq : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  have hsq2 := Real.sq_sqrt hX0.le
  have hsq3 : 3 ≤ Real.sqrt X := by
    by_contra h
    push_neg at h
    nlinarith
  have hw : 0 < 36 * Real.sqrt X := by positivity
  have hlogw : Real.log (36 * Real.sqrt X) = Real.log 36 + Real.log X / 2 := by
    rw [Real.log_mul (by norm_num) hsq.ne', Real.log_sqrt hX0.le]
  have hlogw_pos : 0 < Real.log (36 * Real.sqrt X) := Real.log_pos (by linarith)
  have hl36 := t12d_log36
  have hceil := Nat.le_ceil (4 * Real.log (36 * Real.sqrt X))
  have hceil2 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 4 * Real.log (36 * Real.sqrt X))
  refine ⟨⌈4 * Real.log (36 * Real.sqrt X)⌉₊, ?_, ?_, ?_⟩
  · exact Nat.ceil_pos.2 (by linarith)
  · linarith [hlogw, hceil2, hl36, hX]
  · have h77 := t12d_077
    calc (0.77 : ℝ) ^ ⌈4 * Real.log (36 * Real.sqrt X)⌉₊
        ≤ (Real.exp (-(1 / 4))) ^ ⌈4 * Real.log (36 * Real.sqrt X)⌉₊ := by gcongr
      _ = Real.exp ((⌈4 * Real.log (36 * Real.sqrt X)⌉₊ : ℕ) * (-(1 / 4))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-(Real.log (36 * Real.sqrt X))) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / (36 * Real.sqrt X) := by
          rw [Real.exp_neg, Real.exp_log hw, one_div]

private theorem t12_pool (hL : LcmStatement) (θ δ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1 / 2) (m : ℕ) (hm : 2 ≤ m)
    (X : ℝ) (hX9 : 9 ≤ X) (hsup : X ^ (1 - δ) ≤ (supplyOneCount θ X : ℝ))
    (hlam : Real.log m ≤ X ^ (1 - δ) / 2) :
    ∃ (P : Finset ℕ) (L : ℕ),
      (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X ∧ ¬ p ∣ m ∧ (p - 1) ∣ L) ∧ L ≠ 0 ∧
      (∀ q : ℕ, q.Prime → q ∣ L → (q : ℝ) ≤ X / 3) ∧
      X ^ (1 - δ) / 2 ≤ (P.card : ℝ) ∧ Real.log L ≤ X ^ θ * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hfin : {p : ℕ | p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X ∧
      ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ θ}.Finite := by
    apply (Finset.range (⌊X⌋₊ + 1)).finite_toSet.subset
    intro p hp
    have : p ≤ ⌊X⌋₊ := Nat.le_floor hp.2.2.1
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  obtain ⟨S0, hS0⟩ : ∃ S0 : Finset ℕ, S0 = hfin.toFinset := ⟨_, rfl⟩
  have hmem : ∀ p : ℕ, p ∈ S0 ↔ (p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X ∧
      ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ θ) := by
    intro p
    rw [hS0, Set.Finite.mem_toFinset]
    exact Iff.rfl
  have hcardN : S0.card = supplyOneCount θ X := by
    unfold supplyOneCount
    rw [hS0]
    exact (Set.ncard_eq_toFinset_card _ hfin).symm
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, P = S0.filter (fun p => ¬ p ∣ m) := ⟨_, rfl⟩
  have hmemP : ∀ p, p ∈ P ↔ p ∈ S0 ∧ ¬ p ∣ m := by
    intro p; rw [hP, Finset.mem_filter]
  have hsplit : (S0.filter (fun p => p ∣ m)).card + P.card = S0.card := by
    rw [hP]; exact Finset.card_filter_add_card_filter_not _
  have hT : ((S0.filter (fun p => p ∣ m)).card : ℝ) ≤ Real.log m := by
    apply t12d_bigprimes m (by omega) (X / 3) (by linarith) (t12d_one_le_log _ (by linarith))
    intro p hp
    rw [Finset.mem_filter] at hp
    exact ⟨((hmem p).1 hp.1).1, hp.2, ((hmem p).1 hp.1).2.1⟩
  have hcardR : (S0.card : ℝ) = (P.card : ℝ) + ((S0.filter (fun p => p ∣ m)).card : ℝ) := by
    rw [← hsplit]; push_cast; ring
  have hPcard : X ^ (1 - δ) / 2 ≤ (P.card : ℝ) := by
    have : (S0.card : ℝ) = (supplyOneCount θ X : ℝ) := by rw [hcardN]
    linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = P.lcm (fun p => p - 1) := ⟨_, rfl⟩
  have hPprops : ∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X ∧ ¬ p ∣ m ∧
      ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ θ := by
    intro p hp
    have h := (hmemP p).1 hp
    have h2 := (hmem p).1 h.1
    exact ⟨h2.1, h2.2.1, h2.2.2.1, h.2, h2.2.2.2⟩
  have hprodne : ∏ p ∈ P, (p - 1) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have := (hPprops p hp).1.two_le
    omega
  have hLdvd : L ∣ ∏ p ∈ P, (p - 1) := by
    rw [hLdef]; exact Finset.lcm_dvd_prod P _
  have hL0 : L ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hLdvd
    exact hprodne hLdvd
  have hpf : ∀ q : ℕ, q.Prime → q ∣ L → (q : ℝ) ≤ X ^ θ := by
    intro q hq hqL
    have h1 : q ∣ ∏ p ∈ P, (p - 1) := hqL.trans hLdvd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finset_prod_iff hq.prime (fun p => p - 1)).1 h1
    have hp1 := (hPprops p hp).1.two_le
    exact (hPprops p hp).2.2.2.2 q (Nat.mem_primeFactors.2 ⟨hq, hqp, by omega⟩)
  refine ⟨P, L, ?_, hL0, ?_, hPcard, ?_⟩
  · intro p hp
    have h := hPprops p hp
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    rw [hLdef]; exact Finset.dvd_lcm hp
  · intro q hq hqL
    exact (hpf q hq hqL).trans (t12d_rpow_le X θ hX9 hθ')
  · have hy : (0 : ℝ) ≤ X ^ θ := Real.rpow_nonneg hX0.le _
    have h := hL P (fun p => p - 1) (X ^ θ) X hy (by linarith) (by
      intro p hp
      have hp1 := (hPprops p hp).1.two_le
      refine ⟨by omega, ?_, (hPprops p hp).2.2.2.2⟩
      calc (((p - 1 : ℕ)) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
        _ ≤ X := (hPprops p hp).2.2.1)
    rw [hLdef]
    have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hpc : (Nat.primeCounting ⌊X ^ θ⌋₊ : ℝ) ≤ X ^ θ :=
      calc (Nat.primeCounting ⌊X ^ θ⌋₊ : ℝ) ≤ (⌊X ^ θ⌋₊ : ℝ) := by exact_mod_cast t12d_pc_le _
        _ ≤ X ^ θ := Nat.floor_le hy
    exact h.trans (mul_le_mul_of_nonneg_right hpc hlogX)

private theorem t12e_dvd_smooth (m d : ℕ) (hm : m ≠ 0) (X : ℝ) (hd : d ∣ m)
    (hpf : ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ X) : d ∣ smoothPart m X := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hpd : p ∣ d := (dvd_pow_self p hk.ne').trans hpk
  have hpm : p ∣ m := hpd.trans hd
  have hle : k ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm).1 (hpk.trans hd)
  have hmem : p ∈ m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ X) := by
    rw [Finset.mem_filter]
    exact ⟨Nat.mem_primeFactors.2 ⟨hp, hpm, hm⟩, hpf p hp hpd⟩
  unfold smoothPart
  exact (pow_dvd_pow p hle).trans
    (Finset.dvd_prod_of_mem (fun p : ℕ => p ^ m.factorization p) hmem)

private theorem t12e_prime_dvd_finlcm {k : ℕ} (f : Fin k → ℕ) (q : ℕ) (hq : q.Prime)
    (h : q ∣ (Finset.univ : Finset (Fin k)).lcm f) : ∃ j, q ∣ f j := by
  have h1 : q ∣ ∏ j, f j := h.trans (Finset.lcm_dvd_prod _ _)
  obtain ⟨j, -, hj⟩ := (Prime.dvd_finset_prod_iff hq.prime _).1 h1
  exact ⟨j, hj⟩

private theorem t12e_M0 {k : ℕ} (qs : Fin k → ℕ) (X : ℝ) (hq1 : ∀ j, 2 ≤ qs j) (hqX : ∀ j, (qs j : ℝ) ≤ X) :
    ∃ M0 : ℕ, M0 ≠ 0 ∧ (∀ j, (qs j - 1) ∣ M0) ∧
      (∀ q : ℕ, q.Prime → q ∣ M0 → ∃ j, q ∣ qs j - 1) ∧ (M0 : ℝ) ≤ X ^ k := by
  have hprod : ∏ j, (qs j - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun j _ => by have := hq1 j; omega)
  have hdvd : (Finset.univ : Finset (Fin k)).lcm (fun j => qs j - 1) ∣ ∏ j, (qs j - 1) :=
    Finset.lcm_dvd_prod _ _
  refine ⟨(Finset.univ : Finset (Fin k)).lcm (fun j => qs j - 1), ?_, ?_, ?_, ?_⟩
  · intro h0
    rw [h0] at hdvd
    exact hprod (zero_dvd_iff.1 hdvd)
  · intro j
    exact Finset.dvd_lcm (Finset.mem_univ j)
  · intro q hq h
    exact t12e_prime_dvd_finlcm _ q hq h
  · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hprod) hdvd
    have hle' : (((Finset.univ : Finset (Fin k)).lcm (fun j => qs j - 1) : ℕ) : ℝ) ≤
        ((∏ j, (qs j - 1) : ℕ) : ℝ) := by exact_mod_cast hle
    refine hle'.trans ?_
    rw [Nat.cast_prod]
    calc ∏ j, ((qs j - 1 : ℕ) : ℝ) ≤ ∏ _j : Fin k, X := by
          apply Finset.prod_le_prod (fun j _ => Nat.cast_nonneg _)
          intro j _
          have h3 : ((qs j - 1 : ℕ) : ℝ) ≤ qs j := by exact_mod_cast Nat.sub_le _ _
          exact h3.trans (hqX j)
      _ = X ^ k := by simp

private theorem t12e_card_P' (P : Finset ℕ) (X : ℝ) (hX : 9 ≤ X) (hP : ∀ p ∈ P, p.Prime ∧ X / 3 < p)
    {k : ℕ} (qs : Fin k → ℕ) (hq : ∀ j, (qs j : ℝ) < X) (hq1 : ∀ j, 2 ≤ qs j) :
    (P.card : ℝ) - 2 * k ≤
      ((P.filter (fun p => (∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1)).card : ℝ) := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := P)
    (fun p => (∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1)
  have hsub : P.filter (fun p => ¬ ((∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1)) ⊆
      (Finset.univ.image qs) ∪ Finset.univ.biUnion (fun j => P.filter (fun p => p ∣ qs j - 1)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpP, hnot⟩ := hp
    rw [Finset.mem_union]
    by_contra hcon
    rw [not_or] at hcon
    apply hnot
    refine ⟨fun j h => hcon.1 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h.symm⟩),
      fun j h => hcon.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨hpP, h⟩⟩)⟩
  have h1 : ∀ j, (P.filter (fun p => p ∣ qs j - 1)).card ≤ 1 := by
    intro j
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    by_contra hne
    have hcop : Nat.Coprime a b := (Nat.coprime_primes (hP a ha.1).1 (hP b hb.1).1).2 hne
    have hdvd : a * b ∣ qs j - 1 := hcop.mul_dvd_of_dvd_of_dvd ha.2 hb.2
    have hpos : 0 < qs j - 1 := by have := hq1 j; omega
    have hle : a * b ≤ qs j - 1 := Nat.le_of_dvd hpos hdvd
    have hle' : ((a * b : ℕ) : ℝ) ≤ ((qs j - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    have hqj : ((qs j - 1 : ℕ) : ℝ) ≤ qs j := by exact_mod_cast Nat.sub_le _ _
    have ha' := (hP a ha.1).2
    have hb' := (hP b hb.1).2
    push_cast at hle'
    have hm := mul_lt_mul'' ha' hb' (by linarith : (0 : ℝ) ≤ X / 3) (by linarith : (0 : ℝ) ≤ X / 3)
    nlinarith [hq j, mul_nonneg (by linarith : (0 : ℝ) ≤ X) (by linarith : (0 : ℝ) ≤ X - 9)]
  have hcard2 : (P.filter (fun p => ¬ ((∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1))).card ≤ 2 * k := by
    calc (P.filter (fun p => ¬ ((∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1))).card
        ≤ ((Finset.univ.image qs) ∪
            Finset.univ.biUnion (fun j => P.filter (fun p => p ∣ qs j - 1))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.image qs).card +
            (Finset.univ.biUnion (fun j => P.filter (fun p => p ∣ qs j - 1))).card :=
          Finset.card_union_le _ _
      _ ≤ k + k := by
          apply add_le_add
          · calc (Finset.univ.image qs).card ≤ (Finset.univ : Finset (Fin k)).card :=
                  Finset.card_image_le
              _ = k := by simp
          · calc (Finset.univ.biUnion (fun j => P.filter (fun p => p ∣ qs j - 1))).card
                ≤ ∑ j : Fin k, (P.filter (fun p => p ∣ qs j - 1)).card := Finset.card_biUnion_le
              _ ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum (fun j _ => h1 j)
              _ = k := by simp
      _ = 2 * k := by ring
  have hsplitR : ((P.filter (fun p => (∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1)).card : ℝ) +
      ((P.filter (fun p => ¬ ((∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1))).card : ℝ) = P.card := by
    exact_mod_cast hsplit
  have hcard2R : ((P.filter (fun p => ¬ ((∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1))).card : ℝ) ≤
      2 * k := by exact_mod_cast hcard2
  linarith

private theorem t12e_crt (m L' : ℕ) (hm : m ≠ 0) (hL' : L' ≠ 0) (a : ℤ) (ha : Int.gcd a m = 1)
    (hd : a ≡ 1 [ZMOD (Nat.gcd L' m : ℤ)]) :
    ∃ g : ℤ, g ≡ 1 [ZMOD L'] ∧ g ≡ a [ZMOD m] ∧ IsCoprime g (Nat.lcm m L' : ℤ) := by
  have hdvd : ((Nat.gcd L' m : ℕ) : ℤ) ∣ a - 1 := Int.modEq_iff_dvd.1 hd.symm
  obtain ⟨w, hw⟩ := hdvd
  have hbez : ((Nat.gcd L' m : ℕ) : ℤ) = L' * Nat.gcdA L' m + m * Nat.gcdB L' m :=
    Nat.gcd_eq_gcd_ab L' m
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = Nat.gcdA L' m := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = Nat.gcdB L' m := ⟨_, rfl⟩
  rw [← hu, ← hv] at hbez
  refine ⟨1 + (L' : ℤ) * u * w, ?_, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨-(u * w), by ring⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨w * v, by linear_combination hw + w * hbez⟩
  · have h1 : IsCoprime (1 + (L' : ℤ) * u * w) (L' : ℤ) := ⟨1, -(u * w), by ring⟩
    have h2 : IsCoprime (1 + (L' : ℤ) * u * w) (m : ℤ) := by
      have hac : IsCoprime a (m : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 ha
      have heq : (1 + (L' : ℤ) * u * w) = a + m * (-(w * v)) := by
        linear_combination -hw - w * hbez
      rw [heq]
      exact hac.add_mul_left_left (-(w * v))
    have h3 : IsCoprime (1 + (L' : ℤ) * u * w) ((m : ℤ) * L') := h2.mul_right h1
    have h4 : ((Nat.lcm m L' : ℕ) : ℤ) ∣ (m : ℤ) * L' := by
      have : Nat.lcm m L' ∣ m * L' := Nat.lcm_dvd (dvd_mul_right m L') (dvd_mul_left L' m)
      exact_mod_cast this
    exact h3.of_isCoprime_of_dvd_right h4

private theorem t12e_not_dvd_pred (X : ℝ) (hX : 9 ≤ X) (q q' : ℕ) (hq : q.Prime) (hq' : q'.Prime)
    (h1 : 0.55 * X < q) (h2 : 0.55 * X < q') (h3 : (q' : ℝ) < 0.95 * X) : ¬ q ∣ q' - 1 := by
  intro hdv
  have hq2 : 2 < q := by
    have : (2 : ℝ) < q := by linarith
    exact_mod_cast this
  have hq'2 : 2 < q' := by
    have : (2 : ℝ) < q' := by linarith
    exact_mod_cast this
  have hpos : 0 < q' - 1 := by omega
  obtain ⟨c, hc⟩ := hdv
  have hc0 : c ≠ 0 := by
    rintro rfl
    omega
  have hc1 : c = 1 := by
    by_contra hne
    have hc2 : 2 ≤ c := by omega
    have h4 : q * 2 ≤ q * c := Nat.mul_le_mul_left q hc2
    generalize q * c = t at hc h4
    have h5 : 2 * q ≤ q' := by omega
    have h6 : (2 * q : ℝ) ≤ q' := by exact_mod_cast h5
    linarith
  subst hc1
  have hodd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
  have hodd' : q' % 2 = 1 := (hq'.eq_two_or_odd).resolve_left (by omega)
  omega

private theorem t12e_sqfree_prod (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : Squarefree (∏ p ∈ T, p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have hpa : a.Prime := hT a (Finset.mem_insert_self _ _)
    have hcop : Nat.Coprime a (∏ p ∈ T, p) :=
      Nat.Coprime.prod_right (fun i hi =>
        (Nat.coprime_primes hpa (hT i (Finset.mem_insert_of_mem hi))).2 (fun h => ha (h ▸ hi)))
    exact (Nat.squarefree_mul hcop).2
      ⟨Irreducible.squarefree hpa, ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))⟩

private theorem t12e_carm (hK : KorseltStatement) {s k : ℕ} (hs : 2 ≤ s) (ps : Fin s → ℕ) (qs : Fin k → ℕ)
    (I : Finset (Fin k)) (hpsinj : Function.Injective ps) (hqinj : Function.Injective qs)
    (hpp : ∀ i, (ps i).Prime) (hqp : ∀ j, (qs j).Prime) (hdisj : ∀ i j, ps i ≠ qs j)
    (L' : ℕ) (hdiv1 : ∀ i, ps i - 1 ∣ L') (hdiv2 : ∀ j, qs j - 1 ∣ L')
    (hL' : L' ∣ ((∏ i, ps i) * ∏ j ∈ I, qs j) - 1) :
    IsCarmichael ((∏ i, ps i) * ∏ j ∈ I, qs j) := by
  classical
  obtain ⟨T, hTdef⟩ : ∃ T : Finset ℕ, T = (Finset.univ.image ps) ∪ (I.image qs) := ⟨_, rfl⟩
  have hdisjT : Disjoint (Finset.univ.image ps) (I.image qs) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hx'
    exact hdisj i j hj.symm
  have hprod : (∏ i, ps i) * ∏ j ∈ I, qs j = ∏ x ∈ T, x := by
    rw [hTdef, Finset.prod_union hdisjT, Finset.prod_image (fun a _ b _ h => hpsinj h),
      Finset.prod_image (fun a _ b _ h => hqinj h)]
  have hTprime : ∀ x ∈ T, x.Prime := by
    intro x hx
    rw [hTdef] at hx
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact hpp i
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact hqp j
  rw [hprod] at hL' ⊢
  have hcardT : 2 ≤ T.card := by
    have h1 : (Finset.univ.image ps).card = s := by
      rw [Finset.card_image_of_injective _ hpsinj]; simp
    have h2 : (Finset.univ.image ps).card ≤ T.card := by
      rw [hTdef]; exact Finset.card_le_card Finset.subset_union_left
    omega
  have hpf : (∏ x ∈ T, x).primeFactors = T := Nat.primeFactors_prod hTprime
  have hn1 : 1 < ∏ x ∈ T, x := by
    rcases Nat.lt_or_ge 1 (∏ x ∈ T, x) with h | h
    · exact h
    · exfalso
      have hnz : ∏ x ∈ T, x ≠ 0 :=
        Finset.prod_ne_zero_iff.2 (fun x hx => (hTprime x hx).ne_zero)
      have h1 : ∏ x ∈ T, x = 1 := by omega
      rw [h1, Nat.primeFactors_one] at hpf
      rw [← hpf] at hcardT
      simp at hcardT
  refine hK _ (t12e_sqfree_prod T hTprime) hn1 ?_ ?_
  · intro hpr
    have h1 := Nat.Prime.primeFactors hpr
    rw [hpf] at h1
    have h2 : T.card = 1 := by rw [h1, Finset.card_singleton]
    omega
  · intro p hp
    rw [hpf] at hp
    have hpd : p - 1 ∣ L' := by
      rw [hTdef] at hp
      rcases Finset.mem_union.1 hp with h | h
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
        exact hdiv1 i
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
        exact hdiv2 j
    exact hpd.trans hL'

private theorem t12_core (hD : InducedStatement) (hT : TuplesStatement) (hK : KorseltStatement)
    (m : ℕ) (hm : 2 ≤ m) (a : ℤ) (ha : Int.gcd a m = 1) (X : ℝ) (hX : 9 ≤ X)
    (hsm : a ≡ 1 [ZMOD (smoothPart m X : ℤ)])
    (P : Finset ℕ) (L : ℕ) (hL0 : L ≠ 0) (hLpf : ∀ q : ℕ, q.Prime → q ∣ L → (q : ℝ) ≤ X / 3)
    (hP : ∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X ∧ ¬ p ∣ m ∧ (p - 1) ∣ L)
    (k : ℕ) (hk : 1 ≤ k) (qs : Fin k → ℕ) (hqinj : Function.Injective qs)
    (hqp : ∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ ¬ qs j ∣ m)
    (D η : ℝ) (hDge : (m : ℝ) * L * X ^ k ≤ D) (hη : 0 < η) (hη3 : η ≤ 1 / 3)
    (hηN : 4 * (k : ℝ) ≤ η * P.card)
    (hcorr : ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
        (∀ χ ∈ S, IsPrimCond D χ ∧ χ.1 ≠ 1 ∧ η * P.card ≤ ‖∑ p ∈ P, χ.2 (p : ZMod χ.1)‖) →
        ∑ χ ∈ S, ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖ < 1 / 8)
    (B : ℝ)
    (hRS : ∀ (Q : ℕ) (N' : ℝ), (m : ℝ) ≤ Q → (Q : ℝ) ≤ D → (P.card : ℝ) - 2 * k ≤ N' →
      ∃ r s : ℕ, 1 ≤ r ∧ 2 * r + 2 ≤ s ∧ X ^ r < Q ∧
        (2 * η) ^ (s - 2 - 2 * r) * ((Nat.totient Q : ℝ) * r.factorial / N' ^ r) ≤ 1 / 8 ∧
        (s : ℝ) ^ 2 ≤ N' ∧ X ^ (s + k) ≤ B) :
    ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ B := by
  classical
  have hmne : m ≠ 0 := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hmne
  have hXpos : 0 < X := by linarith
  have hq1 : ∀ j, 2 ≤ qs j := fun j => (hqp j).1.two_le
  have hqXlt : ∀ j, (qs j : ℝ) < X := fun j => by have := (hqp j).2.2.1; linarith
  have hqX : ∀ j, (qs j : ℝ) ≤ X := fun j => (hqXlt j).le
  obtain ⟨M0, hM0ne, hM0dvd, hM0pr, hM0le⟩ := t12e_M0 qs X hq1 hqX
  obtain ⟨L', hL'def⟩ : ∃ L' : ℕ, L' = Nat.lcm L M0 := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = Nat.lcm m L' := ⟨_, rfl⟩
  have hL'ne : L' ≠ 0 := by rw [hL'def]; exact Nat.lcm_ne_zero hL0 hM0ne
  have hQne : Q ≠ 0 := by rw [hQdef]; exact Nat.lcm_ne_zero hmne hL'ne
  have hLL' : L ∣ L' := by rw [hL'def]; exact Nat.dvd_lcm_left L M0
  have hM0L' : M0 ∣ L' := by rw [hL'def]; exact Nat.dvd_lcm_right L M0
  have hL'dvd : L' ∣ L * M0 := by
    rw [hL'def]; exact Nat.lcm_dvd (dvd_mul_right L M0) (dvd_mul_left M0 L)
  have hmQ : m ∣ Q := by rw [hQdef]; exact Nat.dvd_lcm_left m L'
  have hL'Q : L' ∣ Q := by rw [hQdef]; exact Nat.dvd_lcm_right m L'
  have hQdvd : Q ∣ m * L' := by
    rw [hQdef]; exact Nat.lcm_dvd (dvd_mul_right m L') (dvd_mul_left L' m)
  have hQ2 : 2 ≤ Q := le_trans hm (Nat.le_of_dvd (Nat.pos_of_ne_zero hQne) hmQ)
  have hmQR : (m : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hQne) hmQ
  have hQle : (Q : ℝ) ≤ D := by
    have h1 : Q ≤ m * L' :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hmne) (Nat.pos_of_ne_zero hL'ne)) hQdvd
    have h2 : L' ≤ L * M0 :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hL0) (Nat.pos_of_ne_zero hM0ne)) hL'dvd
    have h1' : (Q : ℝ) ≤ m * L' := by exact_mod_cast h1
    have h2' : (L' : ℝ) ≤ L * M0 := by exact_mod_cast h2
    have hLR : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have h3 : (L : ℝ) * M0 ≤ L * X ^ k := mul_le_mul_of_nonneg_left hM0le hLR
    calc (Q : ℝ) ≤ m * L' := h1'
      _ ≤ m * (L * X ^ k) := mul_le_mul_of_nonneg_left (h2'.trans h3) hmR.le
      _ = m * L * X ^ k := by ring
      _ ≤ D := hDge
  -- prime divisors
  have hpL' : ∀ p : ℕ, p.Prime → p ∣ L' → p ∣ L ∨ p ∣ M0 := by
    intro p hp h
    rw [hL'def] at h
    exact (Nat.Prime.dvd_lcm hp).1 h
  have hL'pf : ∀ q : ℕ, q.Prime → q ∣ L' → (q : ℝ) ≤ X := by
    intro q hq hdv
    rcases hpL' q hq hdv with h | h
    · linarith [hLpf q hq h]
    · obtain ⟨j, hj⟩ := hM0pr q hq h
      have hpos : 0 < qs j - 1 := by have := hq1 j; omega
      have h1 := Nat.le_of_dvd hpos hj
      have h2 : (q : ℝ) ≤ ((qs j - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((qs j - 1 : ℕ) : ℝ) ≤ qs j := by exact_mod_cast Nat.sub_le _ _
      linarith [hqX j]
  have hgcd : Nat.gcd L' m ∣ smoothPart m X :=
    t12e_dvd_smooth m _ hmne X (Nat.gcd_dvd_right _ _)
      (fun p hp hpd => hL'pf p hp (hpd.trans (Nat.gcd_dvd_left _ _)))
  have hd : a ≡ 1 [ZMOD (Nat.gcd L' m : ℤ)] :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hgcd) hsm
  obtain ⟨g, hg1, hga, hgc0⟩ := t12e_crt m L' hmne hL'ne a ha hd
  have hgc : IsCoprime g (Q : ℤ) := by rw [hQdef]; exact hgc0
  -- the set P'
  obtain ⟨P', hP'def⟩ : ∃ P' : Finset ℕ,
      P' = P.filter (fun p => (∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1) := ⟨_, rfl⟩
  have hP'mem : ∀ p, p ∈ P' ↔ p ∈ P ∧ ((∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1) := by
    intro p; rw [hP'def, Finset.mem_filter]
  have hcardP' : (P.card : ℝ) - 2 * k ≤ P'.card := by
    rw [hP'def]
    exact t12e_card_P' P X hX (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) qs hqXlt hq1
  -- units
  have hnotQ : ∀ p : ℕ, p.Prime → ¬ p ∣ m → ¬ p ∣ L → (∀ j, ¬ p ∣ qs j - 1) → ¬ p ∣ Q := by
    intro p hp h1 h2 h3 h
    rw [hQdef] at h
    rcases (Nat.Prime.dvd_lcm hp).1 h with h' | h'
    · exact h1 h'
    · rcases hpL' p hp h' with h'' | h''
      · exact h2 h''
      · obtain ⟨j, hj⟩ := hM0pr p hp h''
        exact h3 j hj
  have hP'prop : ∀ p ∈ P', p.Prime ∧ ¬ p ∣ Q ∧ (p : ℝ) ≤ X := by
    intro p hp
    obtain ⟨hpP, -, hpj⟩ := (hP'mem p).1 hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hP p hpP
    refine ⟨h1, hnotQ p h1 h4 (fun h => absurd (hLpf p h1 h) (not_le.2 h2)) hpj, h3⟩
  have hqprop' : ∀ j, (qs j).Prime ∧ ¬ qs j ∣ Q ∧ qs j ∉ P' := by
    intro j
    obtain ⟨h1, h2, h3, h4⟩ := hqp j
    refine ⟨h1, hnotQ _ h1 h4 ?_ ?_, ?_⟩
    · intro h
      have := hLpf _ h1 h
      linarith
    · intro i
      exact t12e_not_dvd_pred X hX _ _ h1 (hqp i).1 h2 (hqp i).2.1 (hqp i).2.2.1
    · intro hmem
      obtain ⟨-, hne, -⟩ := (hP'mem _).1 hmem
      exact hne j rfl
  have hcopQ : ∀ p : ℕ, p.Prime → ¬ p ∣ Q → Nat.Coprime p Q := fun p hp h =>
    (Nat.Prime.coprime_iff_not_dvd hp).2 h
  -- characters
  haveI : NeZero Q := ⟨hQne⟩
  obtain ⟨F, hFinj, hF⟩ := hD Q
  obtain ⟨𝒳, h𝒳def⟩ : ∃ 𝒳 : Finset (DirichletCharacter ℂ Q), 𝒳 = (Finset.univ :
      Finset (DirichletCharacter ℂ Q)).filter
      (fun ϑ => ϑ ≠ 1 ∧ η * P.card ≤ ‖∑ p ∈ P, (F ϑ).2 (p : ZMod (F ϑ).1)‖) := ⟨_, rfl⟩
  have h𝒳mem : ∀ ϑ, ϑ ∈ 𝒳 ↔ ϑ ≠ 1 ∧ η * P.card ≤ ‖∑ p ∈ P, (F ϑ).2 (p : ZMod (F ϑ).1)‖ := by
    intro ϑ; rw [h𝒳def, Finset.mem_filter]; simp
  have h𝒳1 : ∀ ϑ ∈ 𝒳, ϑ ≠ 1 := fun ϑ h => ((h𝒳mem ϑ).1 h).1
  have h𝒳bound : ∀ ϑ : DirichletCharacter ℂ Q, ϑ ≠ 1 → ϑ ∉ 𝒳 →
      ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ≤ (2 * η) * P'.card := by
    intro ϑ hϑ1 hϑ𝒳
    have hlt : ‖∑ p ∈ P, (F ϑ).2 (p : ZMod (F ϑ).1)‖ < η * P.card := by
      by_contra hcon
      exact hϑ𝒳 ((h𝒳mem ϑ).2 ⟨hϑ1, not_lt.1 hcon⟩)
    have hsum_eq : ∑ p ∈ P', ϑ (p : ZMod Q) = ∑ p ∈ P', (F ϑ).2 (p : ZMod (F ϑ).1) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact (hF ϑ).2.2.2.2 p (hcopQ p (hP'prop p hp).1 (hP'prop p hp).2.1)
    have hsplit := Finset.sum_filter_add_sum_filter_not P
      (fun p => (∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1) (fun p => (F ϑ).2 (p : ZMod (F ϑ).1))
    have hcsplit := Finset.card_filter_add_card_filter_not (s := P)
      (fun p => (∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1)
    rw [← hP'def] at hsplit hcsplit
    have hrest : ‖∑ p ∈ P.filter (fun p => ¬ ((∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1)),
        (F ϑ).2 (p : ZMod (F ϑ).1)‖ ≤
        ((P.filter (fun p => ¬ ((∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1))).card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p ∈ P.filter (fun p => ¬ ((∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1)),
            ‖(F ϑ).2 (p : ZMod (F ϑ).1)‖
          ≤ ∑ p ∈ P.filter (fun p => ¬ ((∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1)), (1 : ℝ) :=
            Finset.sum_le_sum (fun p _ => DirichletCharacter.norm_le_one _ _)
        _ = _ := by simp
    have hcsplitR : (P'.card : ℝ) + ((P.filter (fun p => ¬ ((∀ j, p ≠ qs j) ∧
        ∀ j, ¬ p ∣ qs j - 1))).card : ℝ) = P.card := by exact_mod_cast hcsplit
    have hsub : ∑ p ∈ P', (F ϑ).2 (p : ZMod (F ϑ).1) =
        ∑ p ∈ P, (F ϑ).2 (p : ZMod (F ϑ).1) -
        ∑ p ∈ P.filter (fun p => ¬ ((∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1)),
          (F ϑ).2 (p : ZMod (F ϑ).1) := eq_sub_of_add_eq hsplit
    have hnorm : ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ≤ η * P.card +
        ((P.filter (fun p => ¬ ((∀ j, p ≠ qs j) ∧ ∀ j, ¬ p ∣ qs j - 1))).card : ℝ) := by
      rw [hsum_eq, hsub]
      exact (norm_sub_le _ _).trans (add_le_add hlt.le hrest)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h1' := mul_le_mul_of_nonneg_left hcardP' (by linarith : (0 : ℝ) ≤ 2 * η)
    have h2' : η * k ≤ (1 / 3) * k := mul_le_mul_of_nonneg_right hη3 hk0
    nlinarith [hnorm, hcsplitR, hcardP', hηN, h1', h2']
  have h𝒳sum : ∑ ϑ ∈ 𝒳, ∏ j, ‖(1 + ϑ (qs j : ZMod Q)) / 2‖ ≤ 1 / 8 := by
    have hS : ∀ χ ∈ 𝒳.image F, IsPrimCond D χ ∧ χ.1 ≠ 1 ∧
        η * P.card ≤ ‖∑ p ∈ P, χ.2 (p : ZMod χ.1)‖ := by
      intro χ hχ
      obtain ⟨ϑ, hϑ, rfl⟩ := Finset.mem_image.1 hχ
      obtain ⟨hϑ1, hϑb⟩ := (h𝒳mem ϑ).1 hϑ
      obtain ⟨hf1, hfdvd, hfprim, hfne, -⟩ := hF ϑ
      refine ⟨⟨hf1, ?_, hfprim⟩, hfne hϑ1, hϑb⟩
      have : (F ϑ).1 ≤ Q := Nat.le_of_dvd (Nat.pos_of_ne_zero hQne) hfdvd
      have h' : ((F ϑ).1 : ℝ) ≤ Q := by exact_mod_cast this
      linarith
    have := hcorr (𝒳.image F) hS
    rw [Finset.sum_image (fun x _ y _ h => hFinj h)] at this
    refine le_of_lt (lt_of_le_of_lt (le_of_eq ?_) this)
    apply Finset.sum_congr rfl
    intro ϑ _
    apply Finset.prod_congr rfl
    intro j _
    rw [(hF ϑ).2.2.2.2 (qs j) (hcopQ _ (hqprop' j).1 (hqprop' j).2.1)]
  -- parameters r, s
  obtain ⟨r, s, hr1, hrs, hXr, ht, hsN, hB⟩ := hRS Q P'.card hmQR hQle hcardP'
  obtain ⟨ps, hpsinj, hpsmem, I, hI⟩ := hT Q hQ2 X P' hP'prop k qs hqinj hqprop' (2 * η)
    (by linarith) (by linarith) 𝒳 h𝒳1 h𝒳bound h𝒳sum r s hr1 hrs hXr ht hsN g hgc
  -- the number n
  have hpsP : ∀ i, ps i ∈ P := fun i => ((hP'mem _).1 (hpsmem i)).1
  have hpsne : ∀ i j, ps i ≠ qs j := fun i j => ((hP'mem _).1 (hpsmem i)).2.1 j
  have hng : ((∏ i, ps i) * ∏ j ∈ I, qs j : ℕ) ≡ g [ZMOD Q] := by
    exact (ZMod.intCast_eq_intCast_iff _ _ Q).1 hI
  have hn1 : ((∏ i, ps i) * ∏ j ∈ I, qs j : ℕ) ≡ 1 [ZMOD L'] :=
    (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hL'Q) hng).trans hg1
  have hna : ((∏ i, ps i) * ∏ j ∈ I, qs j : ℕ) ≡ a [ZMOD m] :=
    (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hmQ) hng).trans hga
  have hnpos : 0 < (∏ i, ps i) * ∏ j ∈ I, qs j := by
    apply Nat.mul_pos
    · exact Finset.prod_pos (fun i _ => (hP _ (hpsP i)).1.pos)
    · exact Finset.prod_pos (fun j _ => (hqp j).1.pos)
  have hL'n : L' ∣ ((∏ i, ps i) * ∏ j ∈ I, qs j) - 1 := by
    have h := hn1.symm
    rw [Int.modEq_iff_dvd] at h
    have h2 : ((((∏ i, ps i) * ∏ j ∈ I, qs j) - 1 : ℕ) : ℤ) =
        (((∏ i, ps i) * ∏ j ∈ I, qs j : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub hnpos]; simp
    exact Int.natCast_dvd_natCast.1 (by rw [h2]; exact h)
  have hcarm : IsCarmichael ((∏ i, ps i) * ∏ j ∈ I, qs j) := by
    refine t12e_carm hK (by omega) ps qs I hpsinj hqinj (fun i => (hP _ (hpsP i)).1)
      (fun j => (hqp j).1) hpsne L' (fun i => ?_) (fun j => ?_) hL'n
    · exact (hP _ (hpsP i)).2.2.2.2.trans hLL'
    · exact (hM0dvd j).trans hM0L'
  refine ⟨_, hcarm, hna, ?_⟩
  -- size
  have hps_le : ∀ i, (ps i : ℝ) ≤ X := fun i => (hP _ (hpsP i)).2.2.1
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hIk : I.card ≤ k := by
    calc I.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ I
      _ = k := by simp
  have h1 : ∏ i, (ps i : ℝ) ≤ X ^ s := by
    calc ∏ i, (ps i : ℝ) ≤ ∏ _i : Fin s, X :=
          Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hps_le i)
      _ = X ^ s := by simp
  have h2 : ∏ j ∈ I, (qs j : ℝ) ≤ X ^ I.card := by
    calc ∏ j ∈ I, (qs j : ℝ) ≤ ∏ _j ∈ I, X :=
          Finset.prod_le_prod (fun j _ => Nat.cast_nonneg _) (fun j _ => hqX j)
      _ = X ^ I.card := by simp
  have h3 : X ^ I.card ≤ X ^ k := pow_le_pow_right₀ hX1 hIk
  have hcast : (((∏ i, ps i) * ∏ j ∈ I, qs j : ℕ) : ℝ) = (∏ i, (ps i : ℝ)) * ∏ j ∈ I, (qs j : ℝ) := by
    push_cast; rfl
  rw [hcast]
  calc (∏ i, (ps i : ℝ)) * ∏ j ∈ I, (qs j : ℝ) ≤ X ^ s * X ^ k := by
        apply mul_le_mul h1 (h2.trans h3) (Finset.prod_nonneg (fun j _ => Nat.cast_nonneg _))
          (pow_nonneg (by linarith) _)
    _ = X ^ (s + k) := (pow_add X s k).symm
    _ ≤ B := hB

private theorem t12_Dfacts (τ θ δ C₁ : ℝ) (hδ1 : δ < 1) (m L k : ℕ) (hm : 2 ≤ m) (hL0 : L ≠ 0) (X : ℝ)
    (hPF : PF τ θ δ C₁ X) (hlam : Real.log m = X ^ (1 / τ)) (hXm : X < m)
    (hk3 : (k : ℝ) ≤ 3 * Real.log X) (hlogL : Real.log L ≤ X ^ θ * Real.log X) :
    X ≤ (m : ℝ) * L * X ^ k ∧ Real.log ((m : ℝ) * L * X ^ k) ≤ (1 + δ) * X ^ (1 / τ) ∧
      Real.log (3 * ((m : ℝ) * L * X ^ k)) ≤ 2 * X ^ (1 / τ) := by
  obtain ⟨hX9, hℓ17, hC3, hC4, -⟩ := hPF
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hXpos : 0 < X := by linarith
  have hlamX : 0 < X ^ (1 / τ) := Real.rpow_pos_of_pos hXpos _
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL0
  have hLpos : (0 : ℝ) < L := by linarith
  have hXk : (1 : ℝ) ≤ X ^ k := one_le_pow₀ (by linarith)
  have hDpos : 0 < (m : ℝ) * L * X ^ k := mul_pos (mul_pos hmR hLpos) (pow_pos hXpos k)
  have h1 : (m : ℝ) ≤ m * L := le_mul_of_one_le_right hmR.le hLR
  have h2 : (m : ℝ) * L ≤ m * L * X ^ k := le_mul_of_one_le_right (mul_pos hmR hLpos).le hXk
  have hlogD : Real.log ((m : ℝ) * L * X ^ k) = Real.log m + Real.log L + k * Real.log X := by
    rw [Real.log_mul (mul_pos hmR hLpos).ne' (pow_pos hXpos k).ne',
      Real.log_mul hmR.ne' hLpos.ne', Real.log_pow]
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hkℓ : (k : ℝ) * Real.log X ≤ 3 * Real.log X * Real.log X :=
    mul_le_mul_of_nonneg_right hk3 (by linarith)
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hlogD, hlam]
    linarith [hlogL, hkℓ, hC4]
  · rw [Real.log_mul (by norm_num) hDpos.ne', hlogD, hlam]
    linarith [hlogL, hkℓ, hC4, mul_pos (sub_pos.2 hδ1) hlamX]

private theorem t12_hRS (τ θ δ C₁ M X : ℝ) (hτ : 2 < τ) (hδ : 0 < δ) (hδϰ : δ < (τ - 2) / (4 * τ))
    (hC₁ : 1 ≤ C₁) (hPF : PF τ θ δ C₁ X)
    (hM : (2 + (1 / τ + 2 * δ) / ((τ - 2) / (4 * τ) - δ)) * (1 + δ) + δ ≤ M)
    (m : ℕ) (hm : 2 ≤ m) (hlam : Real.log m = X ^ (1 / τ)) (hXm : X < m)
    (P : Finset ℕ) (k : ℕ) (η D : ℝ) (hη0 : 0 < η)
    (hηt : 2 * η ≤ X ^ (-((τ - 2) / (4 * τ) - δ)))
    (hk3 : (k : ℝ) ≤ 3 * Real.log X) (hlogD : Real.log D ≤ (1 + δ) * X ^ (1 / τ))
    (hPcard : X ^ (1 - δ) / 2 ≤ (P.card : ℝ)) :
    ∀ (Q : ℕ) (N' : ℝ), (m : ℝ) ≤ Q → (Q : ℝ) ≤ D → (P.card : ℝ) - 2 * k ≤ N' →
      ∃ r s : ℕ, 1 ≤ r ∧ 2 * r + 2 ≤ s ∧ X ^ r < Q ∧
        (2 * η) ^ (s - 2 - 2 * r) * ((Nat.totient Q : ℝ) * r.factorial / N' ^ r) ≤ 1 / 8 ∧
        (s : ℝ) ^ 2 ≤ N' ∧ X ^ (s + k) ≤ (m : ℝ) ^ M := by
  intro Q N' hmQ hQD hN'
  have hPF' := hPF
  obtain ⟨hX9, hℓ17, hC3, hC4, hC5, hC6, hC7, hC8, -⟩ := hPF'
  have hXpos : 0 < X := by linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨r, s, h1, h2, h3, h4, h5, h6⟩ :=
    t12_numRS τ θ δ C₁ M X hτ hδ hδϰ hC₁ hPF hM (2 * η) (by linarith) hηt k hk3 D hlogD Q N'
      (lt_of_lt_of_le hXm hmQ) hQD (by linarith)
  refine ⟨r, s, h1, h2, h3, h4, h5, ?_⟩
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hXpos, Real.rpow_def_of_pos hmR]
  apply Real.exp_le_exp.2
  rw [← hlam] at h6
  calc Real.log X * ((s + k : ℕ) : ℝ) = ((s + k : ℕ) : ℝ) * Real.log X := mul_comm _ _
    _ ≤ M * Real.log m := h6
    _ = Real.log m * M := mul_comm _ _

private theorem t12_body (hD : InducedStatement) (hT : TuplesStatement) (hK : KorseltStatement)
    (hL : LcmStatement) (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1 / 2) (τ : ℝ) (hτ : 2 < τ)
    (δ C₁ X₀ M : ℝ) (hδ : 0 < δ) (hδϰ : δ < (τ - 2) / (4 * τ)) (hCb : CorrBody C₁ X₀)
    (hM : (2 + (1 / τ + 2 * δ) / ((τ - 2) / (4 * τ) - δ)) * (1 + δ) + δ ≤ M)
    (m : ℕ) (hm : 2 ≤ m) (X : ℝ) (hXdef : X = Real.log m ^ τ)
    (hX0 : X₀ ≤ X) (hPF : PF τ θ δ C₁ X) (hsup : X ^ (1 - δ) ≤ (supplyOneCount θ X : ℝ))
    (hXm : X < m) (a : ℤ) (ha : Int.gcd a m = 1) (hsm : a ≡ 1 [ZMOD (smoothPart m X : ℤ)]) :
    ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ M := by
  classical
  have hC₁ : 1 ≤ C₁ := hCb.1
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg hm1.le
  have hlam : Real.log m = X ^ (1 / τ) := by
    rw [hXdef, ← Real.rpow_mul hlog0, mul_one_div_cancel (by linarith : τ ≠ 0), Real.rpow_one]
  have hPF' := hPF
  obtain ⟨hX9, hℓ17, hC3, -⟩ := hPF
  have hδ1 : δ < 1 := by
    have : (τ - 2) / (4 * τ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  obtain ⟨P, L, hP, hL0, hLpf, hPcard, hlogL⟩ :=
    t12_pool hL θ δ hθ hθ' m hm X hX9 hsup (by rw [hlam]; exact hC3)
  obtain ⟨k, hk1, hk3, hk77⟩ := t12_kfacts X hX9 hℓ17
  obtain ⟨Q₀, hQ₀, hQ₀c, hQ₀mem⟩ := t12_Q0 m hm X hX9
  obtain ⟨hD1, hlogD_le, hD2⟩ := t12_Dfacts τ θ δ C₁ hδ1 m L k hm hL0 X hPF' hlam hXm hk3 hlogL
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (m : ℝ) * L * X ^ k := ⟨_, rfl⟩
  rw [← hDdef] at hD1 hlogD_le hD2
  obtain ⟨η, hη0, hη3, hηt, hηN, qs, hqinj, hqprop, hcorr⟩ :=
    t12_apply_C τ θ δ C₁ X₀ hτ hδ hδϰ hCb X hX0 hPF' P
      (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.1⟩) hPcard k hk1 hk3 hk77 Q₀ hQ₀
      (by rw [← hlam]; exact hQ₀c) D hD1 hD2
  have hqp : ∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ ¬ qs j ∣ m := by
    intro j
    obtain ⟨h1, h2, h3, h4⟩ := hqprop j
    exact ⟨h1, h2, h3, fun hd => h4 (hQ₀mem _ h1 h2 h3 hd)⟩
  have hRS := t12_hRS τ θ δ C₁ M X hτ hδ hδϰ hC₁ hPF' hM m hm hlam hXm P k η D hη0 hηt hk3
    hlogD_le hPcard
  exact t12_core hD hT hK m hm a ha X hX9 hsm P L hL0 hLpf hP k hk1 qs hqinj hqp D η hDdef.symm.le
    hη0 hη3 hηN hcorr ((m : ℝ) ^ M) hRS

private theorem t12_least_in_class (hGRH : ABCarmichael.GRHStatement) (hC : CorrT0Statement)
    (hD : InducedStatement) (hT : TuplesStatement) (hK : KorseltStatement) (hL : LcmStatement)
    (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hS : SupplyOne θ) (τ : ℝ) (hτ : 2 < τ) (hτθ : τ < 1 / θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
      a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
      ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (2 * τ / (τ - 2) + ε) := by
  obtain ⟨C₁, X₀, hCb⟩ := t12_corr_split hC
  obtain ⟨δ, hδ, hδϰ, hδM⟩ := t12_choose_delta τ ε hτ hε
  have hPFev := t12_PF_ev τ θ δ C₁ hτ hθ hτθ hδ hδϰ
  have hsupev := hS δ hδ
  have hXtend : Tendsto (fun m : ℕ => Real.log (m : ℝ) ^ τ) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < τ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlt : ∀ᶠ x : ℝ in atTop, Real.log x ^ τ < x := by
    have h := (isLittleO_log_rpow_rpow_atTop τ one_pos).bound (c := 1 / 2) (by norm_num)
    filter_upwards [h, eventually_gt_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl τ),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) 1), Real.rpow_one] at hx
    linarith
  have hev : ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ PF τ θ δ C₁ (Real.log m ^ τ) ∧ X₀ ≤ Real.log m ^ τ ∧
      (Real.log m ^ τ) ^ (1 - δ) ≤ (supplyOneCount θ (Real.log m ^ τ) : ℝ) ∧
      Real.log m ^ τ < m := by
    have h1 := hXtend.eventually (hPFev.and ((eventually_ge_atTop X₀).and hsupev))
    have h2 := tendsto_natCast_atTop_atTop.eventually hlt
    filter_upwards [h1, h2, eventually_ge_atTop 2] with m h1 h2 h3
    exact ⟨h3, h1.1, h1.2.1, h1.2.2, h2⟩
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨m₀, fun m hm a ha hsm => ?_⟩
  obtain ⟨h2, hPF, hX0, hsup, hXm⟩ := hm₀ m hm
  exact t12_body hD hT hK hL θ hθ hθ' τ hτ δ C₁ X₀ (2 * τ / (τ - 2) + ε) hδ hδϰ hCb hδM m h2 _ rfl
    hX0 hPF hsup hXm a ha hsm

private theorem solution_local (hGRH : ABCarmichael.GRHStatement) (hC : CorrT0Statement)
    (hD : InducedStatement) (hT : TuplesStatement) (hK : KorseltStatement) (hL : LcmStatement)
    (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hS : SupplyOne θ) (τ : ℝ) (hτ : 2 < τ) (hτθ : τ < 1 / θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
      a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
      ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (2 * τ / (τ - 2) + ε) :=
  t12_least_in_class hGRH hC hD hT hK hL θ hθ hθ' hS τ hτ hτθ ε hε


theorem _root_.P2MRelease.sol_CarmichaelShort_least_in_class (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hS : SupplyOne θ) (τ : ℝ) (hτ : 2 < τ) (hτθ : τ < 1 / θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
      a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
      ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (2 * τ / (τ - 2) + ε) := by
  refine t12_least_in_class hGRH (CarmichaelShort.t12_correction_T0 hGRH) ?_ ?_ ?_ ?_ θ hθ hθ' hS τ hτ hτθ ε hε
  · intro Q _
    exact CarmichaelShort.t12_induced_primitive Q
  · intro Q hQ X P' hP' k qs hqi hqs t₁ ht₁ ht₁' 𝒳 h1 h2 h3 r s hr hs hXr ht hsN g hg
    exact CarmichaelShort.tuples_prescribed_product Q hQ X P' hP' k qs hqi hqs t₁ ht₁ ht₁' 𝒳 h1 h2 h3 r s hr hs hXr ht hsN g hg
  · intro n h1 h2 h3 h4
    exact CarmichaelShort.korselt_lemma n h1 h2 h3 h4
  · intro S u y B hy hB hu
    exact ACarmichael.lcm_smooth_bound S u y B hy hB hu
