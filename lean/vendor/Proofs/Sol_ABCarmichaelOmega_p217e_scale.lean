/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217e_scale`, Prove2Me theorem bad8d0db-0413-5a08-ae8b-cddcffa87fdb
  https://prove2.me/theorems/bad8d0db-0413-5a08-ae8b-cddcffa87fdb
Submission 1f3d26e8-c6a2-446e-bf89-ccda9228bbad by vincentmele,
  submitted 2026-12-25 04:43 UTC, accepted 2026-12-25 04:44 UTC.
Statement by vincentmele, published 2026-12-25 04:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:44 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217e_scale`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

open Filter Topology

private noncomputable def p217e_scale_kt (C x : ℝ) : ℝ := 98 + 8 * (C - 1) * Real.log (Real.log x)

private noncomputable def p217e_scale_G (C x : ℝ) : ℝ :=
  0.015 * x / (2 * Real.log x ^ C * p217e_scale_kt C x)

private lemma p217e_scale_kt_ge (C : ℝ) (hC : 1 ≤ C) (x : ℝ) (hL : 1 ≤ Real.log x) :
    98 ≤ p217e_scale_kt C x := by
  unfold p217e_scale_kt
  have := mul_nonneg (show 0 ≤ 8 * (C - 1) by linarith) (Real.log_nonneg hL)
  linarith

private lemma p217e_scale_den_pos (C : ℝ) (hC : 1 ≤ C) (x : ℝ) (hL : 2 ≤ Real.log x) :
    0 < 2 * Real.log x ^ C * p217e_scale_kt C x := by
  have h1 := p217e_scale_kt_ge C hC x (by linarith)
  have h2 : 0 < Real.log x ^ C := Real.rpow_pos_of_pos (by linarith) C
  positivity

private lemma p217e_scale_logbound (A D B δ : ℝ) (hD : 0 < D) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → A + Real.log (D + B * t) ≤ δ * t := by
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = 2 * (B + 1) / δ := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; positivity
  have hδ' := hδ.ne'
  have hm' := hm.ne'
  have hBm : B / m ≤ δ / 2 := by
    rw [div_le_iff₀ hm, hmdef]
    have : δ / 2 * (2 * (B + 1) / δ) = B + 1 := by field_simp
    linarith
  refine ⟨max 0 (2 / δ * (A + Real.log m + D / m)), le_max_left _ _, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 2 / δ * (A + Real.log m + D / m) ≤ t := le_trans (le_max_right _ _) ht
  have hK : A + Real.log m + D / m ≤ δ / 2 * t := by
    have : A + Real.log m + D / m = δ / 2 * (2 / δ * (A + Real.log m + D / m)) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left ht1 (by positivity)
  have hy : 0 < D + B * t := by positivity
  have hq : 0 < (D + B * t) / m := by positivity
  have h1 := Real.log_le_sub_one_of_pos hq
  have h2 := Real.log_div hy.ne' hm'
  have h3 : (D + B * t) / m = D / m + B / m * t := by field_simp
  have h4 : B / m * t ≤ δ / 2 * t := mul_le_mul_of_nonneg_right hBm ht0
  have h5 : Real.log ((D + B * t) / m) ≤ D / m + B / m * t - 1 :=
    h1.trans_eq (by rw [h3])
  linarith

private lemma p217e_scale_pt (C : ℝ) (hC : 1 ≤ C) (α s M x : ℝ) (hMdef : M = 98 + 8 * (C - 1))
    (hs1 : α + s ≤ 1 - s) (hs2 : 1 / 2 ≤ 1 - s)
    (hx : 1 ≤ x) (hL : 2 ≤ Real.log x)
    (h4 : Real.log x ^ (C + 1) ≤ 0.015 / (2 * M) * x ^ s) (h5 : Real.log x ≤ x ^ s) :
    x ^ α * Real.log x ≤ p217e_scale_G C x ∧ √x ≤ p217e_scale_G C x := by
  have hx0 : 0 < x := by linarith
  have hM : 0 < M := by rw [hMdef]; linarith
  have hLpos : 0 < Real.log x := by linarith
  have hlogL2 : Real.log (Real.log x) ≤ Real.log x := by
    have := Real.log_le_sub_one_of_pos hLpos
    linarith
  have hkt1 : p217e_scale_kt C x ≤ M * Real.log x := by
    unfold p217e_scale_kt
    have := mul_le_mul_of_nonneg_left hlogL2 (show 0 ≤ 8 * (C - 1) by linarith)
    rw [hMdef]
    nlinarith
  have hD := p217e_scale_den_pos C hC x hL
  have hLC : 0 < Real.log x ^ C := Real.rpow_pos_of_pos hLpos C
  have e : Real.log x ^ (C + 1) = Real.log x ^ C * Real.log x :=
    Real.rpow_add_one hLpos.ne' C
  have hDle : 2 * Real.log x ^ C * p217e_scale_kt C x ≤ 0.015 * x ^ s :=
    calc 2 * Real.log x ^ C * p217e_scale_kt C x
        ≤ 2 * Real.log x ^ C * (M * Real.log x) :=
          mul_le_mul_of_nonneg_left hkt1 (by positivity)
      _ = 2 * M * (Real.log x ^ C * Real.log x) := by ring
      _ = 2 * M * Real.log x ^ (C + 1) := by rw [e]
      _ ≤ 2 * M * (0.015 / (2 * M) * x ^ s) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 0.015 * x ^ s := by field_simp
  have hG : x ^ (1 - s) ≤ p217e_scale_G C x := by
    unfold p217e_scale_G
    rw [le_div_iff₀ hD]
    calc x ^ (1 - s) * (2 * Real.log x ^ C * p217e_scale_kt C x)
        ≤ x ^ (1 - s) * (0.015 * x ^ s) :=
          mul_le_mul_of_nonneg_left hDle (Real.rpow_nonneg hx0.le _)
      _ = 0.015 * (x ^ (1 - s) * x ^ s) := by ring
      _ = 0.015 * x := by rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  constructor
  · calc x ^ α * Real.log x ≤ x ^ α * x ^ s :=
          mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hx0.le _)
      _ = x ^ (α + s) := (Real.rpow_add hx0 _ _).symm
      _ ≤ x ^ (1 - s) := Real.rpow_le_rpow_of_exponent_le hx hs1
      _ ≤ _ := hG
  · calc √x = x ^ (1 / (2 : ℝ)) := Real.sqrt_eq_rpow x
      _ ≤ x ^ (1 - s) := Real.rpow_le_rpow_of_exponent_le hx hs2
      _ ≤ _ := hG

private lemma p217e_scale_start (C : ℝ) (hC : 1 ≤ C) (α : ℝ) (hα₁ : α < 1) (X : ℝ) :
    ∃ X1 : ℝ, X ≤ X1 ∧ 1 ≤ X1 ∧ ∀ x : ℝ, X1 ≤ x →
      2 ≤ Real.log x ∧ x ^ α * Real.log x ≤ p217e_scale_G C x ∧ √x ≤ p217e_scale_G C x := by
  obtain ⟨s, hs0, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ α + s ≤ 1 - s ∧ 1 / 2 ≤ 1 - s :=
    ⟨min ((1 - α) / 2) (1 / 4), lt_min (by linarith) (by norm_num),
      by linarith [min_le_left ((1 - α) / 2) (1 / 4)],
      by linarith [min_le_right ((1 - α) / 2) (1 / 4)]⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 98 + 8 * (C - 1) := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; linarith
  have hc : 0 < 0.015 / (2 * M) := by positivity
  have e1 : ∀ᶠ x : ℝ in atTop, 2 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 2
  have e2 : ∀ᶠ x : ℝ in atTop, max X 1 ≤ x := eventually_ge_atTop _
  have e3 : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ (C + 1)‖ ≤ 0.015 / (2 * M) * ‖x ^ s‖ :=
    (isLittleO_log_rpow_rpow_atTop (C + 1) hs0).bound hc
  have e4 : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ (1 : ℝ)‖ ≤ 1 * ‖x ^ s‖ :=
    (isLittleO_log_rpow_rpow_atTop 1 hs0).bound one_pos
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨max X0 (max X 1), le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _), fun x hx => ?_⟩
  obtain ⟨hL, hxm, h3, h4⟩ := hX0 x (le_trans (le_max_left _ _) hx)
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hx0 : 0 < x := by linarith
  have hLn : 0 ≤ Real.log x := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hLn _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at h3
  rw [Real.rpow_one, Real.norm_of_nonneg hLn, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at h4
  exact ⟨hL, p217e_scale_pt C hC α s M x hMdef hs1 hs2 hx1 hL h3 (by linarith)⟩

private lemma p217e_scale_clause4 (C : ℝ) (hC : 1 ≤ C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℝ, ∀ R x : ℝ, T ≤ R → 2 ≤ Real.log x → 0 < x → √x ≤ R →
      0.015 * x = R * (2 * Real.log x ^ C * p217e_scale_kt C x) →
      Real.log x ≤ Real.log R + (C + δ) * Real.log (Real.log R) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : 0 ≤ 8 * (C - 1) := by linarith
  have hD : 0 < 98 + 8 * (C - 1) * Real.log 2 := by
    have := mul_nonneg h8 hl2.le
    linarith
  obtain ⟨T0, hT0, hT0'⟩ := p217e_scale_logbound
    (Real.log 2 - Real.log 0.015 + C * Real.log 2) (98 + 8 * (C - 1) * Real.log 2)
    (8 * (C - 1)) δ hD h8 hδ
  refine ⟨Real.exp (Real.exp T0), fun R x hR hL hx hsq heq => ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le (Real.exp_pos _) hR
  have hlogR : Real.exp T0 ≤ Real.log R := (Real.le_log_iff_exp_le hRpos).2 hR
  have hlogRpos : 0 < Real.log R := lt_of_lt_of_le (Real.exp_pos _) hlogR
  have ht : T0 ≤ Real.log (Real.log R) := (Real.le_log_iff_exp_le hlogRpos).2 hlogR
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Real.log (Real.log R) := ⟨_, rfl⟩
  rw [← htdef] at ht ⊢
  have ht0 : 0 ≤ t := le_trans hT0 ht
  have hxR : x ≤ R ^ 2 := (Real.sqrt_le_iff.1 hsq).2
  have hL2 : Real.log x ≤ 2 * Real.log R :=
    calc Real.log x ≤ Real.log (R ^ 2) := Real.log_le_log hx hxR
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hLpos : 0 < Real.log x := by linarith
  have hlogL : Real.log (Real.log x) ≤ Real.log 2 + t :=
    calc Real.log (Real.log x) ≤ Real.log (2 * Real.log R) := Real.log_le_log hLpos hL2
      _ = Real.log 2 + Real.log (Real.log R) := Real.log_mul (by norm_num) hlogRpos.ne'
      _ = Real.log 2 + t := by rw [htdef]
  have hkt0 : 0 < p217e_scale_kt C x := by
    have := p217e_scale_kt_ge C hC x (by linarith)
    linarith
  have hkt : p217e_scale_kt C x ≤ (98 + 8 * (C - 1) * Real.log 2) + 8 * (C - 1) * t := by
    unfold p217e_scale_kt
    have := mul_le_mul_of_nonneg_left hlogL h8
    linarith
  have hlogkt : Real.log (p217e_scale_kt C x) ≤
      Real.log ((98 + 8 * (C - 1) * Real.log 2) + 8 * (C - 1) * t) :=
    Real.log_le_log hkt0 hkt
  have hLC : 0 < Real.log x ^ C := Real.rpow_pos_of_pos hLpos C
  have hxeq : x = R * (2 * Real.log x ^ C * p217e_scale_kt C x) / 0.015 :=
    eq_div_of_mul_eq (by norm_num) (by linarith)
  have key := congrArg Real.log hxeq
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hRpos.ne' (by positivity),
    Real.log_mul (by positivity) hkt0.ne', Real.log_mul (by norm_num) hLC.ne',
    Real.log_rpow hLpos] at key
  have hCl := mul_le_mul_of_nonneg_left hlogL (show 0 ≤ C by linarith)
  have hfin := hT0' t ht
  nlinarith

private theorem p217e_scale_main (C : ℝ) (hC : 1 ≤ C) (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) (X δ : ℝ)
    (hδ : 0 < δ) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ x : ℝ, X ≤ x ∧ x ^ α * Real.log x ≤ R ∧
      (R : ℝ) * (98 + 8 * (C - 1) * Real.log (Real.log x)) * (2 * Real.log x ^ C) ≤ 0.015 * x ∧
      Real.log x ≤ Real.log R + (C + δ) * Real.log (Real.log R) := by
  obtain ⟨X1, hXX1, hX1, hX1'⟩ := p217e_scale_start C hC α hα₁ X
  obtain ⟨T, hT⟩ := p217e_scale_clause4 C hC δ hδ
  refine ⟨⌈p217e_scale_G C X1⌉₊ + ⌈T⌉₊ + 1, fun R hR => ?_⟩
  have hRc : ((⌈p217e_scale_G C X1⌉₊ + ⌈T⌉₊ + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  push_cast at hRc
  have h1 := Nat.le_ceil (p217e_scale_G C X1)
  have h2 := Nat.le_ceil T
  have n1 : (0 : ℝ) ≤ ⌈p217e_scale_G C X1⌉₊ := Nat.cast_nonneg _
  have n2 : (0 : ℝ) ≤ ⌈T⌉₊ := Nat.cast_nonneg _
  have hRpos : (0 : ℝ) < R := by linarith
  have hGR : p217e_scale_G C X1 ≤ R := by linarith
  have hTR : T ≤ R := by linarith
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℝ, X2 = max X1 ((R : ℝ) ^ 2) := ⟨_, rfl⟩
  have hX12 : X1 ≤ X2 := by rw [hX2]; exact le_max_left _ _
  have hRG : (R : ℝ) ≤ p217e_scale_G C X2 := by
    have h := (hX1' X2 hX12).2.2
    have : (R : ℝ) ≤ √X2 :=
      (Real.le_sqrt' hRpos).2 (by rw [hX2]; exact le_max_right _ _)
    linarith
  have hpos : ∀ x ∈ Set.Icc X1 X2, 2 ≤ Real.log x ∧ 0 < x := fun x hx =>
    ⟨(hX1' x hx.1).1, by linarith [hx.1]⟩
  have hlog : ContinuousOn Real.log (Set.Icc X1 X2) :=
    Real.continuousOn_log.mono (fun x hx => (hpos x hx).2.ne')
  have hloglog : ContinuousOn (fun x => Real.log (Real.log x)) (Set.Icc X1 X2) :=
    hlog.log (fun x hx => by linarith [(hpos x hx).1])
  have hrp : ContinuousOn (fun x => Real.log x ^ C) (Set.Icc X1 X2) :=
    hlog.rpow_const (fun x hx => Or.inl (by linarith [(hpos x hx).1]))
  have hcont : ContinuousOn (p217e_scale_G C) (Set.Icc X1 X2) := by
    have : ContinuousOn (fun x : ℝ => 0.015 * x /
        (2 * Real.log x ^ C * (98 + 8 * (C - 1) * Real.log (Real.log x)))) (Set.Icc X1 X2) :=
      (continuousOn_const.mul continuousOn_id).div
        ((continuousOn_const.mul hrp).mul
          (continuousOn_const.add (continuousOn_const.mul hloglog)))
        (fun x hx => (p217e_scale_den_pos C hC x (hpos x hx).1).ne')
    exact this
  obtain ⟨x, hxI, hGx⟩ := intermediate_value_Icc hX12 hcont ⟨hGR, hRG⟩
  obtain ⟨hL, hGl, hsq⟩ := hX1' x hxI.1
  have hx0 : 0 < x := (hpos x hxI).2
  have hD := p217e_scale_den_pos C hC x hL
  have heq : 0.015 * x = (R : ℝ) * (2 * Real.log x ^ C * p217e_scale_kt C x) := by
    have h := hGx
    unfold p217e_scale_G at h
    exact (div_eq_iff hD.ne').1 h
  refine ⟨x, by linarith [hxI.1], by rw [← hGx]; exact hGl, ?_, ?_⟩
  · unfold p217e_scale_kt at heq
    linarith
  · exact hT R x hTR hL hx0 (by rw [← hGx]; exact hsq) heq

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217e_scale (C : ℝ) (hC : 1 ≤ C) (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) (X δ : ℝ)
    (hδ : 0 < δ) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ x : ℝ, X ≤ x ∧ x ^ α * Real.log x ≤ R ∧
      (R : ℝ) * (98 + 8 * (C - 1) * Real.log (Real.log x)) * (2 * Real.log x ^ C) ≤ 0.015 * x ∧
      Real.log x ≤ Real.log R + (C + δ) * Real.log (Real.log R) :=
  p217e_scale_main C hC α hα₀ hα₁ X δ hδ
