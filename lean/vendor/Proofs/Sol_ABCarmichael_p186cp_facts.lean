/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cp_facts`, Prove2Me theorem 9290df6c-8fd9-5aab-b8f0-1726a6c192a6
  https://prove2.me/theorems/9290df6c-8fd9-5aab-b8f0-1726a6c192a6
Submission 3adce84c-6d8f-42cf-a17b-ac4ec654b057 by vincentmele,
  submitted 2026-12-23 04:50 UTC, accepted 2026-12-23 04:51 UTC.
Statement by vincentmele, published 2026-12-23 04:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 04:51 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cp_facts`;
  13 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private noncomputable def p186_k (e₁ x : ℝ) : ℕ := ⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1

private noncomputable def p186_m (α x : ℝ) : ℕ := ⌈x ^ α * Real.log x⌉₊

private noncomputable def p186_δ (x : ℝ) : ℝ := (Real.log x) ^ (-(1 : ℝ) / 3)

private def p186_Facts (c : ℕ) (a : ℤ) (w M₀ : ℕ) (B₀ α e e₁ C X₀ CL : ℝ) (x : ℝ) : Prop :=
  X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
  B₀ + (w : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
  (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
  4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
  (p186_k e₁ x : ℝ) ≤ Real.log x ∧
  18 * (Real.log x) ^ 3 * w ≤ x ∧
  (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
    Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ (p186_k e₁ x)) ≤ (CL + 1) * x ^ α) ∧
  (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
    10 ^ 4 * C * (Nat.totient w : ℝ) *
      (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * w)) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
  p186_δ x ≤ 1 / 2 ∧ p186_δ x ≤ e / 12 ∧
  4 ≤ x ^ α * Real.log x ∧
  (p186_k e₁ x : ℝ) ≤ p186_δ x * (x ^ α * Real.log x) ∧
  48 * (p186_k e₁ x : ℝ) ≤ x ^ (1 - e₁) ∧ 8 * (x ^ α * Real.log x) ≤ x ^ (1 - e₁) ∧
  Real.log 8 + (CL + 1) * x ^ α ≤ x ^ α * Real.log x / 4 ∧
  Real.log 8 + (CL + 1) * x ^ α ≤ (p186_δ x) ^ 2 * (x ^ α * Real.log x) / 3 ∧
  (1 - α - e / 2) * Real.log x ≤
    Real.log (x ^ (1 - e₁) / 2 / (2 * (x ^ α * Real.log x))) ∧
  Real.log 2 + (CL + 1) * x ^ α ≤ e / 4 * (x ^ α * Real.log x) * Real.log x

private def p186_EngineProp (C₁ X₀ : ℝ) : Prop :=
    ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D : ℝ, X ≤ D →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    3 / 2 * (15 * X / ((1 / 3 : ℝ) ^ 2 * P.card * Real.log X)) * (0.71 : ℝ) ^ k ≤ 1 / 8 →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → (∀ j, qs j ∉ P') →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      Real.log (8 * D) ≤
        ρ * (1 - ρ) * ((P'.card : ℝ) - (1 / 3 : ℝ) * P.card - ((P \ P').card : ℝ)) →
      Nat.gcd L' k₀ = 1 →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        3 / (4 * (Nat.totient L' : ℝ)) ≤ subsetProductProb P' qs ρ L' g

private theorem p186_ev_poly (β : ℝ) (hβ : 0 < β) (j C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ j ≤ x ^ β := by
  have h := (isLittleO_log_rpow_rpow_atTop j hβ).bound
    (show (0 : ℝ) < 1 / (|C| + 1) by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hl : 0 < Real.log x := Real.log_pos hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
  have h1 : C * Real.log x ^ j ≤ |C| * Real.log x ^ j :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hl.le _)
  have h2 : |C| * Real.log x ^ j ≤ |C| * (1 / (|C| + 1) * x ^ β) :=
    mul_le_mul_of_nonneg_left hx (abs_nonneg C)
  have hxb : 0 ≤ x ^ β := Real.rpow_nonneg (by linarith) _
  have h3 : |C| * (1 / (|C| + 1) * x ^ β) ≤ x ^ β := by
    have h4 : |C| / (|C| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc |C| * (1 / (|C| + 1) * x ^ β) = (|C| / (|C| + 1)) * x ^ β := by ring
      _ ≤ 1 * x ^ β := mul_le_mul_of_nonneg_right h4 hxb
      _ = x ^ β := one_mul _
  linarith

private theorem p186_ev_polyN (β : ℝ) (hβ : 0 < β) (n : ℕ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ n ≤ x ^ β := by
  filter_upwards [p186_ev_poly β hβ (n : ℝ) C] with x hx
  rwa [Real.rpow_natCast] at hx

private theorem p186_ev_loglog (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log (Real.log x) ≤ c * Real.log x := by
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).bound hc
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hl
  have hx' : |Real.log (Real.log x)| ≤ c * |Real.log x| := by
    simpa [Real.norm_eq_abs] using hx
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.log x)] at hx'
  exact (le_abs_self _).trans hx'

private theorem p186_ev_logpow (j : ℝ) (hj : 0 < j) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C ≤ (Real.log x) ^ j :=
  ((tendsto_rpow_atTop hj).comp Real.tendsto_log_atTop).eventually_ge_atTop C

private theorem p186_delta_u (lam : ℝ) (hlam : 0 < lam) :
    lam ^ (-(1 : ℝ) / 3) * lam ^ ((1 : ℝ) / 3) = 1 := by
  rw [← Real.rpow_add hlam]
  norm_num

private theorem p186_delta_sq (lam : ℝ) (hlam : 0 < lam) :
    (lam ^ (-(1 : ℝ) / 3)) ^ 2 * lam = lam ^ ((1 : ℝ) / 3) := by
  have h1 : (lam ^ (-(1 : ℝ) / 3)) ^ 2 = lam ^ (-(2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    norm_num
  rw [h1]
  have h2 : lam ^ (-(2 : ℝ) / 3) * lam = lam ^ (-(2 : ℝ) / 3) * lam ^ (1 : ℝ) := by
    rw [Real.rpow_one]
  rw [h2, ← Real.rpow_add hlam]
  norm_num

private theorem p186_log1620 : Real.log 1620 ≤ 11 := by
  have h1 : Real.log 1620 ≤ Real.log (2 ^ 11) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log ((2 : ℝ) ^ 11) = 11 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h2] at h1
  linarith

set_option maxHeartbeats 4000000 in
private theorem p186_facts_ev (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (w M₀ : ℕ) (hw : 1 ≤ w) (hM₀ : 1 ≤ M₀)
    (B₀ α e e₁ C X₀ CL : ℝ) (hB₀ : 1 ≤ B₀)
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (he : 0 < e) (he₁ : 0 < e₁) (he₁e : e₁ ≤ e / 4)
    (he₁8 : e₁ ≤ 1 / 8) (he₁α : α + e₁ < 1 / 2) (hCL : 0 ≤ CL) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, p186_Facts c a w M₀ B₀ α e e₁ C X₀ CL x := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hM1 : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
  have hax := abs_nonneg (a : ℝ)
  have hβ : 0 < 1 / 2 - α - e₁ := by linarith
  have hβ2 : 0 < 1 - e₁ - α := by linarith
  -- elementary eventualities
  have E1 : ∀ᶠ x : ℝ in atTop, X₀ ≤ x := eventually_ge_atTop _
  have E2 : ∀ᶠ x : ℝ in atTop, 3 ≤ x := eventually_ge_atTop _
  have E3 : ∀ᶠ x : ℝ in atTop, 60 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop _
  have E4 : ∀ᶠ x : ℝ in atTop, B₀ + (w : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α :=
    (tendsto_rpow_atTop hα₀).eventually_ge_atTop _
  have E5 : ∀ᶠ x : ℝ in atTop, (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x := by
    filter_upwards [eventually_ge_atTop (((c : ℝ) + |(a : ℝ)| + 1) ^ 2)] with x hx
    exact (Real.le_sqrt' (by positivity)).2 hx
  have E6 : ∀ᶠ x : ℝ in atTop, 4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x := eventually_ge_atTop _
  -- k ≤ log x
  have E7 : ∀ᶠ x : ℝ in atTop, (p186_k e₁ x : ℝ) ≤ Real.log x := by
    filter_upwards [E3] with x hx
    have hnn : 0 ≤ 3 * (Real.log 1620 + e₁ * Real.log x) := by
      have h1 : 0 ≤ Real.log 1620 := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ e₁ * Real.log x := mul_nonneg he₁.le (by linarith)
      linarith
    have h1 := Nat.ceil_lt_add_one hnn
    have h2 := p186_log1620
    have h3 : e₁ * Real.log x ≤ 1 / 8 * Real.log x :=
      mul_le_mul_of_nonneg_right he₁8 (by linarith)
    unfold p186_k
    push_cast
    linarith
  have E8 := p186_ev_polyN 1 one_pos 3 (18 * (w : ℝ))
  have E9 : ∀ᶠ x : ℝ in atTop, 4 * (Real.log x) ^ 2 ≤ x ^ α :=
    p186_ev_polyN α hα₀ 2 4
  have E9' : ∀ᶠ x : ℝ in atTop, 2 * Real.log M₀ ≤ x ^ α :=
    (tendsto_rpow_atTop hα₀).eventually_ge_atTop _
  have E10 := p186_ev_polyN (1 / 2 - α - e₁) hβ 2 (9 * 10 ^ 4 * C * w * (CL + 2))
  have Edelta : Tendsto (fun x : ℝ => (Real.log x) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
      Real.tendsto_log_atTop
    refine this.congr (fun x => ?_)
    show (Real.log x) ^ (-(1 / 3 : ℝ)) = (Real.log x) ^ (-(1 : ℝ) / 3)
    congr 1
    norm_num
  have E11 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (-(1 : ℝ) / 3) < min (1 / 2) (e / 12) :=
    (tendsto_order.1 Edelta).2 _ (lt_min (by norm_num) (by linarith))
  have E12 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ ((1 : ℝ) / 3) ≤ x ^ α := by
    filter_upwards [p186_ev_poly α hα₀ (1 / 3) 1] with x hx
    simpa using hx
  have E13 := p186_ev_poly (1 - e₁) (by linarith) 1 48
  have E14 := p186_ev_poly (1 - e₁ - α) hβ2 1 8
  have E15 : ∀ᶠ x : ℝ in atTop, 4 * (CL + 2) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have E16 := p186_ev_logpow (1 / 3) (by norm_num) (3 * (CL + 4))
  have E17 := p186_ev_loglog (e / 8) (by linarith)
  have E18 : ∀ᶠ x : ℝ in atTop, 16 / e ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have E19 : ∀ᶠ x : ℝ in atTop, 4 * (CL + 2) / e ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [E1, E2, E3, E4, E5, E6, E7, E8, E9, E9', E10, E11, E12, E13, E14, E15, E16,
    E17, E18, E19] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h9' h10 h11 h12 h13 h14 h15 h16 h17
    h18 h19
  have hx0 : 0 < x := by linarith
  have hlam0 : 0 < Real.log x := by linarith
  have hy0 : 0 < x ^ α := Real.rpow_pos_of_pos hx0 _
  have hy3 : 3 ≤ x ^ α := by
    have : (0 : ℝ) ≤ B₀ + (w : ℝ) + M₀ + c + |(a : ℝ)| := by linarith
    linarith
  have hδ0 : 0 < (Real.log x) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hlam0 _
  have hu0 : 0 < (Real.log x) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hlam0 _
  have hδu := p186_delta_u (Real.log x) hlam0
  have hδsq := p186_delta_sq (Real.log x) hlam0
  have hlog8 : Real.log 8 ≤ 3 := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  unfold p186_Facts
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- F8
    have h8' : 18 * (w : ℝ) * (Real.log x) ^ 3 ≤ x := by simpa using h8
    calc 18 * (Real.log x) ^ 3 * (w : ℝ) = 18 * (w : ℝ) * (Real.log x) ^ 3 := by ring
      _ ≤ x := h8'
  · -- F9
    intro L hL1 hL
    have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hY1 : (1 : ℝ) ≤ (c : ℝ) * x + |(a : ℝ)| := by
      have : (1 : ℝ) * 3 ≤ c * x := mul_le_mul hc1 h2 (by norm_num) (by linarith)
      linarith
    have hY0 : 0 < (c : ℝ) * x + |(a : ℝ)| := by linarith
    have hYx : (c : ℝ) * x + |(a : ℝ)| ≤ x ^ 2 := by
      have e1 := mul_le_mul_of_nonneg_left h6 hx0.le
      have e2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ x by linarith) hax
      first | linarith | nlinarith
    have hlogY : Real.log ((c : ℝ) * x + |(a : ℝ)|) ≤ 2 * Real.log x := by
      calc _ ≤ Real.log (x ^ 2) := Real.log_le_log hY0 hYx
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    have hlogY0 : 0 ≤ Real.log ((c : ℝ) * x + |(a : ℝ)|) := Real.log_nonneg hY1
    have hM0ne : (M₀ : ℝ) ≠ 0 := by linarith
    have hLne : (L : ℝ) ≠ 0 := by linarith
    have hYk : ((c : ℝ) * x + |(a : ℝ)|) ^ (p186_k e₁ x) ≠ 0 := (pow_pos hY0 _).ne'
    rw [Real.log_mul (mul_ne_zero hM0ne hLne) hYk, Real.log_mul hM0ne hLne, Real.log_pow]
    have hM0 : Real.log M₀ ≤ x ^ α / 2 := by linarith
    have hkY : (p186_k e₁ x : ℝ) * Real.log ((c : ℝ) * x + |(a : ℝ)|) ≤ x ^ α / 2 := by
      calc _ ≤ Real.log x * (2 * Real.log x) :=
            mul_le_mul h7 hlogY hlogY0 hlam0.le
        _ = 2 * (Real.log x) ^ 2 := by ring
        _ ≤ x ^ α / 2 := by linarith
    linarith
  · -- F10
    intro N hN D hD0 hD
    have hφ : (Nat.totient w : ℝ) ≤ w := by exact_mod_cast Nat.totient_le w
    have hwlog : Real.log (w : ℝ) ≤ w := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < w by linarith)
      linarith
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have hwne : (w : ℝ) ≠ 0 := by linarith
    have h3D : Real.log (3 * D * w) ≤ (CL + 2) * x ^ α := by
      rw [Real.log_mul (mul_ne_zero (by norm_num) hD0.ne') hwne,
        Real.log_mul (by norm_num) hD0.ne']
      have : (w : ℝ) + 3 ≤ x ^ α := by linarith
      linarith
    have hA : 0 ≤ 10 ^ 4 * C * (Nat.totient w : ℝ) * (Real.sqrt x * (Real.log x) ^ 2) := by
      positivity
    have hsq : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
    have hxN : x ^ (1 - e₁) = Real.sqrt x * x ^ α * x ^ (1 / 2 - α - e₁) := by
      rw [hsq, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1; ring
    have hsy : 0 < Real.sqrt x * x ^ α := mul_pos (Real.sqrt_pos.2 hx0) hy0
    calc 10 ^ 4 * C * (Nat.totient w : ℝ) *
          (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * w))
        = (10 ^ 4 * C * (Nat.totient w : ℝ) * (Real.sqrt x * (Real.log x) ^ 2)) *
            Real.log (3 * D * w) := by ring
      _ ≤ (10 ^ 4 * C * (Nat.totient w : ℝ) * (Real.sqrt x * (Real.log x) ^ 2)) *
            ((CL + 2) * x ^ α) := mul_le_mul_of_nonneg_left h3D hA
      _ ≤ (10 ^ 4 * C * (w : ℝ) * (Real.sqrt x * (Real.log x) ^ 2)) *
            ((CL + 2) * x ^ α) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hφ (by positivity)
      _ = (10 ^ 4 * C * (w : ℝ) * (CL + 2) * (Real.log x) ^ 2) * (Real.sqrt x * x ^ α) := by
          ring
      _ ≤ (1 / 9 * x ^ (1 / 2 - α - e₁)) * (Real.sqrt x * x ^ α) :=
          mul_le_mul_of_nonneg_right (by linarith) hsy.le
      _ = (1 / 3 : ℝ) ^ 2 * x ^ (1 - e₁) := by rw [hxN]; ring
      _ ≤ (1 / 3 : ℝ) ^ 2 * N := mul_le_mul_of_nonneg_left hN (by norm_num)
  · exact (lt_of_lt_of_le h11 (min_le_left _ _)).le
  · exact (lt_of_lt_of_le h11 (min_le_right _ _)).le
  · -- 4 ≤ y λ
    calc (4 : ℝ) ≤ 3 * 60 := by norm_num
      _ ≤ x ^ α * Real.log x := mul_le_mul hy3 h3 (by norm_num) hy0.le
  · -- k ≤ δ y λ
    have h1' : 1 ≤ (Real.log x) ^ (-(1 : ℝ) / 3) * x ^ α := by
      calc 1 = (Real.log x) ^ (-(1 : ℝ) / 3) * (Real.log x) ^ ((1 : ℝ) / 3) := hδu.symm
        _ ≤ (Real.log x) ^ (-(1 : ℝ) / 3) * x ^ α :=
          mul_le_mul_of_nonneg_left h12 hδ0.le
    have h2' := mul_le_mul_of_nonneg_right h1' hlam0.le
    unfold p186_δ
    first | linarith | nlinarith
  · -- 48 k ≤ x^(1-e₁)
    have h13' : 48 * Real.log x ≤ x ^ (1 - e₁) := by simpa using h13
    exact le_trans (mul_le_mul_of_nonneg_left h7 (by norm_num)) h13'
  · -- 8 y λ ≤ x^(1-e₁)
    have h1' : 8 * Real.log x ≤ x ^ (1 - e₁ - α) := by simpa using h14
    have : x ^ (1 - e₁) = x ^ α * x ^ (1 - e₁ - α) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [this]
    first | linarith [mul_le_mul_of_nonneg_left h1' hy0.le] | nlinarith [mul_le_mul_of_nonneg_left h1' hy0.le]
  · -- log 8 + (CL+1) y ≤ y λ/4
    first | linarith [mul_le_mul_of_nonneg_left h15 hy0.le] | nlinarith [mul_le_mul_of_nonneg_left h15 hy0.le]
  · -- log 8 + (CL+1) y ≤ δ² y λ / 3
    unfold p186_δ
    have e1 : ((Real.log x) ^ (-(1 : ℝ) / 3)) ^ 2 * (x ^ α * Real.log x) / 3 =
        x ^ α * (Real.log x) ^ ((1 : ℝ) / 3) / 3 := by
      rw [← hδsq]; ring
    rw [e1]
    first | linarith [mul_le_mul_of_nonneg_left h16 hy0.le] | nlinarith [mul_le_mul_of_nonneg_left h16 hy0.le]
  · -- log(...) ≥ ...
    have hyl : 0 < x ^ α * Real.log x := mul_pos hy0 hlam0
    have hA1 : x ^ (1 - e₁) / 2 ≠ 0 := (div_pos (Real.rpow_pos_of_pos hx0 _) two_pos).ne'
    have hA2 : 2 * (x ^ α * Real.log x) ≠ 0 := (mul_pos two_pos hyl).ne'
    have hA3 : x ^ (1 - e₁) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    rw [Real.log_div hA1 hA2, Real.log_div hA3 two_ne_zero, Real.log_mul two_ne_zero hyl.ne',
      Real.log_mul hy0.ne' hlam0.ne', Real.log_rpow hx0, Real.log_rpow hx0]
    have h2e : 2 ≤ e / 8 * Real.log x := by
      have e1 : 16 / e * (e / 8) = 2 := by field_simp; norm_num
      calc 2 = 16 / e * (e / 8) := e1.symm
        _ ≤ Real.log x * (e / 8) := mul_le_mul_of_nonneg_right h18 (by positivity)
        _ = e / 8 * Real.log x := by ring
    first | linarith [mul_nonneg (sub_nonneg.2 he₁e) hlam0.le] | nlinarith [mul_nonneg (sub_nonneg.2 he₁e) hlam0.le]
  · -- log 2 + (CL+1) y ≤ e/4 y λ λ
    have h1' : 4 * (CL + 2) ≤ e * Real.log x := by
      have := mul_le_mul_of_nonneg_left h19 he.le
      calc 4 * (CL + 2) = e * (4 * (CL + 2) / e) := by field_simp
        _ ≤ e * Real.log x := this
    have p1 := mul_le_mul_of_nonneg_left h1' (mul_nonneg hy0.le hlam0.le)
    have p2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log x by linarith)
      (mul_nonneg hy0.le (show (0 : ℝ) ≤ CL + 2 by linarith))
    first | linarith | nlinarith

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cp_facts (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (w M₀ : ℕ) (hw : 1 ≤ w) (hM₀ : 1 ≤ M₀)
    (B₀ α e e₁ C X₀ CL : ℝ) (hB₀ : 1 ≤ B₀)
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (he : 0 < e) (he₁ : 0 < e₁) (he₁e : e₁ ≤ e / 4)
    (he₁8 : e₁ ≤ 1 / 8) (he₁α : α + e₁ < 1 / 2) (hCL : 0 ≤ CL) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, (X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
  B₀ + (w : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
  (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
  4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
  ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log x ∧
  18 * (Real.log x) ^ 3 * w ≤ x ∧
  (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
    Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1))) ≤ (CL + 1) * x ^ α) ∧
  (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
    10 ^ 4 * C * (Nat.totient w : ℝ) *
      (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * w)) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
  ((Real.log x) ^ (-(1 : ℝ) / 3)) ≤ 1 / 2 ∧ ((Real.log x) ^ (-(1 : ℝ) / 3)) ≤ e / 12 ∧
  4 ≤ x ^ α * Real.log x ∧
  ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ ((Real.log x) ^ (-(1 : ℝ) / 3)) * (x ^ α * Real.log x) ∧
  48 * ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ (1 - e₁) ∧ 8 * (x ^ α * Real.log x) ≤ x ^ (1 - e₁) ∧
  Real.log 8 + (CL + 1) * x ^ α ≤ x ^ α * Real.log x / 4 ∧
  Real.log 8 + (CL + 1) * x ^ α ≤ (((Real.log x) ^ (-(1 : ℝ) / 3))) ^ 2 * (x ^ α * Real.log x) / 3 ∧
  (1 - α - e / 2) * Real.log x ≤
    Real.log (x ^ (1 - e₁) / 2 / (2 * (x ^ α * Real.log x))) ∧
  Real.log 2 + (CL + 1) * x ^ α ≤ e / 4 * (x ^ α * Real.log x) * Real.log x) :=
  p186_facts_ev c hc a w M₀ hw hM₀ B₀ α e e₁ C X₀ CL hB₀ hα₀ hα₁ he he₁ he₁e he₁8 he₁α hCL hC
