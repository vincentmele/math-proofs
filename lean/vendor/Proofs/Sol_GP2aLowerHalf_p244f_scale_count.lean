/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244f_scale_count`, Prove2Me theorem ba6d0bab-087b-52b6-ac8f-6fb847eb7b69
  https://prove2.me/theorems/ba6d0bab-087b-52b6-ac8f-6fb847eb7b69
Submission 5d160de8-e412-43a9-8cde-9a628d3fc48e by vincentmele,
  submitted 2026-12-27 13:48 UTC, accepted 2026-12-27 13:55 UTC.
Statement by vincentmele, published 2026-12-27 13:01 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244f_scale_count`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_controllers_prescribed_class
import Theorems.Thm_GP2aLowerHalf_p244f_supply
import Theorems.Thm_GP2aLowerHalf_p244f_ctrl_ev
import Theorems.Thm_GP2aLowerHalf_p244f_numf2
import Theorems.Thm_GP2aLowerHalf_p244d_cheb
import Theorems.Thm_GP2aLowerHalf_lcmUpTo_facts
import Theorems.Thm_ABCarmichaelOmega_p212e_pairs

open Filter GP2aLowerHalf

private theorem p244f_ev_exp' (c b K : ℝ) (hb : 0 < b) :
    ∀ᶠ l : ℝ in atTop, K * l ^ c ≤ Real.exp (b * l) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop c hb).bound (c := 1 / (|K| + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop 0] with l hl hl0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl0.le _), Real.norm_of_nonneg (Real.exp_pos _).le] at hl
  have hK : K ≤ |K| := le_abs_self K
  have hp : 0 ≤ l ^ c := Real.rpow_nonneg hl0.le _
  have h1 : (|K| + 1) * l ^ c ≤ Real.exp (b * l) := by
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ |K| + 1)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  nlinarith [mul_nonneg (abs_nonneg K) hp]

private theorem p244f_ev_rpow' (c c' K : ℝ) (h : c < c') : ∀ᶠ l : ℝ in atTop, K * l ^ c ≤ l ^ c' := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop K, eventually_gt_atTop 0]
    with l hl hl0
  have e : l ^ c' = l ^ (c' - c) * l ^ c := by rw [← Real.rpow_add hl0]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hl0.le _)

set_option maxHeartbeats 1000000 in
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244f_scale_count (hGRH : ABCarmichael.GRHStatement) (θ B : ℝ) (hθ₀ : 1 / 2 < θ) (hθ₁ : θ < 1)
    (hB : 1 < B) (hθB : 1 / 2 < θ * (1 - 1 / B)) (hAP : APStarB θ B) (a a' : ℝ) (ha : B - 1 < a)
    (haa' : a ≤ a') (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ R : ℕ, Real.log Y ^ a ≤ (R : ℝ) → (R : ℝ) ≤ Real.log Y ^ a' →
      Y ^ ((θ * (1 - 1 / B) - ε) * (R : ℝ)) ≤ ((ABCarmichaelOmega.exactOmegaSet 1 1 1 1 1 Y R).ncard : ℝ) := by
  classical
  have hB0 : 0 < B := by linarith
  have hB2 : 2 < B := by
    by_contra hcon
    push Not at hcon
    have h1 : 1 / 2 ≤ 1 / B := by
      rw [div_le_div_iff₀ (by norm_num) hB0]; linarith
    have : θ * (1 - 1 / B) ≤ θ * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hB1' : 0 < 1 / B := by positivity
  set w : ℝ := θ * (1 - 1 / B) with hw
  have hw1 : w < 1 := by
    have : θ * (1 - 1 / B) ≤ θ * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  set ε' : ℝ := min ε (1 / 4) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hε'2 : ε' < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set γ : ℝ := (w - 1 / 2) / 4 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  set c : ℝ := min γ (ε' / 4) with hc
  have hc0 : 0 < c := lt_min hγ0 (by linarith)
  have hcγ : c ≤ γ := min_le_left _ _
  have hcε : c ≤ ε' / 4 := min_le_right _ _
  obtain ⟨Y₁, hY₁⟩ := p244f_supply θ B (by linarith) hθ₁ hB hAP c hc0
  obtain ⟨C₁, X₀, hC₁, H81⟩ := controllers_prescribed_class hGRH
  obtain ⟨Cπ, hCπ, hCheb⟩ := p244d_cheb
  have hlcm := lcmUpTo_facts.2.2 Cπ hCπ hCheb
  set Cm : ℝ := 1 + Cπ with hCm
  have hCm1 : 1 ≤ Cm := by rw [hCm]; linarith
  have ha0 : 0 < a := by linarith
  have haa : 1 < a := by linarith
  have ha'0 : 0 < a' := by linarith
  obtain ⟨Y₂, hY₂⟩ := p244f_ctrl_ev C₁ X₀ γ Cm B a a' hγ0 hCm1 hB2 ha haa'
  set c₅ : ℝ := 25 + a' + Cm with hc₅
  have E : ∀ᶠ l : ℝ in atTop, 1 ≤ l ∧ 2 ≤ l ^ B ∧ 4 / 3 * l ^ a' ≤ Real.exp (ε' / 4 * l) ∧
      (56 / ε') * l ^ (1 : ℝ) ≤ l ^ a ∧ (8 * c₅ / ε') * l ^ B ≤ l ^ (a + 1) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop hB0).eventually_ge_atTop (2 : ℝ),
      p244f_ev_exp' a' (ε' / 4) (4 / 3) (by linarith), p244f_ev_rpow' 1 a (56 / ε') haa,
      p244f_ev_rpow' B (a + 1) (8 * c₅ / ε') (by linarith)] with l h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨Λ, hΛ⟩ := Filter.eventually_atTop.1 E
  refine ⟨max (max Y₁ Y₂) (max (Real.exp Λ) 16), ?_⟩
  intro Y hY R hRlo hRhi
  have hYY₁ : Y₁ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hYY₂ : Y₂ ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hYΛ : Real.exp Λ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
  have hY16 : 16 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  set l : ℝ := Real.log Y with hl
  have hlΛ : Λ ≤ l := (Real.le_log_iff_exp_le hY0).2 hYΛ
  obtain ⟨hl1, hy2, ea, ec, ed⟩ := hΛ l hlΛ
  have hl0 : 0 < l := by linarith
  have hYe : Y = Real.exp l := (Real.exp_log hY0).symm
  have hYpow : ∀ u : ℝ, Y ^ u = Real.exp (u * l) := by
    intro u; rw [Real.rpow_def_of_pos hY0, mul_comm]
  -- the supply
  obtain ⟨h, P, hh1, hhY, hP, hN⟩ := hY₁ Y hYY₁
  have hlB' : l ≤ l ^ B := Real.self_le_rpow_of_one_le hl1 (by linarith)
  set M : ℕ := h * lcmUpTo (l ^ B) with hM
  have hLpos : 0 < lcmUpTo (l ^ B) := Nat.lcmUpto_pos _
  have hM1 : 1 ≤ M := Nat.mul_pos (by omega) hLpos
  have hMR : (M : ℝ) = (h : ℝ) * (lcmUpTo (l ^ B) : ℝ) := by rw [hM]; push_cast; ring
  have hlogM : Real.log (M : ℝ) ≤ Cm * l ^ B := by
    have hh1R : (1 : ℝ) ≤ h := by exact_mod_cast hh1
    have hLR : (1 : ℝ) ≤ lcmUpTo (l ^ B) := by exact_mod_cast hLpos
    rw [hMR, Real.log_mul (by linarith) (by linarith)]
    have h1 : Real.log (h : ℝ) ≤ l := by
      rw [hl]; exact Real.log_le_log (by linarith) hhY
    have h2 := (hlcm (l ^ B) hy2).1.trans (hlcm (l ^ B) hy2).2
    have h3 : Real.log (lcmUpTo (l ^ B) : ℝ) ≤ Cπ * l ^ B := h2
    have : Cm * l ^ B = l ^ B + Cπ * l ^ B := by rw [hCm]; ring
    linarith
  have hMd : ∀ p ∈ P, (p - 1) ∣ M := fun p hp => (hP p hp).2.2.2
  have hPp : ∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y := fun p hp =>
    ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.1⟩
  have hN' : Y ^ (1 / 2 + 3 * γ) ≤ (P.card : ℝ) := by
    refine le_trans ?_ hN
    refine Real.rpow_le_rpow_of_exponent_le hY1.le ?_
    linarith only [hcγ, hγ]
  obtain ⟨hyp, hκ7, hlogD⟩ := hY₂ Y hYY₂ P M R hPp hN' hM1 hMd hlogM hRlo hRhi
  have hyp' := hyp
  set η : ℝ := Y ^ (-γ) with hη
  set κ : ℕ := ctrlKappa Y η P.card with hκ
  have hC3a' : 2 * κ ≤ R := by
    obtain ⟨-, -, -, ⟨h, -, -, -⟩, -⟩ := hyp'
    exact h
  obtain ⟨qs, hinj, hq, P', hP'sub, hqP', hP'card, hLD, hcopP, hcopQ, hcount⟩ := H81 Y (Y ^ (-γ)) P M R hyp
  obtain ⟨⟨hYX, hη0, hη4, hPp', hN1, hM1', hMd'⟩, hC1, hC2, ⟨hC3a, hC3b, hC3c, hC3d⟩, hC4⟩ := hyp'
  have hcount1 := hcount 1 isCoprime_one_left
  -- the arithmetic of Step 7
  have hκle : κ ≤ R := by omega
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ l ^ a := Real.one_le_rpow hl1 (by linarith)
    have h1 : (1 : ℝ) ≤ R := by linarith only [this, hRlo]
    exact_mod_cast h1
  set D : ℝ := ctrlD Y η P.card M with hD
  have hD0 : 0 < D := by
    rw [hD, ctrlD]
    have : (0 : ℝ) < M := by exact_mod_cast hM1
    positivity
  have hRpos : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hε8 : 8 * (κ : ℝ) ≤ ε' * R := by
    have h1 : 56 * l ≤ ε' * l ^ a := by
      have := ec
      rw [Real.rpow_one] at this
      have h2 : 56 / ε' * l ≤ l ^ a := this
      rw [div_mul_eq_mul_div, div_le_iff₀ hε'0] at h2
      linarith
    have h2 : ε' * l ^ a ≤ ε' * R := mul_le_mul_of_nonneg_left hRlo hε'0.le
    linarith
  have hlogA : Real.log (10 * D * ((κ : ℝ) + 1) * Real.sqrt R) ≤ ε' / 8 * R * Real.log Y := by
    have hk0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr (by linarith)
    rw [Real.log_mul (by positivity) hsR.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hD0.ne', Real.log_sqrt (by linarith)]
    have h10 : Real.log 10 ≤ 9 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num); linarith
    have hk1 : Real.log ((κ : ℝ) + 1) ≤ 7 * l := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (κ : ℝ) + 1 by positivity)
      linarith
    have hRl : Real.log (R : ℝ) ≤ a' * l := by
      have h1 : Real.log (R : ℝ) ≤ Real.log (l ^ a') := Real.log_le_log (by linarith) hRhi
      rw [Real.log_rpow hl0] at h1
      have h2 : Real.log l ≤ l := by
        have := Real.log_le_sub_one_of_pos hl0; linarith
      have h3 : a' * Real.log l ≤ a' * l := mul_le_mul_of_nonneg_left h2 ha'0.le
      linarith
    have hlB1 : 1 ≤ l ^ B := Real.one_le_rpow hl1 (by linarith)
    have hlogD' : Real.log D ≤ (Cm + 7) * l ^ B := hlogD
    have h5 : c₅ * l ^ B = 25 * l ^ B + a' * l ^ B + Cm * l ^ B := by rw [hc₅]; ring
    have h6 : a' * l ≤ a' * l ^ B := mul_le_mul_of_nonneg_left hlB' ha'0.le
    have h7 : 7 * l ≤ 7 * l ^ B := by linarith
    have h8 : (Cm + 7) * l ^ B = Cm * l ^ B + 7 * l ^ B := by ring
    have h9 : 0 ≤ a' * l := mul_nonneg ha'0.le hl0.le
    have hmain : Real.log 10 + Real.log D + Real.log ((κ : ℝ) + 1) + 1 / 2 * Real.log (R : ℝ) ≤
        c₅ * l ^ B := by
      linarith only [h10, hlogD', hk1, hRl, h5, h6, h7, h8, h9, hlB1]
    have hRl2 : (ε' / 8) * l ^ (a + 1) ≤ ε' / 8 * R * l := by
      have h1 : l ^ (a + 1) = l ^ a * l := by rw [Real.rpow_add hl0, Real.rpow_one]
      have h2 : l ^ a * l ≤ R * l := mul_le_mul_of_nonneg_right hRlo hl0.le
      rw [h1]
      have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ ε' / 8)
      linarith
    have hed : c₅ * l ^ B ≤ ε' / 8 * l ^ (a + 1) := by
      have h1 : (8 * c₅ / ε') * l ^ B ≤ l ^ (a + 1) := ed
      have h2 : c₅ * l ^ B = ε' / 8 * ((8 * c₅ / ε') * l ^ B) := by field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (by linarith)
    rw [← hl]
    linarith only [hmain, hRl2, hed]
  -- n' ≥ 3N/4
  set n' : ℕ := ctrlNPrime Y η P.card M with hn'
  have hω0 : ctrlOmega0 Y M + 3 * κ ≤ P.card := by
    have : ((3 * κ + ctrlOmega0 Y M : ℕ) : ℝ) ≤ (P.card : ℝ) := by
      push_cast
      have h1 : η * (P.card : ℝ) ≤ 1 / 4 * (P.card : ℝ) := mul_le_mul_of_nonneg_right hη4 (Nat.cast_nonneg _)
      have : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
      linarith only [hC1, h1, this]
    have := (Nat.cast_le (α := ℝ)).1 this
    omega
  have hn'R : (n' : ℝ) = (P.card : ℝ) - ((3 * κ + ctrlOmega0 Y M : ℕ) : ℝ) := by
    have h : n' + (3 * κ + ctrlOmega0 Y M) = P.card := by
      rw [hn']; unfold ctrlNPrime; omega
    have : (n' : ℝ) + ((3 * κ + ctrlOmega0 Y M : ℕ) : ℝ) = P.card := by exact_mod_cast h
    linarith
  have hn'34 : 3 / 4 * (P.card : ℝ) ≤ n' := by
    have h1 : η * (P.card : ℝ) ≤ 1 / 4 * (P.card : ℝ) := mul_le_mul_of_nonneg_right hη4 (Nat.cast_nonneg _)
    rw [hn'R]; push_cast
    linarith only [hC1, h1]
  have hn : Y ^ (w - ε' / 2) * R ≤ n' := by
    have h1 : (R : ℝ) ≤ 3 / 4 * Real.exp (ε' / 4 * l) := by linarith only [hRhi, ea]
    have h2 : Y ^ (w - ε' / 2) * Real.exp (ε' / 4 * l) = Y ^ (w - ε' / 4) := by
      rw [hYpow, hYpow, ← Real.exp_add]; congr 1; ring
    have h3 : Y ^ (w - ε' / 4) ≤ Y ^ (w - c) := Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
    have h4 : 0 < Y ^ (w - ε' / 2) := Real.rpow_pos_of_pos hY0 _
    calc Y ^ (w - ε' / 2) * R ≤ Y ^ (w - ε' / 2) * (3 / 4 * Real.exp (ε' / 4 * l)) :=
          mul_le_mul_of_nonneg_left h1 h4.le
      _ = 3 / 4 * Y ^ (w - ε' / 4) := by rw [← h2]; ring
      _ ≤ 3 / 4 * Y ^ (w - c) := by linarith
      _ ≤ 3 / 4 * (P.card : ℝ) := by linarith [hN]
      _ ≤ n' := hn'34
  have hnum := p244f_numf2 Y w ε' hY1 (by linarith) hw1 hε'0 hε'2 κ R n' D hD0 hκle hR1 hn hε8 hlogA
  -- the count of pairs
  have hP'prime : ∀ p ∈ P', p.Prime := fun p hp => (hPp' p (hP'sub hp)).1
  have hqprime : ∀ j, (qs j).Prime := fun j => (hq j).1
  have hsq : Real.sqrt Y ≤ Y / 4 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hY16]
  have hr : ∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) →
      Real.sqrt Y < r ∧ (r : ℝ) ≤ Y ∧ Int.gcd (((1 : ℕ) : ℤ) * r - 1) ((1 : ℤ) * 1) = 1 ∧
        ((((1 : ℕ) : ℤ) * r - 1) ∣ (ctrlLprime M qs : ℤ)) := by
    intro r hrr
    have hgcd : Int.gcd (((1 : ℕ) : ℤ) * r - 1) ((1 : ℤ) * 1) = 1 := by simp
    rcases hrr with h | ⟨j, hj⟩
    · have hrP := hP'sub h
      refine ⟨(hPp' r hrP).2.1, (hPp' r hrP).2.2, hgcd, ?_⟩
      have h1 : (r - 1) ∣ ctrlLprime M qs := (hcopP r h).2
      have h2 : (((r - 1 : ℕ) : ℤ)) ∣ (ctrlLprime M qs : ℤ) := Int.natCast_dvd_natCast.2 h1
      have h3 : (((r - 1 : ℕ) : ℤ)) = ((1 : ℕ) : ℤ) * r - 1 := by
        rw [Nat.cast_sub (hP'prime r h).one_lt.le]; simp
      rw [← h3]; exact h2
    · subst hj
      refine ⟨by linarith only [(hq j).2.1, hsq, hY16], by linarith only [(hq j).2.2.1, hY0],
        hgcd, ?_⟩
      have h1 : (qs j - 1) ∣ ctrlLprime M qs := (hcopQ j).2
      have h2 : (((qs j - 1 : ℕ) : ℤ)) ∣ (ctrlLprime M qs : ℤ) := Int.natCast_dvd_natCast.2 h1
      have h3 : (((qs j - 1 : ℕ) : ℤ)) = ((1 : ℕ) : ℤ) * qs j - 1 := by
        rw [Nat.cast_sub (hqprime j).one_lt.le]; simp
      rw [← h3]; exact h2
  have hpairs := ABCarmichaelOmega.p212e_pairs 1 1 1 1 1 Y R P' qs hinj (ctrlLprime M qs) 1
    hP'prime hqprime hqP' hr (one_dvd _) (by simp)
  have hcard : ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin κ)).powerset).filter
      (fun BK : Finset ℕ × Finset (Fin κ) =>
        ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod (ctrlLprime M qs)) =
          ((1 : ℤ) : ZMod (ctrlLprime M qs)) ∧ BK.1.card + BK.2.card = R)).card : ℕ) : ℝ) =
      (ctrlPairCount P' qs (ctrlLprime M qs) 1 R : ℝ) := by
    unfold ctrlPairCount
    congr 2
    ext BI
    simp only [Finset.mem_filter]
    tauto
  rw [hcard] at hpairs
  -- assemble
  have hbound : ctrlBound Y η P.card M R = ((n' : ℝ) / R) ^ (R - κ) / (10 * D * ((κ : ℝ) + 1) * Real.sqrt R) := rfl
  have hfin : Y ^ ((w - ε') * (R : ℝ)) ≤ ((ABCarmichaelOmega.exactOmegaSet 1 1 1 1 1 Y R).ncard : ℝ) :=
    le_trans hnum (le_trans (hbound ▸ hcount1) hpairs)
  have hmono : Y ^ ((w - ε) * (R : ℝ)) ≤ Y ^ ((w - ε') * (R : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le hY1.le ?_
    have := mul_le_mul_of_nonneg_right (by linarith : w - ε ≤ w - ε') (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    exact this
  exact le_trans hmono hfin
