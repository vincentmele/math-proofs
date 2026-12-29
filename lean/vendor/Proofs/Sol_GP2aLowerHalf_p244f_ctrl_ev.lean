/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244f_ctrl_ev`, Prove2Me theorem a13c7b4f-5f9a-5a64-b275-666aefdb4d2e
  https://prove2.me/theorems/a13c7b4f-5f9a-5a64-b275-666aefdb4d2e
Submission 025eb026-613d-4e45-9be6-f7ea733ef8d0 by vincentmele,
  submitted 2026-12-27 13:11 UTC, accepted 2026-12-27 13:17 UTC.
Statement by vincentmele, published 2026-12-27 12:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244f_ctrl_ev`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

open Filter

namespace GP2aLowerHalf

private theorem p244f_ev_exp (c b K : ℝ) (hb : 0 < b) :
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

private theorem p244f_ev_rpow (c c' K : ℝ) (h : c < c') : ∀ᶠ l : ℝ in atTop, K * l ^ c ≤ l ^ c' := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop K, eventually_gt_atTop 0]
    with l hl hl0
  have e : l ^ c' = l ^ (c' - c) * l ^ c := by rw [← Real.rpow_add hl0]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hl0.le _)

end GP2aLowerHalf

open GP2aLowerHalf

set_option maxHeartbeats 1000000 in
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244f_ctrl_ev (C₁ X₀ γ Cm B a a' : ℝ) (hγ : 0 < γ) (hCm : 1 ≤ Cm) (hB : 2 < B)
    (ha : B - 1 < a) (haa' : a ≤ a') :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ (P : Finset ℕ) (M R : ℕ),
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) → Y ^ (1 / 2 + 3 * γ) ≤ (P.card : ℝ) →
      1 ≤ M → (∀ p ∈ P, (p - 1) ∣ M) → Real.log (M : ℝ) ≤ Cm * Real.log Y ^ B →
      Real.log Y ^ a ≤ (R : ℝ) → (R : ℝ) ≤ Real.log Y ^ a' →
      CtrlHyp C₁ X₀ Y (Y ^ (-γ)) P M R ∧ (ctrlKappa Y (Y ^ (-γ)) P.card : ℝ) ≤ 7 * Real.log Y ∧
        Real.log (ctrlD Y (Y ^ (-γ)) P.card M) ≤ (Cm + 7) * Real.log Y ^ B := by
  set C₁' : ℝ := max C₁ 1 with hC₁'
  set c₁ : ℝ := 21 + 2 * Cm with hc₁
  set c₂ : ℝ := 10 ^ 4 * C₁' * (Cm + 9) with hc₂
  set c₄ : ℝ := Cm + 2375 + a' with hc₄
  have hC₁'1 : 1 ≤ C₁' := le_max_right _ _
  have hC₁'C : C₁ ≤ C₁' := le_max_left _ _
  have hc₁0 : 0 < c₁ := by rw [hc₁]; linarith
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  have ha0 : 0 < a := by linarith
  have haa : 1 < a := by linarith
  have ha'0 : 0 < a' := by linarith
  have E : ∀ᶠ l : ℝ in atTop, 55 ≤ l ∧ Real.log 4 ≤ γ * l ∧ 2 * Real.log 3 ≤ γ * l ∧
      c₁ * l ^ (B - 1) ≤ Real.exp ((1 / 2 + 2 * γ) * l) ∧
      c₂ * l ^ (B + 2) ≤ Real.exp (γ * l) ∧
      882 * l ^ (3 : ℝ) ≤ Real.exp (1 * l) ∧
      854 * Cm * l ^ (B + 1) ≤ Real.exp (1 * l) ∧
      18 * l ^ (1 : ℝ) ≤ l ^ a ∧
      4 / 3 * l ^ a' ≤ Real.exp ((1 / 2 + 2 * γ) * l) ∧
      (4 * c₁ / 0.135) * l ^ (B - 1 + a') ≤ Real.exp ((1 / 2 + 3 * γ) * l) ∧
      4 / 15 * l ^ (2 * a') ≤ Real.exp ((1 / 2 + γ) * l) ∧
      (4 * c₄ / γ) * l ^ B ≤ l ^ (a + 1) := by
    have t1 : Tendsto (fun l : ℝ => γ * l) atTop atTop := tendsto_id.const_mul_atTop hγ
    filter_upwards [eventually_ge_atTop (55 : ℝ), t1.eventually_ge_atTop (Real.log 4),
      t1.eventually_ge_atTop (2 * Real.log 3),
      p244f_ev_exp (B - 1) (1 / 2 + 2 * γ) c₁ (by linarith),
      p244f_ev_exp (B + 2) γ c₂ hγ, p244f_ev_exp 3 1 882 one_pos,
      p244f_ev_exp (B + 1) 1 (854 * Cm) one_pos,
      p244f_ev_rpow 1 a 18 haa, p244f_ev_exp a' (1 / 2 + 2 * γ) (4 / 3) (by linarith),
      p244f_ev_exp (B - 1 + a') (1 / 2 + 3 * γ) (4 * c₁ / 0.135) (by linarith),
      p244f_ev_exp (2 * a') (1 / 2 + γ) (4 / 15) (by linarith),
      p244f_ev_rpow B (a + 1) (4 * c₄ / γ) (by linarith)]
      with l h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨Λ, hΛ⟩ := Filter.eventually_atTop.1 E
  refine ⟨max (Real.exp Λ) (max X₀ 16), ?_⟩
  intro Y hY P M R hP hN hM1 hMd hlogM hRlo hRhi
  have hYΛ : Real.exp Λ ≤ Y := le_trans (le_max_left _ _) hY
  have hYX : max X₀ 16 ≤ Y := le_trans (le_max_right _ _) hY
  have hY16 : 16 ≤ Y := le_trans (le_max_right _ _) hYX
  have hY0 : 0 < Y := by linarith
  set l : ℝ := Real.log Y with hl
  have hlΛ : Λ ≤ l := (Real.le_log_iff_exp_le hY0).2 hYΛ
  obtain ⟨h55, e1, e11, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hΛ l hlΛ
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hYe : Y = Real.exp l := (Real.exp_log hY0).symm
  have hexp : ∀ u v : ℝ, Real.exp (u * l) * Real.exp (v * l) = Real.exp ((u + v) * l) := by
    intro u v; rw [← Real.exp_add]; ring_nf
  have hYpow : ∀ u : ℝ, Y ^ u = Real.exp (u * l) := by
    intro u; rw [Real.rpow_def_of_pos hY0, mul_comm]
  -- η
  set η : ℝ := Y ^ (-γ) with hη
  have hηe : η = Real.exp (-γ * l) := hYpow _
  have hη0 : 0 < η := by rw [hηe]; exact Real.exp_pos _
  have hη4 : η ≤ 1 / 4 := by
    rw [hηe]
    have : -γ * l ≤ -Real.log 4 := by linarith
    calc Real.exp (-γ * l) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.2 this
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  -- the size of P
  set N : ℝ := (P.card : ℝ) with hNdef
  have hNe : Real.exp ((1 / 2 + 3 * γ) * l) ≤ N := by rw [← hYpow]; exact hN
  have hN1 : 1 ≤ N := by
    refine le_trans ?_ hNe
    exact Real.one_le_exp (by positivity)
  have hNcard : 1 ≤ P.card := by
    have : (1 : ℝ) ≤ (P.card : ℝ) := hN1
    exact_mod_cast this
  have hηN : Real.exp ((1 / 2 + 2 * γ) * l) ≤ η * N := by
    rw [hηe]
    calc Real.exp ((1 / 2 + 2 * γ) * l) = Real.exp (-γ * l) * Real.exp ((1 / 2 + 3 * γ) * l) := by
          rw [hexp]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hNe (Real.exp_pos _).le
  have hη2N : Real.exp ((1 / 2 + γ) * l) ≤ η ^ 2 * N := by
    have : η ^ 2 = Real.exp (-2 * γ * l) := by
      rw [hηe, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]
    calc Real.exp ((1 / 2 + γ) * l) = Real.exp (-2 * γ * l) * Real.exp ((1 / 2 + 3 * γ) * l) := by
          rw [hexp]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hNe (Real.exp_pos _).le
  have hη2Nge1 : 1 ≤ η ^ 2 * N := by
    refine le_trans ?_ hη2N
    exact Real.one_le_exp (by positivity)
  -- K and κ
  have hK : ctrlK Y η P.card ≤ 15 * Y := by
    unfold ctrlK
    have hden : 1 ≤ η ^ 2 * N * l := one_le_mul_of_one_le_of_one_le hη2Nge1 hl1
    have hdpos : 0 < η ^ 2 * (P.card : ℝ) * Real.log Y := by
      have : 0 < η ^ 2 * N * l := by linarith
      exact this
    rw [div_le_iff₀ hdpos]
    have : 15 * Y * 1 ≤ 15 * Y * (η ^ 2 * (P.card : ℝ) * Real.log Y) :=
      mul_le_mul_of_nonneg_left hden (by linarith)
    linarith
  have hKmax : max (ctrlK Y η P.card) 1 ≤ 15 * Y := max_le hK (by linarith)
  have hlog4500 : Real.log 4500 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc (4500 : ℝ) ≤ (2.7182818283 : ℝ) ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) h1.le 9
  have hκ7 : (ctrlKappa Y η P.card : ℝ) ≤ 7 * l := by
    unfold ctrlKappa
    have hpos : 0 < 300 * max (ctrlK Y η P.card) 1 := by positivity
    have h1 : 0 ≤ 6 * Real.log (300 * max (ctrlK Y η P.card) 1) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by have := le_max_right (ctrlK Y η P.card) 1; linarith))
    have h2 := Nat.ceil_lt_add_one h1
    have h3 : Real.log (300 * max (ctrlK Y η P.card) 1) ≤ Real.log (4500 * Y) :=
      Real.log_le_log hpos (by linarith)
    have h4 : Real.log (4500 * Y) = Real.log 4500 + l := by
      rw [Real.log_mul (by norm_num) hY0.ne']
    linarith
  -- ω and the size of s = 3κ + ω
  have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  have hlB : l ^ (B - 1) = l ^ B / l := Real.rpow_sub_one hl0.ne' B
  have hlBpos : 0 < l ^ B := Real.rpow_pos_of_pos hl0 B
  have hlB1 : 1 ≤ l ^ B := Real.one_le_rpow hl1 (by linarith)
  have hT1 : l ≤ l ^ (B - 1) := Real.self_le_rpow_of_one_le hl1 (by linarith)
  have hlB' : l ≤ l ^ B := Real.self_le_rpow_of_one_le hl1 (by linarith)
  have hω : (ctrlOmega0 Y M : ℝ) ≤ 2 * Cm * l ^ (B - 1) := by
    unfold ctrlOmega0
    rw [← hl]
    have h1 : ((⌊2 * Real.log (M : ℝ) / l⌋₊ : ℕ) : ℝ) ≤ 2 * Real.log (M : ℝ) / l :=
      Nat.floor_le (div_nonneg (by linarith) hl0.le)
    have h2 : 2 * Real.log (M : ℝ) / l ≤ 2 * (Cm * l ^ B) / l :=
      div_le_div_of_nonneg_right (by linarith) hl0.le
    have h3 : 2 * (Cm * l ^ B) / l = 2 * Cm * l ^ (B - 1) := by rw [hlB]; ring
    linarith
  have hsc : 3 * (ctrlKappa Y η P.card : ℝ) + (ctrlOmega0 Y M : ℝ) ≤ c₁ * l ^ (B - 1) := by
    have : c₁ * l ^ (B - 1) = 21 * l ^ (B - 1) + 2 * Cm * l ^ (B - 1) := by rw [hc₁]; ring
    linarith
  have hC1 : 3 * (ctrlKappa Y η P.card : ℝ) + (ctrlOmega0 Y M : ℝ) ≤ η * N := by
    have := le_trans e2 hηN
    linarith
  have hsN : 3 * ctrlKappa Y η P.card + ctrlOmega0 Y M ≤ P.card := by
    have h1 : η * N ≤ 1 / 4 * N := mul_le_mul_of_nonneg_right hη4 (by linarith)
    have : ((3 * ctrlKappa Y η P.card + ctrlOmega0 Y M : ℕ) : ℝ) ≤ N := by
      push_cast; linarith only [hC1, h1, hN1]
    have h' : ((3 * ctrlKappa Y η P.card + ctrlOmega0 Y M : ℕ) : ℝ) ≤ (P.card : ℝ) := this
    exact_mod_cast h'
  -- D
  set D : ℝ := ctrlD Y η P.card M with hD
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hlogD : Real.log D ≤ (Cm + 7) * l ^ B := by
    have h1 : Real.log D = Real.log (M : ℝ) + (ctrlKappa Y η P.card : ℝ) * l := by
      rw [hD, ctrlD, Real.log_mul hMpos.ne' (pow_pos hY0 _).ne', Real.log_pow]
    have h2 : (ctrlKappa Y η P.card : ℝ) * l ≤ 7 * l ^ B := by
      have h3 : l * l ≤ l ^ B := by
        have : l ^ (2 : ℝ) ≤ l ^ B := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
        rwa [Real.rpow_two, sq] at this
      calc (ctrlKappa Y η P.card : ℝ) * l ≤ (7 * l) * l :=
            mul_le_mul_of_nonneg_right hκ7 hl0.le
        _ = 7 * (l * l) := by ring
        _ ≤ 7 * l ^ B := by linarith
    have : (Cm + 7) * l ^ B = Cm * l ^ B + 7 * l ^ B := by ring
    linarith
  have hD1 : 1 ≤ D := by
    rw [hD, ctrlD]
    have h1 : (1 : ℝ) ≤ Y ^ ctrlKappa Y η P.card := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (M : ℝ) * Y ^ ctrlKappa Y η P.card := mul_le_mul h2 h1 zero_le_one hMpos.le
  have hD0 : 0 < D := by linarith
  have hlog3D : Real.log (3 * D) ≤ (Cm + 9) * l ^ B := by
    rw [Real.log_mul (by norm_num) hD0.ne']
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have : (Cm + 9) * l ^ B = Cm * l ^ B + 7 * l ^ B + 2 * l ^ B := by ring
    linarith
  have hlog3D0 : 0 ≤ Real.log (3 * D) := Real.log_nonneg (by linarith)
  -- n'
  set n' : ℕ := ctrlNPrime Y η P.card M with hn'
  have hn'add : n' + (3 * ctrlKappa Y η P.card + ctrlOmega0 Y M) = P.card := by
    rw [hn']; unfold ctrlNPrime; omega
  have hn'R : (n' : ℝ) = N - (3 * (ctrlKappa Y η P.card : ℝ) + (ctrlOmega0 Y M : ℝ)) := by
    have : (n' : ℝ) + ((3 * ctrlKappa Y η P.card + ctrlOmega0 Y M : ℕ) : ℝ) = P.card := by
      exact_mod_cast hn'add
    push_cast at this; linarith
  have hn'34 : 3 / 4 * N ≤ n' := by
    have h1 : η * N ≤ 1 / 4 * N := mul_le_mul_of_nonneg_right hη4 (by linarith)
    linarith
  -- the powers
  have hRge : 18 * l ≤ (R : ℝ) := by
    have h6 := e6
    rw [Real.rpow_one] at h6
    linarith only [h6, hRlo]
  have hRpos : (1 : ℝ) ≤ R := by linarith only [hRge, hl1]
  have hsq : Real.sqrt Y = Real.exp (1 / 2 * l) := by rw [Real.sqrt_eq_rpow, hYpow]
  have hlpow2 : l ^ 2 * l ^ B = l ^ (B + 2) := by
    rw [Real.rpow_add hl0, ← Real.rpow_two, mul_comm]
  have hlpow3 : l ^ (3 : ℝ) = l ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨?_, hκ7, hlogD⟩
  unfold CtrlHyp
  refine ⟨⟨hYX, hη0, hη4, hP, hNcard, hM1, hMd⟩, hC1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- (C2a)
    have hA : 10 ^ 4 * C₁ * Real.sqrt Y * l ^ 2 ≤ 10 ^ 4 * C₁' * Real.sqrt Y * l ^ 2 := by
      have : 0 ≤ Real.sqrt Y * l ^ 2 := by positivity
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁'C (by norm_num : (0 : ℝ) ≤ 10 ^ 4)) this
      linarith
    have hA0 : 0 ≤ 10 ^ 4 * C₁' * Real.sqrt Y * l ^ 2 := by positivity
    have h1 : 10 ^ 4 * C₁ * Real.sqrt Y * l ^ 2 * Real.log (3 * D) ≤
        10 ^ 4 * C₁' * Real.sqrt Y * l ^ 2 * ((Cm + 9) * l ^ B) :=
      mul_le_mul hA hlog3D hlog3D0 hA0
    have h2 : 10 ^ 4 * C₁' * Real.sqrt Y * l ^ 2 * ((Cm + 9) * l ^ B) =
        Real.exp (1 / 2 * l) * (c₂ * l ^ (B + 2)) := by
      rw [hsq, hc₂, ← hlpow2]; ring
    have h3 : Real.exp (1 / 2 * l) * (c₂ * l ^ (B + 2)) ≤ Real.exp (1 / 2 * l) * Real.exp (γ * l) :=
      mul_le_mul_of_nonneg_left e3 (Real.exp_pos _).le
    rw [hexp] at h3
    have h4 := le_trans h3 hη2N
    show 10 ^ 4 * C₁ * Real.sqrt Y * Real.log Y ^ 2 * Real.log (3 * D) ≤ η ^ 2 * (P.card : ℝ)
    rw [← hl]
    linarith
  · -- (C2b)
    have h1 : 18 * (ctrlKappa Y η P.card : ℝ) ^ 2 * l ≤ 882 * l ^ 3 := by
      have h2 : (ctrlKappa Y η P.card : ℝ) ^ 2 ≤ (7 * l) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hκ7 2
      calc 18 * (ctrlKappa Y η P.card : ℝ) ^ 2 * l ≤ 18 * (7 * l) ^ 2 * l := by gcongr
        _ = 882 * l ^ 3 := by ring
    have h5 := e4
    rw [hlpow3, one_mul, ← hYe] at h5
    show 18 * (ctrlKappa Y η P.card : ℝ) ^ 2 * Real.log Y ≤ Y
    rw [← hl]
    linarith
  · -- (C2c)
    have h1 : 61 * (ctrlKappa Y η P.card : ℝ) * (ctrlOmega0 Y M : ℝ) * l ≤ 854 * Cm * l ^ (B + 1) := by
      have hω0 : (0 : ℝ) ≤ ctrlOmega0 Y M := Nat.cast_nonneg _
      have h2 : (ctrlKappa Y η P.card : ℝ) * (ctrlOmega0 Y M : ℝ) ≤ (7 * l) * (2 * Cm * l ^ (B - 1)) :=
        mul_le_mul hκ7 hω (by positivity) (by positivity)
      have h3 : l * l ^ (B - 1) = l ^ B := by
        rw [hlB]; field_simp
      have h4 : l ^ (B + 1) = l * l ^ B := by rw [Real.rpow_add hl0, Real.rpow_one, mul_comm]
      calc 61 * (ctrlKappa Y η P.card : ℝ) * (ctrlOmega0 Y M : ℝ) * l
          = 61 * ((ctrlKappa Y η P.card : ℝ) * (ctrlOmega0 Y M : ℝ)) * l := by ring
        _ ≤ 61 * ((7 * l) * (2 * Cm * l ^ (B - 1))) * l := by gcongr
        _ = 854 * Cm * (l * (l * l ^ (B - 1))) := by ring
        _ = 854 * Cm * l ^ (B + 1) := by rw [h3, h4]
    have h5 := e5
    rw [one_mul, ← hYe] at h5
    show 61 * (ctrlKappa Y η P.card : ℝ) * (ctrlOmega0 Y M : ℝ) * Real.log Y ≤ Y
    rw [← hl]
    linarith
  · -- (C3a)
    have h1 : 2 * (ctrlKappa Y η P.card : ℝ) ≤ R := by linarith only [hRge, hκ7, hl0]
    exact_mod_cast h1
  · -- (C3b)
    have h1 : (R : ℝ) ≤ 3 / 4 * Real.exp ((1 / 2 + 2 * γ) * l) := by linarith
    have h2 : 3 / 4 * (η * N) ≤ η * n' := by
      have := mul_le_mul_of_nonneg_left hn'34 hη0.le
      linarith
    show (R : ℝ) ≤ η * (n' : ℝ)
    linarith
  · -- (C3c)
    have h1 : 4 * (3 * (ctrlKappa Y η P.card : ℝ) + (ctrlOmega0 Y M : ℝ)) * R ≤
        4 * c₁ * l ^ (B - 1 + a') := by
      have h2 : (3 * (ctrlKappa Y η P.card : ℝ) + (ctrlOmega0 Y M : ℝ)) * R ≤
          (c₁ * l ^ (B - 1)) * l ^ a' :=
        mul_le_mul hsc hRhi (by positivity) (by positivity)
      have h3 : l ^ (B - 1 + a') = l ^ (B - 1) * l ^ a' := Real.rpow_add hl0 _ _
      rw [h3]; linarith
    have h5 : (4 * c₁ / 0.135) * l ^ (B - 1 + a') ≤ Real.exp ((1 / 2 + 3 * γ) * l) := e8
    have h6 : 4 * c₁ * l ^ (B - 1 + a') ≤ 0.135 * Real.exp ((1 / 2 + 3 * γ) * l) := by
      have : 4 * c₁ * l ^ (B - 1 + a') = 0.135 * ((4 * c₁ / 0.135) * l ^ (B - 1 + a')) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h5 (by norm_num)
    show 4 * (3 * (ctrlKappa Y η P.card : ℝ) + (ctrlOmega0 Y M : ℝ)) * R ≤ 0.18 * (n' : ℝ)
    linarith
  · -- (C3d)
    have h1 : (R : ℝ) ^ 2 ≤ l ^ (2 * a') := by
      have : (R : ℝ) ^ 2 ≤ (l ^ a') ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRhi 2
      rw [← Real.rpow_natCast (l ^ a') 2, ← Real.rpow_mul hl0.le] at this
      rw [show (2 * a') = a' * ((2 : ℕ) : ℝ) by push_cast; ring]
      exact this
    have h2 : l ^ (2 * a') ≤ 15 / 4 * Real.exp ((1 / 2 + γ) * l) := by linarith [e9]
    have h3 : 15 / 4 * (η ^ 2 * N) ≤ 5 * η ^ 2 * n' := by
      have := mul_le_mul_of_nonneg_left hn'34 (sq_nonneg η)
      linarith only [this]
    show (R : ℝ) ^ 2 ≤ 5 * η ^ 2 * (n' : ℝ)
    linarith
  · -- (C4)
    have hexp2 : Real.exp 2 < 7.4 := by
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc Real.exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        _ < 7.4 := by norm_num
    have hk0 : (0 : ℝ) ≤ ctrlKappa Y η P.card := Nat.cast_nonneg _
    have hA1 : Real.log (40 * Real.exp 2 * ((ctrlKappa Y η P.card : ℝ) + 1)) ≤ 2368 * l := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < 40 * Real.exp 2 * ((ctrlKappa Y η P.card : ℝ) + 1) by positivity)
      have h2 : 40 * Real.exp 2 * ((ctrlKappa Y η P.card : ℝ) + 1) ≤ 296 * (7 * l + 1) := by
        have h3 : 40 * Real.exp 2 ≤ 296 := by linarith
        calc 40 * Real.exp 2 * ((ctrlKappa Y η P.card : ℝ) + 1) ≤ 296 * ((ctrlKappa Y η P.card : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right h3 (by linarith)
          _ ≤ 296 * (7 * l + 1) := by linarith
      linarith
    have hRl : Real.log (R : ℝ) ≤ a' * l := by
      have h1 : Real.log (R : ℝ) ≤ Real.log (l ^ a') := Real.log_le_log (by linarith only [hRpos]) hRhi
      rw [Real.log_rpow hl0] at h1
      have h2 : Real.log l ≤ l := by
        have := Real.log_le_sub_one_of_pos hl0; linarith
      have h3 : a' * Real.log l ≤ a' * l := mul_le_mul_of_nonneg_left h2 ha'0.le
      linarith
    have hL : Real.log (40 * Real.exp 2 * ((ctrlKappa Y η P.card : ℝ) + 1)) + Real.log D +
        1 / 2 * Real.log (R : ℝ) ≤ c₄ * l ^ B := by
      have h1 : (2368 + a') * l ≤ (2368 + a') * l ^ B := mul_le_mul_of_nonneg_left hlB' (by linarith)
      have h2 : c₄ * l ^ B = Cm * l ^ B + 2375 * l ^ B + a' * l ^ B := by rw [hc₄]; ring
      have h3 : a' * l ≤ a' * l ^ B := mul_le_mul_of_nonneg_left hlB' ha'0.le
      have h4 : 2368 * l ≤ 2368 * l ^ B := mul_le_mul_of_nonneg_left hlB' (by norm_num)
      have h5 : (Cm + 7) * l ^ B = Cm * l ^ B + 7 * l ^ B := by ring
      have h6 : 0 ≤ a' * l := mul_nonneg ha'0.le hl0.le
      linarith only [hA1, hlogD, hRl, h1, h2, h3, h4, h5, h6]
    have hlogη : Real.log (1 / η) = γ * l := by
      rw [one_div, Real.log_inv, hηe, Real.log_exp]; ring
    have hRk : 2 * (ctrlKappa Y η P.card : ℝ) + 4 ≤ R := by linarith only [hRge, hκ7, hl1]
    have hq : R / 2 ≤ 3 / 4 * (R : ℝ) - (ctrlKappa Y η P.card : ℝ) / 2 - 1 := by linarith only [hRk]
    have hq2 : γ * l / 2 ≤ Real.log (1 / η) - Real.log 3 := by rw [hlogη]; linarith
    have hl3 : 0 < γ * l / 2 := by positivity
    have hR2 : γ * l ^ (a + 1) / 4 ≤ (R / 2) * (γ * l / 2) := by
      have h1 : l ^ (a + 1) = l ^ a * l := by rw [Real.rpow_add hl0, Real.rpow_one]
      have h2 : l ^ a * l ≤ R * l := mul_le_mul_of_nonneg_right hRlo hl0.le
      have : γ * (R * l) / 4 = (R / 2) * (γ * l / 2) := by ring
      have h3 : γ * (l ^ a * l) ≤ γ * (R * l) := mul_le_mul_of_nonneg_left h2 hγ.le
      rw [h1]; linarith
    have hfin : c₄ * l ^ B ≤ γ * l ^ (a + 1) / 4 := by
      have h1 : (4 * c₄ / γ) * l ^ B ≤ l ^ (a + 1) := e10
      have h2 : c₄ * l ^ B = γ / 4 * ((4 * c₄ / γ) * l ^ B) := by field_simp
      rw [h2]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ γ / 4)
      linarith
    have hprod : (R / 2) * (γ * l / 2) ≤
        (3 / 4 * (R : ℝ) - (ctrlKappa Y η P.card : ℝ) / 2 - 1) * (Real.log (1 / η) - Real.log 3) :=
      mul_le_mul hq hq2 hl3.le (by linarith only [hq, hRpos])
    show Real.log (40 * Real.exp 2 * ((ctrlKappa Y η P.card : ℝ) + 1)) + Real.log D +
        1 / 2 * Real.log (R : ℝ) ≤
      (3 / 4 * (R : ℝ) - (ctrlKappa Y η P.card : ℝ) / 2 - 1) * (Real.log (1 / η) - Real.log 3)
    linarith only [hL, hfin, hR2, hprod]
