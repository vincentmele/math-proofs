/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.powersmooth_count`, Prove2Me theorem fda95fc2-f6ca-5035-8896-7da031a2b020
  https://prove2.me/theorems/fda95fc2-f6ca-5035-8896-7da031a2b020
Submission c01262ce-3189-41ea-9630-cc8e7dd693cb by vincentmele,
  submitted 2026-12-27 13:37 UTC, accepted 2026-12-27 13:41 UTC.
Statement by vincentmele, published 2026-12-27 02:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:41 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_powersmooth_count`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244j_upper_induction
import Theorems.Thm_GP2aLowerHalf_p244j_lower_induction

namespace GP2aLowerHalf

open Real

/-- `Ψ*(x, y) ≤ Ψ(x, y)` (every prime factor divides the largest prime-power divisor). -/
private theorem p244jpc_PsiStar_le_PsiSmooth (x y : ℝ) : PsiStar x y ≤ PsiSmooth x y := by
  unfold PsiStar PsiSmooth
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, fun p hp => ?_⟩
  have hpn : p ∈ n.primeFactors := hp
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn.1).1; omega
  have hfac : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  have h1 : p ≤ p ^ n.factorization p := Nat.le_self_pow hfac.ne' p
  have h2 : p ^ n.factorization p ≤ n.primeFactors.sup (fun p => p ^ n.factorization p) :=
    Finset.le_sup (f := fun p => p ^ n.factorization p) hpn
  have h3 : p ≤ primePowerPart n := by
    unfold primePowerPart
    exact (h1.trans h2).trans (le_max_right _ _)
  exact (Nat.cast_le.2 h3).trans hn.2

/-- `(log x)^{1+ε} ≤ y` gives `log x ≤ y^{1/(1+ε)}`. -/
private lemma p244jpc_logx_le (x y ε : ℝ) (hε : 0 < ε) (hx : 1 ≤ x) (hxy : Real.log x ^ (1 + ε) ≤ y) :
    Real.log x ≤ y ^ (1 / (1 + ε)) := by
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hl0 _) hxy (by positivity : (0 : ℝ) ≤ 1 / (1 + ε))
  rw [← Real.rpow_mul hl0, show (1 + ε) * (1 / (1 + ε)) = 1 by field_simp, Real.rpow_one] at h1
  exact h1

/-- For `0 < ρ < θ₀ < 1` and large `y`: `3 y^ρ / log 2 + 3 ≤ π(y^{θ₀})`. -/
private lemma p244jpc_pi_large (ρ θ₀ : ℝ) (hρ : 0 < ρ) (hρθ : ρ < θ₀) (hθ1 : θ₀ < 1) :
    ∃ y₁ : ℝ, ∀ y : ℝ, y₁ ≤ y →
      3 * y ^ ρ / Real.log 2 + 3 ≤ (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ) := by
  have hθ0 : 0 < θ₀ := by linarith
  set κ : ℝ := (θ₀ - ρ) / θ₀ with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) hθ0
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hθ0]; linarith
  refine ⟨Real.exp ((28 / κ ^ 2 + 2) / θ₀), fun y hy => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  set A : ℝ := θ₀ * Real.log y with hA
  have hAge : 28 / κ ^ 2 + 2 ≤ A := by
    have : (28 / κ ^ 2 + 2) / θ₀ ≤ Real.log y := by
      rw [← Real.exp_le_exp, Real.exp_log hy0]; exact hy
    rw [div_le_iff₀ hθ0] at this; rw [hA]; linarith
  have h28 : 0 ≤ 28 / κ ^ 2 := by positivity
  have hA2 : 2 ≤ A := by linarith
  have hκA : 28 ≤ κ ^ 2 * A := by
    have : 28 / κ ^ 2 ≤ A := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hYθ : y ^ θ₀ = Real.exp A := by rw [Real.rpow_def_of_pos hy0, hA, mul_comm]
  have hYρ : y ^ ρ = Real.exp (A * (1 - κ)) := by
    rw [Real.rpow_def_of_pos hy0, hA, hκ]; congr 1; field_simp; ring
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hl2 : 0 < Real.log 2 := by linarith
  -- e^{κA} ≥ 14 A
  have heκ : 14 * A ≤ Real.exp (κ * A) := by
    have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ κ * A)
    have : 14 * A ≤ (κ * A) ^ 2 / 2 := by nlinarith
    nlinarith
  have hsplit : Real.exp A = Real.exp (κ * A) * Real.exp (A * (1 - κ)) := by
    rw [← Real.exp_add]; ring_nf
  have hE1 : 1 ≤ Real.exp (A * (1 - κ)) := Real.one_le_exp (by nlinarith)
  -- π(e^A) ≥ ((e^A − 1) log 2 − log(e^A + 2)) / A
  have heA : 1 < Real.exp A := Real.one_lt_exp_iff.2 (by linarith)
  have hpi := Chebyshev.pi_ge' heA
  rw [Real.log_exp] at hpi
  have hlog2 : Real.log (Real.exp A + 2) ≤ A + 1 := by
    have h1 : Real.exp A + 2 ≤ Real.exp (A + 1) := by
      rw [Real.exp_add]
      have : Real.exp 1 ≥ 27 / 10 := by linarith [Real.exp_one_gt_d9]
      have : Real.exp A ≥ 2 := by linarith [Real.add_one_le_exp A]
      nlinarith
    calc Real.log (Real.exp A + 2) ≤ Real.log (Real.exp (A + 1)) :=
          Real.log_le_log (by positivity) h1
      _ = A + 1 := Real.log_exp _
  rw [hYθ, hYρ]
  refine le_trans ?_ hpi
  rw [le_div_iff₀ (by linarith)]
  set E := Real.exp (A * (1 - κ)) with hE
  have hexpA : Real.exp A ≥ 14 * A * E := by rw [hsplit]; nlinarith
  have h3 : 3 * E / Real.log 2 ≤ 435 / 100 * E := by
    rw [div_le_iff₀ hl2]; nlinarith
  have hAE : A ≤ A * E := by nlinarith
  have heA1 : 0 ≤ Real.exp A - 1 := by linarith
  have hl2c : (69 / 100 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9; norm_num at h; linarith
  have h4 : (14 * A * E - 1) * (69 / 100) ≤ (Real.exp A - 1) * Real.log 2 :=
    mul_le_mul (by linarith) hl2c (by norm_num) heA1
  have h5 : (3 * E / Real.log 2 + 3) * A ≤ (435 / 100 * E + 3) * A :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

/-- The lower bound in the final form. -/
private lemma p244jpc_lowconv (δ δ' B u x : ℝ) (hδ : 0 < δ) (hδ'2 : δ' ≤ δ / 2) (hu1 : 1 ≤ u)
    (hδB : 2 * (B + 3) ≤ δ * Real.log u) (hx : 0 ≤ x) :
    x * Real.exp (-((1 + δ) * u * Real.log u)) ≤
      x * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * u * Real.log u + B * u)) := by
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hulogu : 0 ≤ u * Real.log u := mul_nonneg (by linarith) hlogu0
  have key : (1 + δ') * u * Real.log u + B * u + 2 + Real.log 2 ≤ (1 + δ) * u * Real.log u := by
    have h1 : (δ / 2) * (u * Real.log u) ≤ (δ - δ') * (u * Real.log u) :=
      mul_le_mul_of_nonneg_right (by linarith) hulogu
    have h2 : B * u + 3 * u ≤ (δ / 2) * (u * Real.log u) := by nlinarith
    have h3 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hexp : Real.exp (-((1 + δ) * u * Real.log u)) ≤
      Real.exp (-2) / 2 * Real.exp (-((1 + δ') * u * Real.log u + B * u)) := by
    rw [show Real.exp (-2) / 2 = Real.exp (-2 - Real.log 2) by
      rw [Real.exp_sub, Real.exp_log (by norm_num)], ← Real.exp_add]
    apply Real.exp_le_exp.2; linarith
  calc x * Real.exp (-((1 + δ) * u * Real.log u))
      ≤ x * (Real.exp (-2) / 2 * Real.exp (-((1 + δ') * u * Real.log u + B * u))) :=
        mul_le_mul_of_nonneg_left hexp hx
    _ = _ := by ring

/-- The upper bound in the final form. -/
private lemma p244jpc_upconv (δ u₀ u x : ℝ) (hδ : 0 < δ) (hu₀ : 1 ≤ u₀) (hu_u₀ : u₀ ≤ u)
    (hδu : u₀ ≤ δ * u) (hx : 0 ≤ x) :
    x * Real.exp (u₀ * Real.log u₀) * Real.exp (-(u * Real.log u)) ≤
      x * Real.exp (-((1 - δ) * u * Real.log u)) := by
  have hu₀0 : 0 < u₀ := by linarith
  have hlu : Real.log u₀ ≤ Real.log u := Real.log_le_log hu₀0 hu_u₀
  have hlogu0 : 0 ≤ Real.log u := le_trans (Real.log_nonneg hu₀) hlu
  have key : u₀ * Real.log u₀ ≤ δ * u * Real.log u := by
    calc u₀ * Real.log u₀ ≤ u₀ * Real.log u := mul_le_mul_of_nonneg_left hlu hu₀0.le
      _ ≤ δ * u * Real.log u := mul_le_mul_of_nonneg_right hδu hlogu0
  have hexp : Real.exp (u₀ * Real.log u₀) * Real.exp (-(u * Real.log u)) ≤
      Real.exp (-((1 - δ) * u * Real.log u)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
  calc x * Real.exp (u₀ * Real.log u₀) * Real.exp (-(u * Real.log u))
      = x * (Real.exp (u₀ * Real.log u₀) * Real.exp (-(u * Real.log u))) := by ring
    _ ≤ x * Real.exp (-((1 - δ) * u * Real.log u)) := mul_le_mul_of_nonneg_left hexp hx

/-- The prime-counting hypothesis of the lower induction, from `log x ≤ y^ρ`. -/
private lemma p244jpc_picond (x y ρ θ₀ : ℝ) (hlx : Real.log x ≤ y ^ ρ)
    (hπ : 3 * y ^ ρ / Real.log 2 + 3 ≤ (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ)) :
    3 * (Real.log x / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ) := by
  refine le_trans ?_ hπ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : Real.log x / Real.log 2 ≤ y ^ ρ / Real.log 2 := div_le_div_of_nonneg_right hlx hl2.le
  have h2 : 3 * (y ^ ρ / Real.log 2) = 3 * y ^ ρ / Real.log 2 := by ring
  linarith

private lemma p244jpc_main (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ x y : ℝ, M ≤ x → M ≤ y → M ≤ Real.log x / Real.log y → Real.log x ^ (1 + ε) ≤ y →
      x * Real.exp (-((1 + δ) * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y))) ≤
          (PsiStar x y : ℝ) ∧
        PsiStar x y ≤ PsiSmooth x y ∧
        (PsiSmooth x y : ℝ) ≤
          x * Real.exp (-((1 - δ) * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y))) := by
  have hρ0 : 0 < 1 / (1 + ε) := by positivity
  have hρ1 : 1 / (1 + ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hθ0 : 0 < (1 + 1 / (1 + ε)) / 2 := by positivity
  have hθ1 : (1 + 1 / (1 + ε)) / 2 < 1 := by linarith
  have hρθ : 1 / (1 + ε) < (1 + 1 / (1 + ε)) / 2 := by linarith
  have hδ'0 : 0 < min (δ / 2) 1 := lt_min (by linarith) one_pos
  have hδ'1 : min (δ / 2) 1 ≤ 1 := min_le_right _ _
  have hδ'2 : min (δ / 2) 1 ≤ δ / 2 := min_le_left _ _
  obtain ⟨u₀, yU, hu₀, hU⟩ := p244j_upper_induction (1 / (1 + ε)) hρ0 hρ1
  obtain ⟨B, yL, hB, hL⟩ := p244j_lower_induction ((1 + 1 / (1 + ε)) / 2) (min (δ / 2) 1)
    hθ0 hθ1 hδ'0 hδ'1
  obtain ⟨y₁, hπ⟩ := p244jpc_pi_large (1 / (1 + ε)) ((1 + 1 / (1 + ε)) / 2) hρ0 hρθ hθ1
  refine ⟨max (max (max yU yL) (max y₁ (Real.exp 1)))
    (max (max u₀ (u₀ / δ)) (Real.exp (2 * (B + 3) / δ))), ?_⟩
  intro x y hxM hyM huM hxy
  simp only [max_le_iff] at hxM hyM huM
  obtain ⟨⟨⟨hyU, hyL⟩, ⟨hy₁, hye⟩⟩, _⟩ := hyM
  obtain ⟨_, ⟨⟨hu_u₀, hu_u₀δ⟩, hu_exp⟩⟩ := huM
  obtain ⟨_, ⟨_, hx_exp⟩⟩ := hxM
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by positivity)) hx_exp
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hye
  have hLy : 1 ≤ Real.log y := by
    rw [← Real.exp_le_exp, Real.exp_log hy0]; exact hye
  have hu1 : 1 ≤ Real.log x / Real.log y := le_trans (Real.one_le_exp (by positivity)) hu_exp
  have hlx : Real.log x ≤ y ^ (1 / (1 + ε)) := p244jpc_logx_le x y ε hε hx1 hxy
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hucap : Real.log x / Real.log y ≤ y ^ (1 / (1 + ε)) :=
    le_trans (div_le_self hlx0 hLy) hlx
  refine ⟨?_, by exact_mod_cast p244jpc_PsiStar_le_PsiSmooth x y, ?_⟩
  · have hπx := p244jpc_picond x y _ _ hlx (hπ y hy₁)
    refine le_trans ?_ (hL y x hyL hx1 hπx)
    have hlogB : 2 * (B + 3) / δ ≤ Real.log (Real.log x / Real.log y) := by
      rw [← Real.exp_le_exp, Real.exp_log (by linarith)]; exact hu_exp
    have hδB : 2 * (B + 3) ≤ δ * Real.log (Real.log x / Real.log y) := by
      rw [div_le_iff₀ hδ] at hlogB; linarith
    exact p244jpc_lowconv δ (min (δ / 2) 1) B _ x hδ hδ'2 hu1 hδB (by linarith)
  · refine le_trans (hU y x hyU hx1 hucap) ?_
    have hδu : u₀ ≤ δ * (Real.log x / Real.log y) := by
      rw [div_le_iff₀ hδ] at hu_u₀δ; linarith
    exact p244jpc_upconv δ u₀ _ x hδ hu₀ hu_u₀ hδu (by linarith)

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_powersmooth_count (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ x y : ℝ, M ≤ x → M ≤ y → M ≤ Real.log x / Real.log y → Real.log x ^ (1 + ε) ≤ y →
      x * Real.exp (-((1 + δ) * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y))) ≤
          (PsiStar x y : ℝ) ∧
        PsiStar x y ≤ PsiSmooth x y ∧
        (PsiSmooth x y : ℝ) ≤
          x * Real.exp (-((1 - δ) * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y))) :=
  p244jpc_main ε hε δ hδ
