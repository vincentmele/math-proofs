/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cp_glue`, Prove2Me theorem 46dcce2f-df8c-583e-90ad-f7fdc1bc2e51
  https://prove2.me/theorems/46dcce2f-df8c-583e-90ad-f7fdc1bc2e51
Submission d7c48430-bccc-4a63-9104-730c36ddcf79 by vincentmele,
  submitted 2026-12-23 04:51 UTC, accepted 2026-12-23 04:52 UTC.
Statement by vincentmele, published 2026-12-23 04:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 04:52 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cp_glue`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private theorem p186_glue_core (α ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hs : 0 ≤ 1 - α - ε / 2)
    (hα : 0 < α) (T Tx y lam δ m : ℝ)
    (hT1 : 1 ≤ T) (hTx : 0 < Tx) (hy : 0 < y) (hlam : 1 ≤ lam) (hδ : 0 < δ)
    (hm1 : y * lam ≤ m) (hm2 : m < y * lam + 1)
    (hlogT : Real.log T = (1 + 2 * δ) * (y * lam + 1) * lam)
    (hlogTx : Real.log Tx = (1 + 2 * δ) * m * lam)
    (hθ : 1 / (y * lam) ≤ ε / 2) :
    Tx ≤ T ∧ T ^ (1 - α - ε) ≤ Tx ^ (1 - α - ε / 2) := by
  have hT0 : 0 < T := by linarith
  have hlam0 : 0 < lam := by linarith
  have hu : 0 < y * lam := mul_pos hy hlam0
  have hA : 0 < (1 + 2 * δ) * lam := mul_pos (by linarith) hlam0
  constructor
  · rw [← Real.log_le_log_iff hTx hT0, hlogT, hlogTx]
    have : (1 + 2 * δ) * m * lam ≤ (1 + 2 * δ) * (y * lam + 1) * lam := by
      have h1 : (1 + 2 * δ) * lam * m ≤ (1 + 2 * δ) * lam * (y * lam + 1) :=
        mul_le_mul_of_nonneg_left hm2.le hA.le
      first | linarith | nlinarith
    exact this
  · set θ : ℝ := 1 / (y * lam) with hθdef
    have hθ0 : 0 < θ := one_div_pos.2 hu
    have h1 : T ^ (1 - θ) ≤ Tx := by
      rw [Real.rpow_def_of_pos hT0]
      calc Real.exp (Real.log T * (1 - θ)) ≤ Real.exp (Real.log Tx) := by
            apply Real.exp_le_exp.2
            rw [hlogT, hlogTx]
            have e1 : (y * lam + 1) * (1 - θ) = y * lam - θ := by
              rw [hθdef]; field_simp; ring
            have : (1 + 2 * δ) * (y * lam + 1) * lam * (1 - θ) =
                (1 + 2 * δ) * lam * ((y * lam + 1) * (1 - θ)) := by ring
            rw [this, e1]
            have : (1 + 2 * δ) * lam * (y * lam - θ) ≤ (1 + 2 * δ) * lam * m :=
              mul_le_mul_of_nonneg_left (by linarith) hA.le
            first | linarith | nlinarith
        _ = Tx := Real.exp_log hTx
    have h2 : (T ^ (1 - θ)) ^ (1 - α - ε / 2) ≤ Tx ^ (1 - α - ε / 2) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hT0.le _) h1 hs
    refine le_trans ?_ h2
    rw [← Real.rpow_mul hT0.le]
    apply Real.rpow_le_rpow_of_exponent_le hT1
    have : θ * (1 - α - ε / 2) ≤ θ := by
      have : 1 - α - ε / 2 ≤ 1 := by linarith
      first | linarith | nlinarith
    first | linarith | nlinarith

private theorem p186_glue (α : ℝ) (hα₀ : 0 < α) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hs : 0 ≤ 1 - α - ε / 2)
    (F : ℝ → ℝ) (hF : Monotone F)
    (key : ∀ᶠ x : ℝ in atTop,
      (x ^ ((1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) * (⌈x ^ α * Real.log x⌉₊ : ℝ))) ^ (1 - α - ε / 2) ≤
        F (x ^ ((1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) * (⌈x ^ α * Real.log x⌉₊ : ℝ)))) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε) ≤ F T := by
  have hθ : ∀ᶠ x : ℝ in atTop, 1 / (x ^ α * Real.log x) ≤ ε / 2 := by
    filter_upwards [(tendsto_rpow_atTop hα₀).eventually_ge_atTop (2 / ε),
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with x h1 h2
    have h0 : 0 < 2 / ε := by positivity
    have hy0 : 0 < x ^ α := lt_of_lt_of_le h0 h1
    have hpos : 0 < x ^ α * Real.log x := mul_pos hy0 (by linarith)
    have hεne := hε.ne'
    rw [div_le_iff₀ hpos]
    have h4 : 2 / ε * 1 ≤ x ^ α * Real.log x := by
      calc 2 / ε * 1 ≤ x ^ α * 1 := by linarith
        _ ≤ x ^ α * Real.log x := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h3 : 2 ≤ ε * (x ^ α * Real.log x) := by
      have := mul_le_mul_of_nonneg_left h4 hε.le
      calc 2 = ε * (2 / ε * 1) := by field_simp
        _ ≤ _ := this
    linarith
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 (key.and (hθ.and ((eventually_ge_atTop (3 : ℝ)).and
    (Real.tendsto_log_atTop.eventually_ge_atTop 1))))
  set f : ℝ → ℝ := fun x =>
    (1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) * (x ^ α * Real.log x + 1) * Real.log x with hf
  have h3x₁ : 3 ≤ x₁ := (hx₁ x₁ le_rfl).2.2.1
  have hfpos : ∀ x : ℝ, x₁ ≤ x → 0 < f x := by
    intro x hx
    have h3 : 3 ≤ x := le_trans h3x₁ hx
    have hl : 1 ≤ Real.log x := (hx₁ x hx).2.2.2
    have h1 : 0 < (Real.log x) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : 0 < x ^ α := Real.rpow_pos_of_pos (by linarith) _
    have hl0 : 0 < Real.log x := by linarith
    simp only [hf]
    have h4 : 0 < x ^ α * Real.log x + 1 := by
      have := mul_pos h2 hl0
      linarith
    exact mul_pos (mul_pos (by linarith) h4) hl0
  have hftend : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop hα₀)
    filter_upwards [eventually_ge_atTop x₁] with x hx
    have h3 : 3 ≤ x := le_trans h3x₁ hx
    have hl : 1 ≤ Real.log x := (hx₁ x hx).2.2.2
    have h1 : 0 < (Real.log x) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : 0 < x ^ α := Real.rpow_pos_of_pos (by linarith) _
    simp only [hf]
    have hA : 1 ≤ 1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3) := by linarith
    have hB : x ^ α ≤ x ^ α * Real.log x + 1 := by
      first | linarith [mul_le_mul_of_nonneg_left hl h2.le] | nlinarith [mul_le_mul_of_nonneg_left hl h2.le]
    have hAB : x ^ α ≤ (1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) * (x ^ α * Real.log x + 1) := by
      have := mul_le_mul hA hB h2.le (by linarith)
      linarith
    have hAB0 : 0 ≤ (1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) * (x ^ α * Real.log x + 1) :=
      le_trans h2.le hAB
    first | linarith [mul_le_mul_of_nonneg_left hl hAB0] | nlinarith [mul_le_mul_of_nonneg_left hl hAB0]
  filter_upwards [eventually_ge_atTop (Real.exp (f x₁))] with T hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hlogT : f x₁ ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).2 hT
  have hT1 : 1 ≤ T := by
    have : 0 < f x₁ := hfpos x₁ le_rfl
    have : 1 ≤ Real.exp (f x₁) := Real.one_le_exp this.le
    linarith
  obtain ⟨X₂, hX₂1, hX₂2⟩ := ((hftend.eventually_ge_atTop (Real.log T)).and
    (eventually_ge_atTop x₁)).exists
  have hcont : ContinuousOn f (Set.Icc x₁ X₂) := by
    have hlog : ContinuousOn Real.log (Set.Icc x₁ X₂) :=
      Real.continuousOn_log.mono (fun x hx => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have := hx.1; linarith)
    have hid : ContinuousOn (fun x : ℝ => x) (Set.Icc x₁ X₂) := continuousOn_id
    have h1 : ContinuousOn (fun x : ℝ => (Real.log x) ^ (-(1 : ℝ) / 3)) (Set.Icc x₁ X₂) :=
      hlog.rpow_const (fun x hx => Or.inl (by
        have := (hx₁ x hx.1).2.2.2; intro h; linarith))
    have h2 : ContinuousOn (fun x : ℝ => x ^ α) (Set.Icc x₁ X₂) :=
      hid.rpow_const (fun x _ => Or.inr hα₀.le)
    exact ((continuousOn_const.add (continuousOn_const.mul h1)).mul
      ((h2.mul hlog).add continuousOn_const)).mul hlog
  obtain ⟨x, ⟨hxa, hxb⟩, hxf⟩ := intermediate_value_Icc hX₂2 hcont ⟨hlogT, hX₂1⟩
  obtain ⟨hk, hθx, h3x, hlx⟩ := hx₁ x hxa
  have hx0 : 0 < x := by linarith
  have hy : 0 < x ^ α := Real.rpow_pos_of_pos hx0 _
  have hδ : 0 < (Real.log x) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  have hm1 : x ^ α * Real.log x ≤ (⌈x ^ α * Real.log x⌉₊ : ℝ) := Nat.le_ceil _
  have hm2 : (⌈x ^ α * Real.log x⌉₊ : ℝ) < x ^ α * Real.log x + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hTx0 : 0 < x ^ ((1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) * (⌈x ^ α * Real.log x⌉₊ : ℝ)) :=
    Real.rpow_pos_of_pos hx0 _
  have hlogTx : Real.log (x ^ ((1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) *
      (⌈x ^ α * Real.log x⌉₊ : ℝ))) =
      (1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) * (⌈x ^ α * Real.log x⌉₊ : ℝ) * Real.log x :=
    Real.log_rpow hx0 _
  have hlogT' : Real.log T = (1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) *
      (x ^ α * Real.log x + 1) * Real.log x := hxf.symm
  obtain ⟨hle, hpow⟩ := p186_glue_core α ε hε hε1 hs hα₀ T _ (x ^ α) (Real.log x)
    ((Real.log x) ^ (-(1 : ℝ) / 3)) _ hT1 hTx0 hy hlx hδ hm1 hm2 hlogT' hlogTx hθx
  exact hpow.trans (hk.trans (hF hle))

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cp_glue (α : ℝ) (hα₀ : 0 < α) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hs : 0 ≤ 1 - α - ε / 2)
    (F : ℝ → ℝ) (hF : Monotone F)
    (key : ∀ᶠ x : ℝ in atTop,
      (x ^ ((1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) * (⌈x ^ α * Real.log x⌉₊ : ℝ))) ^ (1 - α - ε / 2) ≤
        F (x ^ ((1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) * (⌈x ^ α * Real.log x⌉₊ : ℝ)))) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε) ≤ F T :=
  p186_glue α hα₀ ε hε hε1 hs F hF key
