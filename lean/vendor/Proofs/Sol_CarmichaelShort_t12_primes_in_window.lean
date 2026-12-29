/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.t12_primes_in_window`, Prove2Me theorem a7cdfa5d-8a0a-52d4-bec4-c1fcf97ab3e9
  https://prove2.me/theorems/a7cdfa5d-8a0a-52d4-bec4-c1fcf97ab3e9
Submission f06490ac-ee11-4878-b00e-0b94bdf599d6 by vincentmele,
  submitted 2026-12-23 05:09 UTC, accepted 2026-12-23 05:11 UTC.
Statement by vincentmele, published 2026-12-23 04:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_t12_primes_in_window`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_NearCubicPrimality_uniform_character_prime_count
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



/-- `NearCubicPrimality.uniform_character_prime_count` (3faa251d, Proved, public), with `GRHStatement`
in place of the identical `DirichletGRH`. -/
private def UCPCStatement : Prop :=
  ABCarmichael.GRHStatement →
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (x : ℝ), 4 ≤ x →
      ‖(∑ r ∈ (Finset.range (⌊x⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ x/2 < (r:ℝ) ∧ (r:ℝ) ≤ x),
            χ (r : ZMod M)) -
          (if χ = 1 then ((∫ v in x/2..x, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt x * Real.log ((M:ℝ)*x)

private lemma t12B_UC (hU : UCPCStatement) (hGRH : ABCarmichael.GRHStatement) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 4 ≤ x →
      |(((Finset.range (⌊x⌋₊+1)).filter
          (fun r : ℕ => Nat.Prime r ∧ x/2 < (r:ℝ) ∧ (r:ℝ) ≤ x)).card : ℝ)
          - ∫ v in x/2..x, (Real.log v)⁻¹| ≤ C * Real.sqrt x * Real.log x := by
  obtain ⟨C, hC, h⟩ := hU hGRH
  refine ⟨C, hC, fun x hx => ?_⟩
  have h1 := h 1 1 x hx
  haveI hsub : Subsingleton (ZMod 1) := by
    first
      | exact ZMod.subsingleton_iff.2 rfl
      | exact inferInstanceAs (Subsingleton (Fin 1))
  have hs : ∑ r ∈ (Finset.range (⌊x⌋₊+1)).filter
        (fun r : ℕ => Nat.Prime r ∧ x/2 < (r:ℝ) ∧ (r:ℝ) ≤ x),
      (1 : DirichletCharacter ℂ 1) (r : ZMod 1)
      = ((((Finset.range (⌊x⌋₊+1)).filter
          (fun r : ℕ => Nat.Prime r ∧ x/2 < (r:ℝ) ∧ (r:ℝ) ≤ x)).card : ℝ) : ℂ) := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    apply Finset.sum_congr rfl
    intro r _
    apply MulChar.one_apply
    rw [Subsingleton.elim (r : ZMod 1) 1]
    exact isUnit_one
  rw [hs, if_pos (rfl : (1 : DirichletCharacter ℂ 1) = 1)] at h1
  try simp only [Nat.cast_one, one_mul] at h1
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
  first | exact h1 | simpa using h1

private lemma t12B_integrable (x : ℝ) (hx : 4 ≤ x) :
    IntervalIntegrable (fun v : ℝ => (Real.log v)⁻¹) MeasureTheory.volume (x/2) x := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by linarith : x/2 ≤ x)]
  have hne : ∀ v ∈ Set.Icc (x/2) x, v ≠ 0 := fun v hv => by
    have := hv.1
    intro h0
    rw [h0] at this
    linarith
  have hl : ContinuousOn Real.log (Set.Icc (x/2) x) :=
    Real.continuousOn_log.mono (fun v hv => hne v hv)
  exact hl.inv₀ (fun v hv => (Real.log_pos (by have := hv.1; linarith)).ne')

private lemma t12B_int_lower (x : ℝ) (hx : 4 ≤ x) :
    (x/2) / Real.log x ≤ ∫ v in x/2..x, (Real.log v)⁻¹ := by
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hmono : ∫ v in x/2..x, (Real.log x)⁻¹ ≤ ∫ v in x/2..x, (Real.log v)⁻¹ := by
    refine intervalIntegral.integral_mono_on (by linarith) (by first | exact intervalIntegrable_const | simp)
      (t12B_integrable x hx) ?_
    intro v hv
    have hv0 : 0 < v := by have := hv.1; linarith
    have hv1 : 1 < v := by have := hv.1; linarith
    exact inv_anti₀ (Real.log_pos hv1) (Real.log_le_log hv0 hv.2)
  have hc : ∫ v in x/2..x, (Real.log x)⁻¹ = (x - x/2) * (Real.log x)⁻¹ := by
    first | (rw [intervalIntegral.integral_const, smul_eq_mul]) | simp [intervalIntegral.integral_const]
  rw [hc] at hmono
  calc (x/2) / Real.log x = (x - x/2) * (Real.log x)⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := hmono

private lemma t12B_int_upper (x : ℝ) (hx : 4 ≤ x) :
    ∫ v in x/2..x, (Real.log v)⁻¹ ≤ (x/2) / Real.log (x/2) := by
  have hlx : 0 < Real.log (x/2) := Real.log_pos (by linarith)
  have hmono : ∫ v in x/2..x, (Real.log v)⁻¹ ≤ ∫ v in x/2..x, (Real.log (x/2))⁻¹ := by
    refine intervalIntegral.integral_mono_on (by linarith) (t12B_integrable x hx)
      (by first | exact intervalIntegrable_const | simp) ?_
    intro v hv
    have hv1 : 1 < v := by have := hv.1; linarith
    have hv0 : 0 < x/2 := by linarith
    exact inv_anti₀ hlx (Real.log_le_log hv0 hv.1)
  have hc : ∫ v in x/2..x, (Real.log (x/2))⁻¹ = (x - x/2) * (Real.log (x/2))⁻¹ := by
    first | (rw [intervalIntegral.integral_const, smul_eq_mul]) | simp [intervalIntegral.integral_const]
  rw [hc] at hmono
  calc _ ≤ _ := hmono
    _ = (x/2) / Real.log (x/2) := by rw [div_eq_mul_inv]; ring

private lemma t12B_card (X : ℝ) (hX : 11 ≤ X) :
    (((Finset.range (⌊0.95 * X⌋₊+1)).filter
        (fun r : ℕ => Nat.Prime r ∧ 0.95 * X/2 < (r:ℝ) ∧ (r:ℝ) ≤ 0.95 * X)).card : ℝ)
      ≤ (((Finset.range (⌊X⌋₊+1)).filter
            (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X)).card : ℝ)
        + (((Finset.range (⌊0.55 * X⌋₊+1)).filter
            (fun r : ℕ => Nat.Prime r ∧ 0.55 * X/2 < (r:ℝ) ∧ (r:ℝ) ≤ 0.55 * X)).card : ℝ) + 1 := by
  have hX0 : 0 < X := by linarith
  have hsub : ((Finset.range (⌊0.95 * X⌋₊+1)).filter
        (fun r : ℕ => Nat.Prime r ∧ 0.95 * X/2 < (r:ℝ) ∧ (r:ℝ) ≤ 0.95 * X))
      ⊆ (((Finset.range (⌊X⌋₊+1)).filter
            (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X)) ∪
          ((Finset.range (⌊0.55 * X⌋₊+1)).filter
            (fun r : ℕ => Nat.Prime r ∧ 0.55 * X/2 < (r:ℝ) ∧ (r:ℝ) ≤ 0.55 * X))) ∪
          {⌊0.95 * X⌋₊} := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hr1, hp, h1, h2⟩ := hr
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    by_cases hc : (r:ℝ) ≤ 0.55 * X
    · left; right
      have := (Nat.le_floor_iff (by linarith : (0:ℝ) ≤ 0.55 * X)).2 hc
      exact ⟨by omega, hp, by linarith, hc⟩
    · push_neg at hc
      by_cases hlt : (r:ℝ) < 0.95 * X
      · left; left
        have := (Nat.le_floor_iff hX0.le).2 (by linarith : (r:ℝ) ≤ X)
        exact ⟨by omega, hp, hc, hlt⟩
      · right
        have h3 : (r:ℝ) = 0.95 * X := le_antisymm h2 (not_lt.1 hlt)
        rw [← h3]
        exact (Nat.floor_natCast r).symm
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    (((Finset.range (⌊X⌋₊+1)).filter
            (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X)) ∪
          ((Finset.range (⌊0.55 * X⌋₊+1)).filter
            (fun r : ℕ => Nat.Prime r ∧ 0.55 * X/2 < (r:ℝ) ∧ (r:ℝ) ≤ 0.55 * X)))
    ({⌊0.95 * X⌋₊} : Finset ℕ)
  have h3 := Finset.card_union_le
    ((Finset.range (⌊X⌋₊+1)).filter
            (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X))
    ((Finset.range (⌊0.55 * X⌋₊+1)).filter
            (fun r : ℕ => Nat.Prime r ∧ 0.55 * X/2 < (r:ℝ) ∧ (r:ℝ) ≤ 0.55 * X))
  rw [Finset.card_singleton] at h2
  have h4 := h1.trans (h2.trans (Nat.add_le_add_right h3 1))
  exact_mod_cast h4

private lemma t12B_error (C : ℝ) (hC : 0 < C) (X : ℝ) (hXT : (20 * (8 + 128 * C) + 1) ^ 4 ≤ X)
    (hX0 : 0 < X) (hL : 10 ≤ Real.log X) :
    Real.log X + 2 * C * Real.sqrt X * (Real.log X) ^ 2 ≤ 0.05 * X := by
  set L := Real.log X with hLdef
  set T : ℝ := 20 * (8 + 128 * C) + 1 with hT
  have hT0 : 0 < T := by rw [hT]; positivity
  set t : ℝ := X ^ ((1:ℝ)/8) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hX0 _
  have ht8 : t ^ 8 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hsq : Real.sqrt X = t ^ 4 := by
    have : X = (t ^ 4) ^ 2 := by rw [← pow_mul]; exact ht8.symm
    rw [this, Real.sqrt_sq (by positivity)]
  have hL8 : L ≤ 8 * t := by
    have := Real.log_le_rpow_div hX0.le (by norm_num : (0:ℝ) < 1/8)
    rw [hLdef]
    calc Real.log X ≤ X ^ ((1:ℝ)/8) / (1/8) := this
      _ = 8 * t := by rw [ht]; ring
  have hL0 : 0 ≤ L := by linarith
  have ht2 : T ≤ t ^ 2 := by
    by_contra hlt
    push_neg at hlt
    have h1 : (t ^ 2) ^ 4 < T ^ 4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have h2 : (t ^ 2) ^ 4 = X := by rw [← pow_mul]; exact ht8
    linarith
  have ht1 : 1 ≤ t := by
    by_contra hlt
    push_neg at hlt
    have : t ^ 2 < 1 := by nlinarith [mul_pos ht0 ht0]
    have hT1 : 1 ≤ T := by rw [hT]; linarith
    linarith
  have e1 : L ^ 2 ≤ (8 * t) ^ 2 := pow_le_pow_left₀ hL0 hL8 2
  have s1 : 2 * C * t ^ 4 * L ^ 2 ≤ 2 * C * t ^ 4 * (64 * t ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [e1]
  have s2 : t ≤ t ^ 6 := le_self_pow₀ ht1 (by norm_num)
  have h20 : 20 * (8 + 128 * C) ≤ t ^ 2 := by rw [hT] at ht2; linarith
  have s3 : t ^ 6 * (20 * (8 + 128 * C)) ≤ t ^ 6 * t ^ 2 :=
    mul_le_mul_of_nonneg_left h20 (by positivity)
  have e8 : t ^ 6 * t ^ 2 = X := by rw [← ht8]; ring
  rw [hsq]
  have e9 : 2 * C * t ^ 4 * (64 * t ^ 2) = 128 * C * t ^ 6 := by ring
  have hC6 : 0 ≤ C * t ^ 6 := by positivity
  nlinarith [s1, s2, s3, e8, e9, hC6]

private theorem t12_primes_in_window (hU : UCPCStatement) (hGRH : ABCarmichael.GRHStatement) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X / (10 * Real.log X) ≤
        (((Finset.range (⌊X⌋₊+1)).filter
            (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X)).card : ℝ) := by
  obtain ⟨C, hC, hN⟩ := t12B_UC hU hGRH
  refine ⟨max (Real.exp 10) ((20 * (8 + 128 * C) + 1) ^ 4), ?_⟩
  intro X hX
  have hXe : Real.exp 10 ≤ X := (le_max_left _ _).trans hX
  have hXT : (20 * (8 + 128 * C) + 1) ^ 4 ≤ X := (le_max_right _ _).trans hX
  have hX11 : 11 ≤ X := by have := Real.add_one_le_exp (10:ℝ); linarith
  have hX0 : 0 < X := by linarith
  have hL : 10 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hXe
  have hL0 : 0 < Real.log X := by linarith
  have hx1 : (4:ℝ) ≤ 0.95 * X := by linarith
  have hx2 : (4:ℝ) ≤ 0.55 * X := by linarith
  have hE := t12B_error C hC X hXT hX0 hL
  have hcard := t12B_card X hX11
  have hN1 := abs_le.1 (hN (0.95 * X) hx1)
  have hN2 := abs_le.1 (hN (0.55 * X) hx2)
  have hI1 := t12B_int_lower (0.95 * X) hx1
  have hI2 := t12B_int_upper (0.55 * X) hx2
  set L := Real.log X with hLdef
  set S : ℝ := C * Real.sqrt X * L with hS
  -- error terms
  have hs1 : Real.sqrt (0.95 * X) ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith)
  have hs2 : Real.sqrt (0.55 * X) ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith)
  have hlg1 : Real.log (0.95 * X) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hlg2 : Real.log (0.55 * X) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hlp1 : 0 < Real.log (0.95 * X) := Real.log_pos (by linarith)
  have hlp2 : 0 < Real.log (0.55 * X) := Real.log_pos (by linarith)
  have hsq0 := Real.sqrt_nonneg X
  have hsq1 := Real.sqrt_nonneg (0.95 * X)
  have hsq2 := Real.sqrt_nonneg (0.55 * X)
  have er1 : C * Real.sqrt (0.95 * X) * Real.log (0.95 * X) ≤ S := by
    rw [hS]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs1 hC.le) hlg1 hlp1.le (mul_nonneg hC.le hsq0)
  have er2 : C * Real.sqrt (0.55 * X) * Real.log (0.55 * X) ≤ S := by
    rw [hS]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs2 hC.le) hlg2 hlp2.le (mul_nonneg hC.le hsq0)
  -- main terms
  have hA1 : (0.95 * X / 2) / L ≤ (0.95 * X / 2) / Real.log (0.95 * X) :=
    by first
      | exact div_le_div_of_nonneg_left (by linarith) hlp1 hlg1
      | exact div_le_div_of_le_left (by linarith) hlp1 hlg1
  have hlog4 : Real.log 4 < 1.4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hlg3 : L - 1.4 ≤ Real.log (0.55 * X / 2) := by
    have h0 : Real.log (X / 4) ≤ Real.log (0.55 * X / 2) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div hX0.ne' (by norm_num : (4:ℝ) ≠ 0)] at h0
    linarith
  have hL14 : 0 < L - 1.4 := by linarith
  have hA2 : (0.55 * X / 2) / Real.log (0.55 * X / 2) ≤ (0.55 * X / 2) / (L - 1.4) :=
    by first
      | exact div_le_div_of_nonneg_left (by linarith) hL14 hlg3
      | exact div_le_div_of_le_left (by linarith) hL14 hlg3
  have hA3 : (0.55 * X / 2) / (L - 1.4) ≤ 0.325 * X / L := by
    rw [div_le_div_iff₀ hL14 hL0]
    nlinarith [mul_nonneg hX0.le (sub_nonneg.2 hL)]
  have hA4 : (0.95 * X / 2) / L = 0.475 * (X / L) := by ring
  have hA5 : 0.325 * X / L = 0.325 * (X / L) := by ring
  have hA6 : 1 + 2 * S ≤ 0.05 * (X / L) := by
    rw [show 0.05 * (X / L) = (0.05 * X) / L by ring, le_div_iff₀ hL0]
    rw [hS]
    have e : (1 + 2 * (C * Real.sqrt X * L)) * L = L + 2 * C * Real.sqrt X * L ^ 2 := by ring
    rw [e]
    exact hE
  have hA7 : X / (10 * L) = 0.1 * (X / L) := by
    rw [mul_comm 10 L, ← div_div]; ring
  rw [hA7]
  have hLow := hN1.1
  have hUp := hN2.2
  have hLow' : 0.475 * (X / L) - S ≤ (((Finset.range (⌊0.95 * X⌋₊+1)).filter
        (fun r : ℕ => Nat.Prime r ∧ 0.95 * X/2 < (r:ℝ) ∧ (r:ℝ) ≤ 0.95 * X)).card : ℝ) := by
    linarith only [hLow, hI1, hA1, hA4, er1]
  have hUp' : (((Finset.range (⌊0.55 * X⌋₊+1)).filter
        (fun r : ℕ => Nat.Prime r ∧ 0.55 * X/2 < (r:ℝ) ∧ (r:ℝ) ≤ 0.55 * X)).card : ℝ)
      ≤ 0.325 * (X / L) + S := by
    linarith only [hUp, hI2, hA2, hA3, hA5, er2]
  linarith only [hLow', hUp', hcard, hA6]

private theorem solution_local (hU : UCPCStatement) (hGRH : ABCarmichael.GRHStatement) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X / (10 * Real.log X) ≤
        (((Finset.range (⌊X⌋₊+1)).filter
            (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X)).card : ℝ) :=
  t12_primes_in_window hU hGRH


theorem _root_.P2MRelease.sol_CarmichaelShort_t12_primes_in_window (hGRH : ABCarmichael.GRHStatement) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X / (10 * Real.log X) ≤
        (((Finset.range (⌊X⌋₊+1)).filter
            (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X)).card : ℝ) :=
  t12_primes_in_window (fun h => NearCubicPrimality.uniform_character_prime_count h) hGRH
