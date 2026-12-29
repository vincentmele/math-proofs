/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.few_exceptional`, Prove2Me theorem c1dc6cd0-f78e-5cc0-8d56-1b276f89708f
  https://prove2.me/theorems/c1dc6cd0-f78e-5cc0-8d56-1b276f89708f
Submission d5af12f6-4eec-41a8-80a0-6c9bdc911d68 by vincentmele,
  submitted 2026-12-23 02:03 UTC, accepted 2026-12-23 02:05 UTC.
Statement by vincentmele, published 2026-12-22 20:38 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 02:05 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_few_exceptional`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_NearCubicPrimality_uniform_character_prime_count
open Real Filter
open scoped Topology

namespace ABCarmichael

/-- large sieve (Cauchy–Schwarz) with threshold `η`. -/
private lemma ls_count {α ι : Type*} (η : ℝ) (P R : Finset α) (hPR : P ⊆ R) (F : Finset ι)
    (f : ι → α → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hbd : ∀ i ∈ F, ∀ a ∈ R, ‖f i a‖ ≤ 1)
    (hoff : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      ‖∑ a ∈ R, f i a * (starRingEnd ℂ) (f j a)‖ ≤ E)
    (hbad : ∀ i ∈ F, η * (P.card : ℝ) ≤ ‖∑ a ∈ P, f i a‖) (hη : 0 ≤ η) :
    (F.card : ℝ) * (η ^ 2 * (P.card : ℝ) - E) ≤ R.card := by
  classical
  set S : ι → ℂ := fun i => ∑ a ∈ P, f i a with hS
  set c : ι → ℂ := fun i => if S i = 0 then 1 else (starRingEnd ℂ) (S i) / (‖S i‖ : ℂ) with hc
  have hc1 : ∀ i, ‖c i‖ ≤ 1 := by
    intro i
    simp only [hc]
    split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_real, norm_norm, Complex.norm_conj]
      have : 0 < ‖S i‖ := norm_pos_iff.mpr h
      rw [div_self this.ne']
  have hcS : ∀ i, c i * S i = (‖S i‖ : ℂ) := by
    intro i
    simp only [hc]
    split_ifs with h
    · simp [h]
    · have : (‖S i‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_pos_iff.mpr h).ne'
      rw [div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_div_assoc, div_self this, mul_one]
  set G : α → ℂ := fun a => ∑ i ∈ F, c i * f i a with hG
  -- lower bound
  have h1 : (F.card : ℝ) * (η * (P.card : ℝ)) ≤ ∑ a ∈ P, ‖G a‖ := by
    have e1 : ∑ a ∈ P, G a = ((∑ i ∈ F, ‖S i‖ : ℝ) : ℂ) := by
      simp only [hG]
      rw [Finset.sum_comm]
      push_cast
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.mul_sum, ← hcS i]
    have e2 : ‖∑ a ∈ P, G a‖ = ∑ i ∈ F, ‖S i‖ := by
      rw [e1, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _))]
    calc (F.card : ℝ) * (η * (P.card : ℝ)) = ∑ i ∈ F, η * (P.card : ℝ) := by simp
      _ ≤ ∑ i ∈ F, ‖S i‖ := Finset.sum_le_sum hbad
      _ = ‖∑ a ∈ P, G a‖ := e2.symm
      _ ≤ ∑ a ∈ P, ‖G a‖ := norm_sum_le _ _
  -- upper bound on sum of squares
  have h2 : ∑ a ∈ R, ‖G a‖ ^ 2 ≤ (F.card : ℝ) * R.card + (F.card : ℝ) ^ 2 * E := by
    have e3 : ((∑ a ∈ R, ‖G a‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ F, ∑ j ∈ F, c i * (starRingEnd ℂ) (c j) * ∑ a ∈ R, f i a * (starRingEnd ℂ) (f j a) := by
      push_cast
      have : ∀ a ∈ R, ((‖G a‖ : ℝ) : ℂ) ^ 2 = ∑ i ∈ F, ∑ j ∈ F, c i * (starRingEnd ℂ) (c j) * (f i a * (starRingEnd ℂ) (f j a)) := by
        intro a _
        rw [← Complex.mul_conj']
        simp only [hG, map_sum, map_mul]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
    have e4 : ∑ a ∈ R, ‖G a‖ ^ 2 = ‖((∑ a ∈ R, ‖G a‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun a _ => by positivity))]
    rw [e4, e3]
    calc _ ≤ ∑ i ∈ F, ∑ j ∈ F, ‖c i * (starRingEnd ℂ) (c j) * ∑ a ∈ R, f i a * (starRingEnd ℂ) (f j a)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
      _ ≤ ∑ i ∈ F, ∑ j ∈ F, ((if i = j then (R.card : ℝ) else 0) + E) := by
          refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ?_))
          have hcc : ‖c i * (starRingEnd ℂ) (c j)‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_conj]
            exact mul_le_one₀ (hc1 i) (norm_nonneg _) (hc1 j)
          rw [norm_mul]
          by_cases hij : i = j
          · subst hij
            simp only [if_true]
            have : ‖∑ a ∈ R, f i a * (starRingEnd ℂ) (f i a)‖ ≤ R.card := by
              calc _ ≤ ∑ a ∈ R, ‖f i a * (starRingEnd ℂ) (f i a)‖ := norm_sum_le _ _
                _ ≤ ∑ a ∈ R, (1 : ℝ) := by
                    refine Finset.sum_le_sum (fun a ha => ?_)
                    rw [norm_mul, Complex.norm_conj]
                    have := hbd i hi a ha
                    nlinarith [norm_nonneg (f i a)]
                _ = R.card := by simp
            calc _ ≤ 1 * ‖∑ a ∈ R, f i a * (starRingEnd ℂ) (f i a)‖ :=
                  mul_le_mul_of_nonneg_right hcc (norm_nonneg _)
              _ ≤ _ := by linarith
          · simp only [hij, if_false]
            have := hoff i hi j hj hij
            calc _ ≤ 1 * ‖∑ a ∈ R, f i a * (starRingEnd ℂ) (f j a)‖ :=
                  mul_le_mul_of_nonneg_right hcc (norm_nonneg _)
              _ ≤ _ := by linarith
      _ = (F.card : ℝ) * R.card + (F.card : ℝ) ^ 2 * E := by
          simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
          ring
  -- Cauchy-Schwarz
  have h3 : (∑ a ∈ P, ‖G a‖) ^ 2 ≤ (P.card : ℝ) * ∑ a ∈ R, ‖G a‖ ^ 2 := by
    calc (∑ a ∈ P, ‖G a‖) ^ 2 ≤ (P.card : ℝ) * ∑ a ∈ P, ‖G a‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (P.card : ℝ) * ∑ a ∈ R, ‖G a‖ ^ 2 := by
          gcongr
  have hR : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos F.card with hF | hF
  · simp [hF]
  rcases Nat.eq_zero_or_pos P.card with hP | hP
  · simp only [hP, Nat.cast_zero, zero_div, zero_sub]
    have : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    nlinarith
  have hFp : (0 : ℝ) < F.card := by exact_mod_cast hF
  have hPp : (0 : ℝ) < P.card := by exact_mod_cast hP
  have h4 : ((F.card : ℝ) * (η * (P.card : ℝ))) ^ 2 ≤ (P.card : ℝ) * ((F.card : ℝ) * R.card + (F.card : ℝ) ^ 2 * E) := by
    have h0 : 0 ≤ (F.card : ℝ) * (η * (P.card : ℝ)) := by positivity
    calc _ ≤ (∑ a ∈ P, ‖G a‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ _ := h3
      _ ≤ _ := by gcongr
  have h5 : (P.card : ℝ) * (F.card : ℝ) * ((F.card : ℝ) * (η ^ 2 * (P.card : ℝ))) ≤
      (P.card : ℝ) * (F.card : ℝ) * ((R.card : ℝ) + F.card * E) := by nlinarith
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  nlinarith

/-- the product character is nontrivial for distinct primitive characters -/
private lemma bcc_ne_one {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂)
    (h₁ : ψ₁.IsPrimitive) (h₂ : ψ₂.IsPrimitive)
    (hne : (⟨q₁, ψ₁⟩ : Σ f : ℕ, DirichletCharacter ℂ f) ≠ ⟨q₂, ψ₂⟩) :
    DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) ψ₁ *
      star (DirichletCharacter.changeLevel (Nat.dvd_lcm_right q₁ q₂) ψ₂) ≠ 1 := by
  intro h
  haveI : NeZero (Nat.lcm q₁ q₂) := ⟨Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  rw [MulChar.star_eq_inv, mul_inv_eq_one] at h
  have hc : q₁ = q₂ := by
    rw [← h₁, ← h₂, ← DirichletCharacter.conductor_changeLevel ψ₁ (Nat.dvd_lcm_left q₁ q₂),
      ← DirichletCharacter.conductor_changeLevel ψ₂ (Nat.dvd_lcm_right q₁ q₂), h]
  subst hc
  apply hne
  have := DirichletCharacter.changeLevel_injective (Nat.dvd_lcm_left q₁ q₁) h
  rw [this]

/-- pointwise identity -/
private lemma bcc_apply {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂) (a : ℕ) :
    ψ₁ (a : ZMod q₁) * (starRingEnd ℂ) (ψ₂ (a : ZMod q₂)) =
    (DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) ψ₁ *
      star (DirichletCharacter.changeLevel (Nat.dvd_lcm_right q₁ q₂) ψ₂))
        (a : ZMod (Nat.lcm q₁ q₂)) := by
  haveI : NeZero (Nat.lcm q₁ q₂) := ⟨Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  by_cases hL : Nat.Coprime a (Nat.lcm q₁ q₂)
  · have h1 : Nat.Coprime a q₁ := Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_left _ _) hL
    have h2 : Nat.Coprime a q₂ := Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_right _ _) hL
    have hL' : IsCoprime (a : ℤ) (Nat.lcm q₁ q₂ : ℕ) := Nat.isCoprime_iff_coprime.2 hL
    have e1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ₁ (Nat.dvd_lcm_left q₁ q₂) hL'
    have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ₂ (Nat.dvd_lcm_right q₁ q₂) hL'
    simp only [Int.cast_natCast] at e1 e2
    rw [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.star_apply, e1, e2]
    rfl
  · have : ¬ (Nat.Coprime a q₁ ∧ Nat.Coprime a q₂) := by
      rintro ⟨h1, h2⟩
      exact hL (Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul q₁ q₂) (Nat.Coprime.mul_right h1 h2))
    have hz : (DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) ψ₁ *
      star (DirichletCharacter.changeLevel (Nat.dvd_lcm_right q₁ q₂) ψ₂))
        (a : ZMod (Nat.lcm q₁ q₂)) = 0 := by
      apply MulChar.map_nonunit
      rwa [ZMod.isUnit_iff_coprime]
    rw [hz]
    by_cases h1 : Nat.Coprime a q₁
    · have h2 : ¬ Nat.Coprime a q₂ := fun h2 => this ⟨h1, h2⟩
      have : ψ₂ (a : ZMod q₂) = 0 := by
        apply MulChar.map_nonunit
        rwa [ZMod.isUnit_iff_coprime]
      simp [this]
    · have : ψ₁ (a : ZMod q₁) = 0 := by
        apply MulChar.map_nonunit
        rwa [ZMod.isUnit_iff_coprime]
      simp [this]


private lemma pi_bound (X : ℝ) (hX : 2 ≤ X) :
    (((Finset.Iic ⌊X⌋₊).filter Nat.Prime).card : ℝ) ≤ 15 / 2 * X / Real.log X := by
  have hy1 : 1 < X := by linarith
  have h := Chebyshev.pi_le_log4_mul_div hy1
  have hlog : 0 < Real.log X := Real.log_pos hy1
  have hs : 0 < √X := Real.sqrt_pos.mpr (by linarith)
  have hlogs : Real.log √X = Real.log X / 2 := by
    rw [Real.log_sqrt (by linarith)]
  rw [hlogs] at h
  have h1 : Real.log 4 * X / (Real.log X / 2) = 2 * Real.log 4 * X / Real.log X := by
    field_simp
  rw [h1] at h
  have h2 : √X ≤ 2 * X / Real.log X := by
    rw [le_div_iff₀ hlog]
    have := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by linarith)] at this
    have hy2 : X = √X * √X := (Real.mul_self_sqrt (by linarith)).symm
    nlinarith
  have hcard : (((Finset.Iic ⌊X⌋₊).filter Nat.Prime).card : ℝ) = (Nat.primeCounting ⌊X⌋₊ : ℝ) := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
    congr 2
    ext n
    simp [Nat.lt_succ_iff]
  have hl4 : Real.log 4 ≤ 1.3863 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    rw [‹Real.log 4 = _›]; linarith
  rw [hcard]
  have h3 : 2 * Real.log 4 * X / Real.log X ≤ 2 * 1.3863 * X / Real.log X := by
    gcongr
  have h4 : 2 * 1.3863 * X / Real.log X + 2 * X / Real.log X = (2 * 1.3863 + 2) * X / Real.log X := by
    ring
  have h5 : (2 * 1.3863 + 2) * X / Real.log X ≤ 15 / 2 * X / Real.log X := by
    gcongr; norm_num
  linarith

private lemma offdiag (C : ℝ) (hC : 0 ≤ C)
    (hH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ x : ℝ, 2 ≤ x →
      ‖∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        C * Real.sqrt x * Real.log x * Real.log (3 * q * x))
    (X D : ℝ) (k₀ : ℕ) (hX2 : 2 ≤ X) (hlX1 : 1 ≤ Real.log X) (hXD : X ≤ D) (hk0 : (1 : ℝ) ≤ k₀)
    (q₁ q₂ : ℕ) (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂)
    (hq1 : 1 ≤ q₁) (hq1D : (q₁ : ℝ) ≤ D) (hp1 : ψ₁.IsPrimitive)
    (hq2 : 1 ≤ q₂) (hq2D : (q₂ : ℝ) ≤ D) (hp2 : ψ₂.IsPrimitive)
    (hij : (⟨q₁, ψ₁⟩ : Σ f : ℕ, DirichletCharacter ℂ f) ≠ ⟨q₂, ψ₂⟩) :
    ‖∑ a ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
        (fun (i : Σ f : ℕ, DirichletCharacter ℂ f) (a : ℕ) => i.2 (a : ZMod i.1)) ⟨q₁, ψ₁⟩ a *
        (starRingEnd ℂ) ((fun (i : Σ f : ℕ, DirichletCharacter ℂ f) (a : ℕ) => i.2 (a : ZMod i.1)) ⟨q₂, ψ₂⟩ a)‖ ≤
      3 * C * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) := by
  set R := (Finset.Iic ⌊X⌋₊).filter Nat.Prime with hR
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := by linarith
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hD0 : 0 < D := by linarith
  have h3Dk : 1 < 3 * D * k₀ := by nlinarith
  have hL : 0 < Real.log (3 * D * k₀) := Real.log_pos h3Dk
  haveI : NeZero q₁ := ⟨by omega⟩
  haveI : NeZero q₂ := ⟨by omega⟩
  haveI : NeZero (Nat.lcm q₁ q₂) := ⟨Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hχ := bcc_ne_one ψ₁ ψ₂ hp1 hp2 hij
  have key := hH (Nat.lcm q₁ q₂) _ hχ X hX2
  have hsum : ∑ a ∈ R, ψ₁ (a : ZMod q₁) * (starRingEnd ℂ) (ψ₂ (a : ZMod q₂)) =
      ∑ p ∈ R, (DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) ψ₁ *
        star (DirichletCharacter.changeLevel (Nat.dvd_lcm_right q₁ q₂) ψ₂))
          (p : ZMod (Nat.lcm q₁ q₂)) :=
    Finset.sum_congr rfl (fun a _ => bcc_apply ψ₁ ψ₂ a)
  show ‖∑ a ∈ R, ψ₁ (a : ZMod q₁) * (starRingEnd ℂ) (ψ₂ (a : ZMod q₂))‖ ≤ _
  rw [hsum]
  refine key.trans ?_
  have hLle : ((Nat.lcm q₁ q₂ : ℕ) : ℝ) ≤ D ^ 2 := by
    have h1 : Nat.lcm q₁ q₂ ≤ q₁ * q₂ :=
      Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul q₁ q₂)
    have h2 : ((Nat.lcm q₁ q₂ : ℕ) : ℝ) ≤ (q₁ : ℝ) * q₂ := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ q₁ := by positivity
    have h4 : (0 : ℝ) ≤ q₂ := by positivity
    nlinarith
  have hL1 : (1 : ℝ) ≤ (Nat.lcm q₁ q₂ : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hlog : Real.log (3 * (Nat.lcm q₁ q₂ : ℕ) * X) ≤ 3 * Real.log (3 * D * k₀) := by
    have e3 : 3 * Real.log (3 * D * k₀) = Real.log ((3 * D * k₀) ^ 3) := by
      rw [Real.log_pow]; norm_num
    rw [e3]
    refine Real.log_le_log (by positivity) ?_
    have hD1 : 1 ≤ D := by linarith
    have : 3 * ((Nat.lcm q₁ q₂ : ℕ) : ℝ) * X ≤ 3 * D ^ 2 * D := by
      have := mul_le_mul hLle hXD hX0.le (by positivity)
      nlinarith
    have h4 : 3 * D ^ 2 * D ≤ (3 * D * k₀) ^ 3 := by
      have hk3 : (1 : ℝ) ≤ (k₀ : ℝ) ^ 3 := one_le_pow₀ hk0
      have : (3 * D * k₀) ^ 3 = 27 * D ^ 3 * (k₀ : ℝ) ^ 3 := by ring
      rw [this]
      have hD3 : 0 ≤ D ^ 3 := by positivity
      nlinarith
    linarith
  have hCs : 0 ≤ C * Real.sqrt X * Real.log X := by positivity
  calc C * Real.sqrt X * Real.log X * Real.log (3 * (Nat.lcm q₁ q₂ : ℕ) * X)
      ≤ C * Real.sqrt X * Real.log X * (3 * Real.log (3 * D * k₀)) :=
        mul_le_mul_of_nonneg_left hlog hCs
    _ ≤ _ := by
        have h0 : 0 ≤ C * Real.sqrt X * Real.log (3 * D * k₀) := by positivity
        have := mul_nonneg (mul_nonneg h0 hlX.le) (sub_nonneg.2 hlX1)
        nlinarith [this]


private theorem few_exceptional_of_bound (C : ℝ) (hC : 0 ≤ C)
    (hH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ x : ℝ, 2 ≤ x →
      ‖∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        C * Real.sqrt x * Real.log x * Real.log (3 * q * x)) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * P.card →
    ((exceptionalChars P D η).ncard : ℝ) ≤ 15 * X / (η ^ 2 * P.card * Real.log X) := by
  classical
  refine ⟨max 1 C, 3, le_max_left _ _, ?_⟩
  intro X hX k₀ hk₀ A _ _ P hP D η hXD hη _ hmain
  have hX2 : 2 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hlX1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  have hlX : 0 < Real.log X := by linarith
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hk0 : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hD0 : 0 < D := by linarith
  have h3Dk : 1 < 3 * D * k₀ := by nlinarith
  have hL : 0 < Real.log (3 * D * k₀) := Real.log_pos h3Dk
  have hφ : (1 : ℝ) ≤ (Nat.totient k₀ : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 hk₀
  set W : ℝ := Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀) with hW
  have hW0 : 0 < W := by positivity
  set N : ℝ := (P.card : ℝ) with hN
  have hC1 : 1 ≤ max 1 C := le_max_left _ _
  have hCC1 : C ≤ max 1 C := le_max_right _ _
  have hLHS : 10 ^ 4 * max 1 C * (Nat.totient k₀ : ℝ) * W ≥ 10 ^ 4 * 1 * 1 * W := by
    have : 10 ^ 4 * (1 : ℝ) * 1 ≤ 10 ^ 4 * max 1 C * (Nat.totient k₀ : ℝ) := by
      have : (1 : ℝ) * 1 ≤ max 1 C * (Nat.totient k₀ : ℝ) := mul_le_mul hC1 hφ (by norm_num) (by linarith)
      nlinarith
    exact mul_le_mul_of_nonneg_right this hW0.le
  have hη2N : 0 < η ^ 2 * N := by
    have : 0 < 10 ^ 4 * (1 : ℝ) * 1 * W := by positivity
    linarith
  have hNpos : 0 < N := by
    by_contra h
    push_neg at h
    have : η ^ 2 * N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hRHS0 : 0 ≤ 15 * X / (η ^ 2 * N * Real.log X) := by positivity
  by_cases hfin : (exceptionalChars P D η).Finite
  swap
  · rw [Set.Infinite.ncard hfin]
    simpa using hRHS0
  -- the finite case
  set R := (Finset.Iic ⌊X⌋₊).filter Nat.Prime with hR
  have hPR : P ⊆ R := by
    intro p hp
    simp only [hR, Finset.mem_filter, Finset.mem_Iic]
    exact ⟨Nat.le_floor (hP p hp).2.2, (hP p hp).1.1⟩
  set E : ℝ := 3 * C * W with hE
  have hE0 : 0 ≤ E := by positivity
  have hEη : E ≤ η ^ 2 * N / 2 := by
    have h1 : 3 * C * W ≤ 3 * max 1 C * W := by gcongr
    have h2 : 3 * max 1 C * W ≤ 10 ^ 4 * max 1 C * (Nat.totient k₀ : ℝ) * W / 2 := by
      have : 10 ^ 4 * max 1 C * (Nat.totient k₀ : ℝ) * W / 2 ≥ 10 ^ 4 * max 1 C * 1 * W / 2 := by
        have : 10 ^ 4 * max 1 C * 1 ≤ 10 ^ 4 * max 1 C * (Nat.totient k₀ : ℝ) := by gcongr
        have := mul_le_mul_of_nonneg_right this hW0.le
        linarith
      have : 3 * max 1 C * W ≤ 10 ^ 4 * max 1 C * 1 * W / 2 := by
        have := mul_nonneg (by linarith : (0:ℝ) ≤ max 1 C) hW0.le
        nlinarith
      linarith
    have h3 : 10 ^ 4 * max 1 C * (Nat.totient k₀ : ℝ) * W ≤ η ^ 2 * N := hmain
    linarith
  have key := ls_count η P R hPR hfin.toFinset (fun i a => i.2 (a : ZMod i.1)) E hE0 ?_ ?_ ?_ hη.le
  · -- conclude
    have hcardR : (R.card : ℝ) ≤ 15 / 2 * X / Real.log X := pi_bound X hX2
    have hF0 : (0 : ℝ) ≤ hfin.toFinset.card := Nat.cast_nonneg _
    have hnc : (exceptionalChars P D η).ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
    rw [hnc, le_div_iff₀ (by positivity)]
    have h1 : (hfin.toFinset.card : ℝ) * (η ^ 2 * N / 2) ≤ R.card := by
      refine le_trans ?_ key
      exact mul_le_mul_of_nonneg_left (by linarith) hF0
    have h2 : (R.card : ℝ) * Real.log X ≤ 15 / 2 * X := by
      have := mul_le_mul_of_nonneg_right hcardR hlX.le
      rwa [div_mul_cancel₀ _ hlX.ne'] at this
    have h3 := mul_le_mul_of_nonneg_right h1 hlX.le
    nlinarith
  · intro i hi a ha
    exact DirichletCharacter.norm_le_one _ _
  · intro i hi j hj hij
    rw [Set.Finite.mem_toFinset] at hi hj
    obtain ⟨q₁, ψ₁⟩ := i
    obtain ⟨q₂, ψ₂⟩ := j
    obtain ⟨hq1, hq1D, hp1, -⟩ := hi
    obtain ⟨hq2, hq2D, hp2, -⟩ := hj
    exact offdiag C hC hH X D k₀ hX2 hlX1 hXD hk0 q₁ q₂ ψ₁ ψ₂ hq1 hq1D hp1 hq2 hq2D hp2 hij
  · intro i hi
    rw [Set.Finite.mem_toFinset] at hi
    exact hi.2.2.2

private noncomputable def p186_S {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, χ (p : ZMod q)

private lemma p186_small {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (y : ℝ) (hy : y < 8) :
    ‖p186_S χ y‖ ≤ 4 := by
  unfold p186_S
  have hsub : (Finset.Iic ⌊y⌋₊).filter Nat.Prime ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_Iic] at hr
    have h8 : ⌊y⌋₊ < 8 := (Nat.floor_lt' (by norm_num)).mpr hy
    have hr7 : r ≤ 7 := by omega
    obtain ⟨_, hp⟩ := hr
    interval_cases r <;> simp_all <;> norm_num at hp
  calc ‖∑ p ∈ (Finset.Iic ⌊y⌋₊).filter Nat.Prime, χ (p : ZMod q)‖
      ≤ ∑ p ∈ (Finset.Iic ⌊y⌋₊).filter Nat.Prime, ‖χ (p : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ (Finset.Iic ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) :=
        Finset.sum_le_sum (fun p _ => DirichletCharacter.norm_le_one _ _)
    _ = (((Finset.Iic ⌊y⌋₊).filter Nat.Prime).card : ℝ) := by simp
    _ ≤ 4 := by
        have := Finset.card_le_card hsub
        have h4 : ({2, 3, 5, 7} : Finset ℕ).card = 4 := by decide
        rw [h4] at this
        exact_mod_cast this

private lemma p186_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) (hx : 4 ≤ x) :
    p186_S χ x = p186_S χ (x / 2) +
      ∑ r ∈ (Finset.range (⌊x⌋₊ + 1)).filter
        (fun r : ℕ => Nat.Prime r ∧ x / 2 < (r : ℝ) ∧ (r : ℝ) ≤ x), χ (r : ZMod q) := by
  have hfl : ⌊x / 2⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor (by linarith)
  have hx0 : 0 ≤ x := by linarith
  have hx20 : 0 ≤ x / 2 := by linarith
  unfold p186_S
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Iic ⌊x⌋₊).filter Nat.Prime)
    (fun r => r ≤ ⌊x / 2⌋₊)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext r
    simp only [Finset.mem_filter, Finset.mem_Iic]
    constructor
    · rintro ⟨⟨_, h⟩, h2⟩
      exact ⟨h2, h⟩
    · rintro ⟨h2, h⟩
      exact ⟨⟨h2.trans hfl, h⟩, h2⟩
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext r
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, hp⟩, h2⟩
      have h3 : (r : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp h1
      have h4 : x / 2 < (r : ℝ) := by
        have : ⌊x / 2⌋₊ < r := by omega
        exact (Nat.floor_lt hx20).mp this
      exact ⟨by omega, hp, h4, h3⟩
    · rintro ⟨h1, hp, h4, h3⟩
      refine ⟨⟨(Nat.le_floor_iff hx0).mpr h3, hp⟩, ?_⟩
      intro h
      have : (r : ℝ) ≤ x / 2 := (Nat.le_floor_iff hx20).mp h
      linarith

private lemma p186_geo {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hB : ∀ x : ℝ, 4 ≤ x →
      ‖∑ r ∈ (Finset.range (⌊x⌋₊ + 1)).filter
        (fun r : ℕ => Nat.Prime r ∧ x / 2 < (r : ℝ) ∧ (r : ℝ) ≤ x), χ (r : ZMod q)‖ ≤
        C₀ * Real.sqrt x * Real.log ((q : ℝ) * x)) :
    ∀ x : ℝ, 4 ≤ x → ‖p186_S χ x‖ ≤ 4 * C₀ * Real.sqrt x * Real.log ((q : ℝ) * x) + 4 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  intro x
  induction' h : ⌊x⌋₊ using Nat.strong_induction_on with n ih generalizing x
  intro hx
  have hlogpos : 0 ≤ Real.log ((q : ℝ) * x) :=
    Real.log_nonneg (by nlinarith)
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  by_cases hx8 : x < 8
  · have := p186_small χ x hx8
    have h0 : 0 ≤ 4 * C₀ * Real.sqrt x * Real.log ((q : ℝ) * x) := by positivity
    linarith
  · push_neg at hx8
    have hlt : ⌊x / 2⌋₊ < n := by
      rw [← h]
      have h1 : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
      have h2 : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
      have : (⌊x / 2⌋₊ : ℝ) < ⌊x⌋₊ := by linarith
      exact_mod_cast this
    have IH := ih _ hlt (x / 2) rfl (by linarith)
    have hsp := p186_split χ x hx
    have hbl := hB x hx
    have hnorm : ‖p186_S χ x‖ ≤ ‖p186_S χ (x / 2)‖ + C₀ * Real.sqrt x * Real.log ((q : ℝ) * x) := by
      rw [hsp]
      exact (norm_add_le _ _).trans (by linarith)
    have hsq : Real.sqrt (x / 2) ≤ 3 / 4 * Real.sqrt x := by
      rw [Real.sqrt_le_left (by positivity)]
      · have : (3 / 4 * Real.sqrt x) ^ 2 = 9 / 16 * x := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
        nlinarith
    have hsq0 : 0 ≤ Real.sqrt (x / 2) := Real.sqrt_nonneg _
    have hlog : Real.log ((q : ℝ) * (x / 2)) ≤ Real.log ((q : ℝ) * x) := by
      apply Real.log_le_log (by positivity)
      nlinarith
    have e1 : 4 * C₀ * Real.sqrt (x / 2) * Real.log ((q : ℝ) * (x / 2)) ≤
        4 * C₀ * Real.sqrt (x / 2) * Real.log ((q : ℝ) * x) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have e2 : 4 * C₀ * Real.sqrt (x / 2) * Real.log ((q : ℝ) * x) ≤
        4 * C₀ * (3 / 4 * Real.sqrt x) * Real.log ((q : ℝ) * x) := by
      apply mul_le_mul_of_nonneg_right _ hlogpos
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith

private theorem p186_bridge (hGRH : GRHStatement) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ x : ℝ, 2 ≤ x →
      ‖∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        C * Real.sqrt x * Real.log x * Real.log (3 * q * x) := by
  have hDG : NearCubicPrimality.DirichletGRH := hGRH
  obtain ⟨C₀, hC₀pos, hC⟩ := NearCubicPrimality.uniform_character_prime_count hDG
  refine ⟨4 * C₀ + 8, by positivity, ?_⟩
  intro q _ χ hχ x hx2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hB : ∀ y : ℝ, 4 ≤ y →
      ‖∑ r ∈ (Finset.range (⌊y⌋₊ + 1)).filter
        (fun r : ℕ => Nat.Prime r ∧ y / 2 < (r : ℝ) ∧ (r : ℝ) ≤ y), χ (r : ZMod q)‖ ≤
        C₀ * Real.sqrt y * Real.log ((q : ℝ) * y) := by
    intro y hy
    have h := hC q χ y hy
    simpa [if_neg hχ] using h
  have hgeo := p186_geo χ C₀ hC₀pos.le hB
  have hs1 : 1 ≤ Real.sqrt x := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ x by linarith)
  have hl2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlog2 := Real.log_two_gt_d9
  have hl : 1 / 2 ≤ Real.log x := by linarith
  have hL1 : 1 ≤ Real.log (3 * q * x) := by
    have h6 : Real.exp 1 ≤ 3 * (q : ℝ) * x := by
      have := Real.exp_one_lt_d9
      nlinarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h6
  have hLle : Real.log ((q : ℝ) * x) ≤ Real.log (3 * q * x) := by
    apply Real.log_le_log (by positivity)
    nlinarith
  have hP : 1 / 2 ≤ Real.sqrt x * Real.log x * Real.log (3 * q * x) := by
    have h1 : 1 / 2 ≤ Real.sqrt x * Real.log x := by nlinarith
    nlinarith
  have hs0 : 0 ≤ Real.sqrt x := by linarith
  change ‖p186_S χ x‖ ≤ _
  by_cases hx4 : x < 4
  · have := p186_small χ x (by linarith)
    have h0 : 0 ≤ 4 * C₀ * (Real.sqrt x * Real.log x * Real.log (3 * q * x)) := by
      have : 0 ≤ Real.sqrt x * Real.log x * Real.log (3 * q * x) := by linarith
      positivity
    nlinarith
  · push_neg at hx4
    have hg := hgeo x hx4
    have hl1 : 1 ≤ Real.log x := by
      have h4 : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx4
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have hsL : 0 ≤ Real.sqrt x * Real.log (3 * q * x) := by positivity
    have e1 : Real.sqrt x * Real.log ((q : ℝ) * x) ≤ Real.sqrt x * Real.log (3 * q * x) :=
      mul_le_mul_of_nonneg_left hLle hs0
    have e2 : Real.sqrt x * Real.log (3 * q * x) ≤
        Real.sqrt x * Real.log x * Real.log (3 * q * x) := by nlinarith
    nlinarith


private theorem p186_few_exceptional_main (hGRH : GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * P.card →
    ((exceptionalChars P D η).ncard : ℝ) ≤ 15 * X / (η ^ 2 * P.card * Real.log X) := by
  obtain ⟨C, hC, hH⟩ := p186_bridge hGRH
  exact few_exceptional_of_bound C hC hH

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_few_exceptional (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, ABCarmichael.IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * P.card →
    ((ABCarmichael.exceptionalChars P D η).ncard : ℝ) ≤ 15 * X / (η ^ 2 * P.card * Real.log X) :=
  ABCarmichael.p186_few_exceptional_main hGRH
