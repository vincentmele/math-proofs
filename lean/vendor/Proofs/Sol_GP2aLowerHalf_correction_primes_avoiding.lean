/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.correction_primes_avoiding`, Prove2Me theorem 4d276033-4290-5074-b2f8-2b5fb10a8e08
  https://prove2.me/theorems/4d276033-4290-5074-b2f8-2b5fb10a8e08
Submission 061a8eb2-0a3b-4e0b-9f55-0671683228e7 by vincentmele,
  submitted 2026-12-27 13:24 UTC, accepted 2026-12-27 13:26 UTC.
Statement by vincentmele, published 2026-12-27 02:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_correction_primes_avoiding`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_NearCubicPrimality_uniform_character_prime_count
import Theorems.Thm_ABCarmichael_p186cq_window
import Theorems.Thm_ABCarmichael_p186cq_Q_lower
import Theorems.Thm_ABCarmichael_p186cq_Q_small
import Theorems.Thm_GP2aLowerHalf_p244f_select_avoid
open Real Filter
open scoped Topology

namespace GP2aLowerHalf
open ABCarmichael ABCarmichaelOmega

private lemma p244f_phase_norm (θ : ℝ) : ‖phase θ‖ = 1 := by
  have : (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [phase, this, Complex.norm_exp_ofReal_mul_I]

private lemma p244f_phase_cont : Continuous phase := by
  unfold phase
  fun_prop

private lemma p244f_mean (Qs : Finset ℕ) (z : ℕ → ℂ) (hz : ∀ q ∈ Qs, ‖z q‖ ≤ 1)
    (hsum : ‖∑ q ∈ Qs, z q‖ ≤ 0.008 * Qs.card) :
    ∑ q ∈ Qs, ‖(1 + z q) / 2‖ ≤ 0.71 * Qs.card := by
  have hsq : ∀ q ∈ Qs, ‖(1 + z q) / 2‖ ^ 2 ≤ (1 + (z q).re) / 2 := by
    intro q hq
    have h1 := hz q hq
    have h2 : ‖z q‖ ^ 2 = (z q).re * (z q).re + (z q).im * (z q).im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have h3 : ‖(1 + z q) / 2‖ ^ 2 = ((1 + (z q).re) * (1 + (z q).re) + (z q).im * (z q).im) / 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im]
      norm_num [Complex.normSq_apply]
      ring
    rw [h3]
    have : ‖z q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z q)]
    nlinarith
  have hre : (∑ q ∈ Qs, z q).re ≤ 0.008 * Qs.card := (Complex.re_le_norm _).trans hsum
  rw [Complex.re_sum] at hre
  have hc0 : (0 : ℝ) ≤ Qs.card := Nat.cast_nonneg _
  have h1 : (∑ q ∈ Qs, ‖(1 + z q) / 2‖) ^ 2 ≤ (Qs.card : ℝ) * ∑ q ∈ Qs, ‖(1 + z q) / 2‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h2 : ∑ q ∈ Qs, ‖(1 + z q) / 2‖ ^ 2 ≤ ∑ q ∈ Qs, (1 + (z q).re) / 2 := Finset.sum_le_sum hsq
  have h3 : ∑ q ∈ Qs, (1 + (z q).re) / 2 = (Qs.card + ∑ q ∈ Qs, (z q).re) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]; simp
  have h4 : (∑ q ∈ Qs, ‖(1 + z q) / 2‖) ^ 2 ≤ (0.71 * (Qs.card : ℝ)) ^ 2 := by
    calc _ ≤ (Qs.card : ℝ) * ∑ q ∈ Qs, ‖(1 + z q) / 2‖ ^ 2 := h1
      _ ≤ (Qs.card : ℝ) * ((Qs.card + ∑ q ∈ Qs, (z q).re) / 2) := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hc0
      _ ≤ (Qs.card : ℝ) * ((Qs.card + 0.008 * Qs.card) / 2) := by
          apply mul_le_mul_of_nonneg_left _ hc0; linarith
      _ ≤ _ := by nlinarith
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg (fun q _ => norm_nonneg _))
    (by positivity) (by norm_num)).mp h4

private theorem p244f_main (hGRH : GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * P.card →
    ∀ κ : ℕ, 1 ≤ κ → 18 * (κ : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ F : Finset ℕ, (∀ q ∈ F, q.Prime) →
      61 * (κ : ℝ) * (F.card : ℝ) * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∀ w : (Σ f : ℕ, DirichletCharacter ℂ f) → ℝ → ℝ,
      (∀ x ∈ {x | x ∈ exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
        ContinuousOn (w x) (Set.Icc 0 1) ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x θ) →
    ∃ qs : Fin κ → ℕ, Function.Injective qs ∧
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ F) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ᶠ x ∈ {x | x ∈ exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
          (∫ θ in (0 : ℝ)..1,
            w x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖) ≤
        3 / 2 * (0.71 : ℝ) ^ κ *
          ∑ᶠ x ∈ {x | x ∈ exceptionalChars P D η ∧ ¬ x.1 ∣ k₀}, (∫ θ in (0 : ℝ)..1, w x θ) := by
  classical
  have hGRH' : NearCubicPrimality.DirichletGRH := by
    unfold NearCubicPrimality.DirichletGRH; unfold GRHStatement at hGRH; exact hGRH
  obtain ⟨C, hC0, hCm⟩ := NearCubicPrimality.uniform_character_prime_count hGRH'
  have hB40 : (40 : ℝ) ≤ 40 + 8 * C := by linarith
  refine ⟨max 1 (40 + 8 * C), 100, le_max_left _ _, ?_⟩
  intro X hX k₀ hk₀ A hAne hAunit P hP D η hXD hη0 hη3 hmain k hk hkX F hFp hFX rel hsymm hdeg w hw
  have hBC1 : 40 + 8 * C ≤ max 1 (40 + 8 * C) := le_max_right _ _
  have hX100 : 100 ≤ X := hX
  haveI : NeZero k₀ := ⟨by omega⟩
  have hX0 : 0 < X := by linarith
  have hk0 : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hD100 : 100 ≤ D := by linarith
  have hl1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  have hl0 : 0 < Real.log X := by linarith
  have hΦ0 : (0 : ℝ) < (Nat.totient k₀ : ℝ) := by exact_mod_cast Nat.totient_pos.2 hk₀
  have hL0 : 0 < Real.log (3 * D * k₀) := Real.log_pos (by nlinarith)
  have hN2X : (P.card : ℝ) ≤ 2 * X := by
    have hsub : P ⊆ Finset.range (⌊X⌋₊ + 1) := by
      intro p hp
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.le_floor (hP p hp).2.2)
    have h1 : P.card ≤ ⌊X⌋₊ + 1 := by
      simpa using Finset.card_le_card hsub
    have h2 : (P.card : ℝ) ≤ (⌊X⌋₊ : ℝ) + 1 := by exact_mod_cast h1
    have h3 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0.le
    linarith
  set A' : Finset (ZMod k₀) := (Finset.univ : Finset (ZMod k₀)).filter (fun t => t ∈ A) with hA'
  have hA'mem : ∀ t, t ∈ A' ↔ t ∈ A := by intro t; simp [hA']
  have hA'unit : ∀ t ∈ A', IsUnit t := fun t ht => hAunit t ((hA'mem t).1 ht)
  have hA'card : 1 ≤ A'.card := by
    obtain ⟨t, ht⟩ := hAne
    exact Finset.card_pos.2 ⟨t, (hA'mem t).2 ht⟩
  set W : Finset ℕ := (Finset.range (⌊X⌋₊ + 1)).filter
    (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X) with hW
  set Q : Finset ℕ := W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A') with hQ
  have hQmem : ∀ q : ℕ, q ∈ Q ↔
      (IsAdmissible k₀ A q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X) := by
    intro q
    simp only [hQ, hW, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.lt_add_one_iff, hA'mem, IsAdmissible]
    constructor
    · rintro ⟨⟨-, hpr, h1, h2⟩, h3⟩
      refine ⟨⟨hpr, ?_, h3⟩, h1, h2⟩
      intro hdvd
      have hu := hAunit _ h3
      rw [ZMod.isUnit_iff_coprime] at hu
      exact hpr.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hu hdvd)
    · rintro ⟨⟨hpr, -, h3⟩, h1, h2⟩
      refine ⟨⟨?_, hpr, h1, h2⟩, h3⟩
      exact Nat.le_floor (by linarith)
  have hdy : ∀ (M : ℕ) [NeZero M] (ξ : DirichletCharacter ℂ M) (x : ℝ), 4 ≤ x →
      ‖∑ r ∈ (Finset.range (⌊x⌋₊ + 1)).filter
          (fun r : ℕ => Nat.Prime r ∧ x / 2 < (r : ℝ) ∧ (r : ℝ) ≤ x), ξ (r : ZMod M) -
        (if ξ = 1 then ((∫ v in x / 2..x, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt x * Real.log ((M : ℝ) * x) := by
    intro M _ ξ x hx
    exact hCm M ξ x hx
  have hwin : ∀ (M : ℕ) [NeZero M] (ξ : DirichletCharacter ℂ M),
      ‖∑ q ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X), ξ (q : ZMod M) -
        (if ξ = 1 then ((∫ v in 0.55 * X..0.95 * X, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
        (40 + 8 * C) * Real.sqrt X * Real.log ((M : ℝ) * X) := by
    intro M _ ξ
    exact p186cq_window C hC0.le ξ (hdy M ξ) X (by linarith)
  have hQlow : 0.399 * (X / Real.log X) * (A'.card : ℝ) ≤ (Nat.totient k₀ : ℝ) * (Q.card : ℝ) :=
    p186cq_Q_lower (40 + 8 * C) (max 1 (40 + 8 * C)) X D η (P.card : ℝ) k₀ A' hA'unit hA'card
      hB40 hBC1 hX100 hXD hη0 hη3 (Nat.cast_nonneg _) hN2X hmain hwin
  have hchar := p186cq_Q_small (40 + 8 * C) (max 1 (40 + 8 * C)) X D η (P.card : ℝ) k₀ A' hA'unit hA'card
      hB40 hBC1 hX100 hXD hη0 hη3 (Nat.cast_nonneg _) hN2X hmain hwin
  have hexc : (exceptionalChars P D η).Finite := by
    have hsub : exceptionalChars P D η ⊆ ⋃ f ∈ ((Finset.Icc 1 ⌊D⌋₊ : Finset ℕ) : Set ℕ),
        Set.range (Sigma.mk f : DirichletCharacter ℂ f → Σ f : ℕ, DirichletCharacter ℂ f) := by
      intro x hx
      obtain ⟨h1, h2, -, -⟩ := hx
      simp only [Set.mem_iUnion]
      refine ⟨x.1, ?_, x.2, rfl⟩
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨h1, Nat.le_floor h2⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun f hf => ?_
    haveI : NeZero f := ⟨by simp at hf; omega⟩
    exact Set.finite_range _
  set Sset : Set (Σ f : ℕ, DirichletCharacter ℂ f) :=
    {x | x ∈ exceptionalChars P D η ∧ ¬ x.1 ∣ k₀} with hSset
  have hSfin : Sset.Finite := hexc.subset (fun x hx => hx.1)
  set Xs := hSfin.toFinset with hXs
  have hphn : ∀ θ : ℝ, ‖phase θ‖ = 1 := p244f_phase_norm
  have hmean : ∀ x ∈ Xs, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∑ q ∈ Q, (fun (x : Σ f : ℕ, DirichletCharacter ℂ f)
      (θ : ℝ) (q : ℕ) => ‖(1 + x.2 ((q : ℕ) : ZMod x.1) * phase θ) / 2‖) x θ q ≤ 0.71 * Q.card := by
    rintro ⟨f, χ⟩ hx θ _
    rw [hXs, Set.Finite.mem_toFinset] at hx
    obtain ⟨⟨h1, h2, h3, -⟩, h5⟩ := hx
    have hsm := hchar f χ h1 h2 h3 h5
    refine p244f_mean Q (fun q => χ (q : ZMod f) * phase θ) (fun q _ => ?_) ?_
    · beta_reduce
      rw [norm_mul, hphn, mul_one]
      exact DirichletCharacter.norm_le_one _ _
    · beta_reduce
      rw [← Finset.sum_mul, norm_mul, hphn, mul_one]
      exact hsm
  have hn : 9 * (k : ℝ) ^ 2 + 6 * k * F.card ≤ 2 * Q.card := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hFc : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    have hXl : 0 < X / Real.log X := div_pos hX0 hl0
    have h1 : 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) ≤ X / Real.log X := by
      rw [le_div_iff₀ hl0]; linarith
    have h1' : 61 * (k : ℝ) * F.card * (Nat.totient k₀ : ℝ) ≤ X / Real.log X := by
      rw [le_div_iff₀ hl0]; linarith
    have hA1 : (1 : ℝ) ≤ A'.card := by exact_mod_cast hA'card
    have h2 : 0.399 * (X / Real.log X) ≤ (Nat.totient k₀ : ℝ) * (Q.card : ℝ) := by
      nlinarith [mul_nonneg hXl.le (sub_nonneg.2 hA1)]
    have h4 : (Nat.totient k₀ : ℝ) * (9 * (k : ℝ) ^ 2 + 6 * k * F.card) ≤
        (Nat.totient k₀ : ℝ) * (2 * Q.card) := by nlinarith
    exact le_of_mul_le_mul_left h4 hΦ0
  have hsymm' : ∀ q ∈ Q, ∀ q' ∈ Q, rel q q' → rel q' q := by
    intro q hq q' hq' h
    obtain ⟨h1, h2, h3⟩ := (hQmem q).1 hq
    obtain ⟨h4, h5, h6⟩ := (hQmem q').1 hq'
    exact hsymm q q' h1 h2 h3 h4 h5 h6 h
  have hdeg' : ∀ q ∈ Q, ∃ s' : Finset ℕ, s'.card ≤ 2 ∧ ∀ q' ∈ Q, q' ≠ q → rel q q' → q' ∈ s' := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := (hQmem q).1 hq
    have hd := hdeg q h1 h2 h3
    set T' : Set ℕ := {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'} with hT'
    have hfin : T'.Finite := by
      refine (Finset.finite_toSet (Finset.range (⌊X⌋₊ + 1))).subset ?_
      intro q' hq'
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.le_floor (by linarith [hq'.2.2.1]))
    refine ⟨hfin.toFinset, ?_, ?_⟩
    · rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hd
    · intro q' hq' hne hr
      rw [Set.Finite.mem_toFinset]
      obtain ⟨h4, h5, h6⟩ := (hQmem q').1 hq'
      exact ⟨h4, h5, h6, hne, hr⟩
  have hwXs : ∀ x ∈ Xs, ContinuousOn (w x) (Set.Icc 0 1) ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x θ := by
    intro x hx
    rw [hXs, Set.Finite.mem_toFinset] at hx
    exact hw x hx
  have hgc : ∀ x ∈ Xs, ∀ q : ℕ, ContinuousOn (fun θ : ℝ =>
      (fun (x : Σ f : ℕ, DirichletCharacter ℂ f) (θ : ℝ) (q : ℕ) =>
        ‖(1 + x.2 ((q : ℕ) : ZMod x.1) * phase θ) / 2‖) x θ q) (Set.Icc 0 1) := by
    intro x _ q
    have hc := p244f_phase_cont
    exact (by fun_prop : Continuous fun θ : ℝ =>
      ‖(1 + x.2 ((q : ℕ) : ZMod x.1) * phase θ) / 2‖).continuousOn
  obtain ⟨qs, hinj, hmem, hrel, hbd⟩ := p244f_select_avoid k hk Q F rel hsymm' hdeg' hn Xs w
    (fun (x : Σ f : ℕ, DirichletCharacter ℂ f) (θ : ℝ) (q : ℕ) =>
      ‖(1 + x.2 ((q : ℕ) : ZMod x.1) * phase θ) / 2‖)
    hwXs hgc (fun _ _ _ => norm_nonneg _) hmean
  refine ⟨qs, hinj, fun j => ⟨((hQmem (qs j)).1 (hmem j).1).1, ((hQmem (qs j)).1 (hmem j).1).2.1, ((hQmem (qs j)).1 (hmem j).1).2.2, (hmem j).2⟩, hrel, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hSfin, finsum_mem_eq_finite_toFinset_sum _ hSfin]
  exact hbd

end GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_correction_primes_avoiding (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, ABCarmichael.IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * P.card →
    ∀ κ : ℕ, 1 ≤ κ → 18 * (κ : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ F : Finset ℕ, (∀ q ∈ F, q.Prime) →
      61 * (κ : ℝ) * (F.card : ℝ) * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, ABCarmichael.IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        ABCarmichael.IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, ABCarmichael.IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | ABCarmichael.IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∀ w : (Σ f : ℕ, DirichletCharacter ℂ f) → ℝ → ℝ,
      (∀ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
        ContinuousOn (w x) (Set.Icc 0 1) ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x θ) →
    ∃ qs : Fin κ → ℕ, Function.Injective qs ∧
      (∀ j, ABCarmichael.IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ F) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
          (∫ θ in (0 : ℝ)..1,
            w x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * ABCarmichaelOmega.phase θ) / 2‖) ≤
        3 / 2 * (0.71 : ℝ) ^ κ *
          ∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ k₀}, (∫ θ in (0 : ℝ)..1, w x θ) :=
  GP2aLowerHalf.p244f_main hGRH
