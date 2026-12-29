/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.exact_size_fourier_cauchy`, Prove2Me theorem ad9c5a3d-8ab1-5785-a170-bbf7c9b3a08a
  https://prove2.me/theorems/ad9c5a3d-8ab1-5785-a170-bbf7c9b3a08a
Submission 41084a64-1393-4343-bbf0-3afb47e0c5ec by vincentmele,
  submitted 2026-12-27 02:09 UTC, accepted 2026-12-27 02:11 UTC.
Statement by vincentmele, published 2026-12-26 21:05 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_exact_size_fourier_cauchy`;
  15 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Theorems.Thm_ABCarmichaelOmega_binomial_mode
import Theorems.Thm_ABCarmichaelOmega_p212d_size_integral
import Theorems.Thm_ABCarmichaelOmega_p212d_size_orthogonality
import Theorems.Thm_ABCarmichaelOmega_p212d_class_c
import Theorems.Thm_GP2aLowerHalf_central_binomial_lower
import Theorems.Thm_GP2aLowerHalf_cauchy_bound_size
import Theorems.Thm_GP2aLowerHalf_p244a_coeff_integral
open ABCarmichael

namespace ABCarmichaelOmega

private lemma p244a_cont_phase : Continuous phase := by
  show Continuous fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma p244a_norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := by
  have : phase θ = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
    unfold phase; congr 1; push_cast; ring
  rw [this]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma p244a_cont_F {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) {L : ℕ}
    (ϑ : DirichletCharacter ℂ L) :
    Continuous fun θ : ℝ =>
      (∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * phase θ) + ((1 - ρ : ℝ) : ℂ))) *
        ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * phase θ) / 2) := by
  have hp := p244a_cont_phase
  refine Continuous.mul (continuous_finset_prod _ fun p _ => ?_)
    (continuous_finset_prod _ fun j _ => ?_)
  · exact (continuous_const.mul (continuous_const.mul hp)).add continuous_const
  · exact (continuous_const.add (continuous_const.mul hp)).div_const _

private lemma p244a_cont_g {k : ℕ} (P : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ)
    (x : Σ f : ℕ, DirichletCharacter ℂ f) :
    Continuous fun θ : ℝ => poolWeight P ρ x θ *
      ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖ := by
  have hp := p244a_cont_phase
  refine Continuous.mul ?_ (continuous_finset_prod _ fun j _ => ?_)
  · show Continuous fun θ : ℝ =>
      ∏ p ∈ P, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * x.2 (p : ZMod x.1) * phase θ‖
    exact continuous_finset_prod _ fun p _ =>
      (continuous_const.add (continuous_const.mul hp)).norm
  · exact ((continuous_const.add (continuous_const.mul hp)).div_const _).norm

private lemma p244a_int_le_int (R : ℕ) (G : ℝ → ℂ) (H : ℝ → ℝ) (hGc : Continuous G)
    (hHc : Continuous H) (hG : ∀ θ, ‖G θ‖ ≤ H θ) :
    ‖∫ θ in (0 : ℝ)..1, phase (-(R : ℝ) * θ) * G θ‖ ≤ ∫ θ in (0 : ℝ)..1, H θ := by
  have hphc : Continuous fun θ : ℝ => phase (-(R : ℝ) * θ) :=
    p244a_cont_phase.comp (by fun_prop)
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
  · exact ((hphc.mul hGc).norm).intervalIntegrable _ _
  · exact hHc.intervalIntegrable _ _
  · intro θ _
    show ‖phase (-(R : ℝ) * θ) * G θ‖ ≤ H θ
    rw [norm_mul, p244a_norm_phase, one_mul]
    exact hG θ

private lemma p244a_sigma_inj {L : ℕ} [NeZero L] (ϑ₁ ϑ₂ : DirichletCharacter ℂ L)
    (h : (⟨ϑ₁.conductor, ϑ₁.primitiveCharacter⟩ : Σ f : ℕ, DirichletCharacter ℂ f) =
      ⟨ϑ₂.conductor, ϑ₂.primitiveCharacter⟩) : ϑ₁ = ϑ₂ := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  have gen : ∀ (a b : ℕ) (ψ₁ : DirichletCharacter ℂ a) (ψ₂ : DirichletCharacter ℂ b)
      (h₁ : a ∣ L) (h₂ : b ∣ L), a = b → HEq ψ₁ ψ₂ →
      DirichletCharacter.changeLevel h₁ ψ₁ = DirichletCharacter.changeLevel h₂ ψ₂ := by
    intro a b ψ₁ ψ₂ h₁ h₂ hab hψ
    subst hab
    cases hψ
    rfl
  calc ϑ₁ = DirichletCharacter.changeLevel ϑ₁.conductor_dvd_level ϑ₁.primitiveCharacter :=
        (DirichletCharacter.changeLevel_primitiveCharacter ϑ₁).symm
    _ = DirichletCharacter.changeLevel ϑ₂.conductor_dvd_level ϑ₂.primitiveCharacter :=
        gen _ _ _ _ _ _ h1 h2
    _ = ϑ₂ := DirichletCharacter.changeLevel_primitiveCharacter ϑ₂

private lemma p244a_prim_ne_one {L : ℕ} [NeZero L] (ϑ : DirichletCharacter ℂ L) (h : ϑ ≠ 1) :
    ϑ.primitiveCharacter ≠ 1 := by
  intro h1
  apply h
  calc ϑ = DirichletCharacter.changeLevel ϑ.conductor_dvd_level ϑ.primitiveCharacter :=
        (DirichletCharacter.changeLevel_primitiveCharacter ϑ).symm
    _ = 1 := by rw [h1]; exact DirichletCharacter.changeLevel_one ϑ.conductor_dvd_level

private lemma p244a_exc_finite (P : Finset ℕ) (D η : ℝ) : (exceptionalChars P D η).Finite := by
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

private lemma p244a_card_le (L : ℕ) [NeZero L] (T : Finset (DirichletCharacter ℂ L)) :
    (T.card : ℝ) ≤ (Nat.totient L : ℝ) := by
  have h1 : T.card ≤ Fintype.card (DirichletCharacter ℂ L) := Finset.card_le_univ T
  have h2 : Fintype.card (DirichletCharacter ℂ L) = Nat.totient L := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ L
  exact_mod_cast h1.trans h2.le

private lemma p244a_inv_cast (L : ℕ) (g u v : ℤ) (huv : u * g + v * L = 1) :
    ((g * u : ℤ) : ZMod L) = 1 := by
  have h := congrArg (Int.cast : ℤ → ZMod L) huv
  push_cast at h
  have hL : ((L : ℕ) : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff L L).2 dvd_rfl
  rw [hL, mul_zero, add_zero] at h
  push_cast
  rw [mul_comm]; exact h

private lemma p244a_one_term {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) (L : ℕ) (R : ℕ)
    (hcop : ∀ p ∈ P', Nat.Coprime p L) (hcopq : ∀ j, Nat.Coprime (qs j) L) :
    (∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
        if B.card + K.card = R then
          ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ L) ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod L)
        else 0) = (subsetProductSizeProb P' qs ρ 1 0 R : ℂ) := by
  classical
  unfold subsetProductSizeProb
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun K _ => ?_
  have hn : Nat.Coprime ((∏ p ∈ B, p) * ∏ j ∈ K, qs j) L :=
    Nat.Coprime.mul_left
      (Nat.Coprime.prod_left fun p hp => hcop p (Finset.mem_powerset.1 hB hp))
      (Nat.Coprime.prod_left fun j _ => hcopq j)
  have hu : IsUnit ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod L) :=
    (ZMod.isUnit_iff_coprime _ L).2 hn
  have hz : (((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod 1) = ((0 : ℤ) : ZMod 1) :=
    Subsingleton.elim _ _
  rw [MulChar.one_apply hu]
  by_cases hs : B.card + K.card = R
  · rw [if_pos hs, if_pos (And.intro hz hs), mul_one]
  · simp [hs]

/-- class (a): the main term, from the mode of the binomial law and the central binomial coefficient -/
private lemma p244a_main_term {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hmn : m < P'.card) (ρ : ℝ) (hρ : ρ = (m : ℝ) / P'.card) :
    3 / (20 * ((k : ℝ) + 1) * Real.sqrt m) ≤
      subsetProductSizeProb P' qs ρ 1 0 (m + k / 2) := by
  classical
  have hcard0 : (0 : ℝ) < P'.card := by exact_mod_cast (by omega : 0 < P'.card)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hcard0]; exact_mod_cast hmn.le
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  have hb : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hsq : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hsq' : Real.sqrt m ≠ 0 := hsq.ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hBsum : ∑ B ∈ P'.powerset,
      (if B.card = m then ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) else 0) =
      (P'.card.choose m : ℝ) * ρ ^ m * (1 - ρ) ^ (P'.card - m) := by
    rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
    calc ∑ B ∈ P'.powersetCard m, ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card)
        = ∑ B ∈ P'.powersetCard m, ρ ^ m * (1 - ρ) ^ (P'.card - m) :=
          Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.1 hB).2]
      _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
  have hKsum : ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
      (if K.card = k / 2 then (1 / 2 : ℝ) ^ k else 0) =
      (k.choose (k / 2) : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbm := ABCarmichaelOmega.binomial_mode P'.card m hm hmn
  rw [← hρ] at hbm
  have hcen : (1 : ℝ) / ((k : ℝ) + 1) ≤ (k.choose (k / 2) : ℝ) * (1 / 2 : ℝ) ^ k := by
    have h := GP2aLowerHalf.central_binomial_lower k
    have h2 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc (1 : ℝ) / ((k : ℝ) + 1) = ((2 : ℝ) ^ k / ((k : ℝ) + 1)) * (1 / 2 : ℝ) ^ k := by
          rw [div_mul_eq_mul_div, h2]
      _ ≤ _ := mul_le_mul_of_nonneg_right h hb
  have hA0 : 0 ≤ (P'.card.choose m : ℝ) * ρ ^ m * (1 - ρ) ^ (P'.card - m) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 _)) (pow_nonneg h1ρ _)
  have hK0 : 0 ≤ (k.choose (k / 2) : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
  have hprod : 3 / (20 * ((k : ℝ) + 1) * Real.sqrt m) ≤
      ((P'.card.choose m : ℝ) * ρ ^ m * (1 - ρ) ^ (P'.card - m)) *
        ((k.choose (k / 2) : ℝ) * (1 / 2 : ℝ) ^ k) := by
    calc 3 / (20 * ((k : ℝ) + 1) * Real.sqrt m)
        = 3 / (20 * Real.sqrt m) * (1 / ((k : ℝ) + 1)) := by
          first | ring1 | field_simp
      _ ≤ _ := mul_le_mul hbm hcen (by positivity) hA0
  unfold subsetProductSizeProb
  calc 3 / (20 * ((k : ℝ) + 1) * Real.sqrt m)
      ≤ ((P'.card.choose m : ℝ) * ρ ^ m * (1 - ρ) ^ (P'.card - m)) *
        ((k.choose (k / 2) : ℝ) * (1 / 2 : ℝ) ^ k) := hprod
    _ = (∑ B ∈ P'.powerset,
          (if B.card = m then ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) else 0)) *
        (∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
          (if K.card = k / 2 then (1 / 2 : ℝ) ^ k else 0)) := by rw [hBsum, hKsum]
    _ = ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
          (if B.card = m ∧ K.card = k / 2 then
            ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k else 0) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun K _ => ?_
        by_cases h1 : B.card = m <;> by_cases h2 : K.card = k / 2 <;> simp [h1, h2]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun K _ => ?_
        by_cases h : B.card = m ∧ K.card = k / 2
        · obtain ⟨h1, h2⟩ := h
          have hs : B.card + K.card = m + k / 2 := by omega
          have hz : (((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod 1) = ((0 : ℤ) : ZMod 1) :=
            Subsingleton.elim _ _
          exact le_of_eq (by rw [if_pos (And.intro h1 h2), if_pos (And.intro hz hs)])
        · rw [if_neg h]
          exact ite_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg h1ρ _)) hb) le_rfl

@[to_additive p244a_sum_reindex]
private lemma p244a_reindex {M : Type*} [CommMonoid M] (P' : Finset ℕ) (f : ℕ → M) :
    ∏ i : Fin P'.card, f ((P'.equivFin.symm i : {x // x ∈ P'}) : ℕ) = ∏ p ∈ P', f p := by
  rw [← Finset.prod_coe_sort P' f]
  exact Fintype.prod_equiv P'.equivFin.symm _ _ (fun _ => rfl)

private lemma p244a_norm_eq_one {L : ℕ} (ϑ : DirichletCharacter ℂ L) (p : ℕ) (hp : Nat.Coprime p L) :
    ‖ϑ (p : ZMod L)‖ = 1 := by
  have h : IsUnit (p : ZMod L) := (ZMod.isUnit_iff_coprime p L).2 hp
  have := ϑ.unit_norm_eq_one h.unit
  simpa using this

/-- class (b): the Cauchy bound for a non-trivial `ϑ` whose primitive character is not exceptional -/
private lemma p244a_class_b {κ : ℕ} (P P' : Finset ℕ) (hPP : P' ⊆ P) (qs : Fin κ → ℕ) (L : ℕ) [NeZero L]
    (D η ρ : ℝ) (hη : 0 < η) (hη3 : η ≤ 1 / 3) (hρ0 : 0 < ρ) (hρη : ρ ≤ η) (hρ4 : ρ ≤ 1 / 4)
    (m : ℕ) (hm : (m : ℝ) = ρ * P'.card) (hn : 1 ≤ P'.card) (hLD : (L : ℝ) ≤ D)
    (hsum : η * P.card + ((P \ P').card : ℝ) ≤ 3 * η * P'.card)
    (hcop : ∀ p ∈ P', Nat.Coprime p L) (ϑ : DirichletCharacter ℂ L)
    (hnot : (⟨ϑ.conductor, ϑ.primitiveCharacter⟩ : Σ f : ℕ, DirichletCharacter ℂ f) ∉
      ABCarmichael.exceptionalChars P D η) :
    ‖∫ θ in (0 : ℝ)..1, phase (-((m + κ / 2 : ℕ) : ℝ) * θ) *
        ((∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * phase θ) + ((1 - ρ : ℝ) : ℂ))) *
          ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * phase θ) / 2))‖ ≤
      (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
        Real.exp (4 / 3 * ρ * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * P'.card)) := by
  classical
  have hc0 : 0 < ϑ.conductor := Nat.pos_of_ne_zero ϑ.conductor_ne_zero
  have hcL : ϑ.conductor ≤ L :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) ϑ.conductor_dvd_level
  have hlt : ‖∑ p ∈ P, ϑ.primitiveCharacter (p : ZMod ϑ.conductor)‖ < η * P.card := by
    by_contra hge
    push_neg at hge
    exact hnot ⟨hc0, le_trans (by exact_mod_cast hcL) hLD, ϑ.primitiveCharacter_isPrimitive, hge⟩
  have hnormle : ∀ p : ℕ, ‖ϑ.primitiveCharacter (p : ZMod ϑ.conductor)‖ ≤ 1 :=
    fun p => DirichletCharacter.norm_le_one _ _
  have hP'sum : ‖∑ p ∈ P', ϑ (p : ZMod L)‖ ≤ η * P.card + (P \ P').card := by
    have h1 : ∀ p ∈ P', ϑ (p : ZMod L) = ϑ.primitiveCharacter (p : ZMod ϑ.conductor) := by
      intro p hp
      have := DirichletCharacter.primitiveCharacter_apply_of_isCoprime ϑ
        (a := (p : ℤ)) (Nat.isCoprime_iff_coprime.2 (hcop p hp))
      simpa using this.symm
    rw [Finset.sum_congr rfl h1]
    have hs := Finset.sum_sdiff hPP (f := fun p : ℕ => ϑ.primitiveCharacter (p : ZMod ϑ.conductor))
    have h2 : ‖∑ p ∈ P \ P', ϑ.primitiveCharacter (p : ZMod ϑ.conductor)‖ ≤ (P \ P').card := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p ∈ P \ P', ‖ϑ.primitiveCharacter (p : ZMod ϑ.conductor)‖
          ≤ ∑ p ∈ P \ P', (1 : ℝ) := Finset.sum_le_sum fun p _ => hnormle p
        _ = (P \ P').card := by simp
    have h3 : (∑ p ∈ P', ϑ.primitiveCharacter (p : ZMod ϑ.conductor)) =
        (∑ p ∈ P, ϑ.primitiveCharacter (p : ZMod ϑ.conductor)) -
          ∑ p ∈ P \ P', ϑ.primitiveCharacter (p : ZMod ϑ.conductor) := by
      rw [← hs]; ring
    rw [h3]
    have h4 := norm_sub_le (∑ p ∈ P, ϑ.primitiveCharacter (p : ZMod ϑ.conductor))
      (∑ p ∈ P \ P', ϑ.primitiveCharacter (p : ZMod ϑ.conductor))
    linarith
  set e : Fin P'.card → ℕ := fun i => ((P'.equivFin.symm i : {x // x ∈ P'}) : ℕ) with he
  set G : Polynomial ℂ :=
    (∏ i : Fin P'.card, (Polynomial.C (1 - (ρ : ℂ)) +
        Polynomial.C ((ρ : ℂ) * ϑ ((e i : ℕ) : ZMod L)) * Polynomial.X)) *
      ∏ j, (Polynomial.C ((1 : ℂ) / 2) *
        (1 + Polynomial.C (ϑ ((qs j : ℕ) : ZMod L)) * Polynomial.X)) with hG
  have hF : ∀ θ : ℝ, (∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * phase θ) + ((1 - ρ : ℝ) : ℂ))) *
        ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * phase θ) / 2) = G.eval (phase θ) := by
    intro θ
    simp only [hG, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    congr 1
    · have := p244a_reindex P' (fun p : ℕ => ((ρ : ℂ) * (ϑ (p : ZMod L) * phase θ) +
        ((1 - ρ : ℝ) : ℂ)))
      rw [← this]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [he]
      push_cast; ring
    · refine Finset.prod_congr rfl fun j _ => ?_
      ring
  have hint : (∫ θ in (0 : ℝ)..1, phase (-((m + κ / 2 : ℕ) : ℝ) * θ) * G.eval (phase θ)) =
      G.coeff (m + κ / 2) := GP2aLowerHalf.p244a_coeff_integral G (m + κ / 2)
  simp_rw [hF]
  rw [hint]
  have hz : ∀ i : Fin P'.card, ‖ϑ ((e i : ℕ) : ZMod L)‖ ≤ 1 := fun i =>
    DirichletCharacter.norm_le_one _ _
  have hζ : ∀ j : Fin κ, ‖ϑ ((qs j : ℕ) : ZMod L)‖ ≤ 1 := fun j =>
    DirichletCharacter.norm_le_one _ _
  have hsum' : ‖∑ i : Fin P'.card, ϑ ((e i : ℕ) : ZMod L)‖ ≤ 3 * η * P'.card := by
    have := p244a_sum_reindex P' (fun p : ℕ => ϑ (p : ZMod L))
    rw [this]
    linarith
  exact GP2aLowerHalf.cauchy_bound_size η hη hη3 P'.card hn κ _ _ hz hζ hsum' ρ hρ0 hρη hρ4 m hm

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_GP2aLowerHalf_exact_size_fourier_cauchy {κ : ℕ} (P P' : Finset ℕ) (hPne : P.Nonempty)
    (hPp : ∀ p ∈ P, p.Prime) (hP' : P' ⊆ P) (qs : Fin κ → ℕ) (hqp : ∀ j, (qs j).Prime)
    (hqinj : Function.Injective qs) (hqP' : ∀ j, qs j ∉ P') (L' : ℕ) (hL' : 1 ≤ L')
    (hcopP' : ∀ p ∈ P', Nat.Coprime p L') (hcopq : ∀ j, Nat.Coprime (qs j) L')
    (D : ℝ) (hD : (L' : ℝ) ≤ D) (η : ℝ) (hη : 0 < η)
    (m : ℕ) (hm : 1 ≤ m) (hmn : m < P'.card) (ρ : ℝ) (hρ : ρ = (m : ℝ) / P'.card)
    (hη3 : η ≤ 1 / 3) (hρη : ρ ≤ η) (hρ4 : ρ ≤ 1 / 4)
    (hsum : η * P.card + ((P \ P').card : ℝ) ≤ 3 * η * P'.card)
    (g : ℤ) (hg : IsCoprime g (L' : ℤ)) :
    (Nat.totient L' : ℝ)⁻¹ *
      (3 / (20 * ((κ : ℝ) + 1) * Real.sqrt m) -
        ((1 - 2 * ρ) ^ (P \ P').card)⁻¹ *
          ∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ x.2 ≠ 1 ∧ x.1 ∣ L'},
            (∫ θ in (0 : ℝ)..1,
              ABCarmichaelOmega.poolWeight P ρ x θ *
                ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * ABCarmichaelOmega.phase θ) / 2‖) -
        (Nat.totient L' : ℝ) *
          ((3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
            Real.exp (4 / 3 * ρ * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * P'.card)))) ≤
      ABCarmichaelOmega.subsetProductSizeProb P' qs ρ L' g (m + κ / 2) := by
  classical
  haveI : NeZero L' := ⟨by omega⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hcR : (0 : ℝ) < P'.card := by exact_mod_cast (by omega : 0 < P'.card)
    exact div_pos hmR hcR
  have hρ1 : ρ ≤ 1 / 2 := by linarith
  have hρ2 : ρ < 1 / 2 := by linarith
  have hmρ : (m : ℝ) = ρ * P'.card := by
    have hcR : (0 : ℝ) < P'.card := by exact_mod_cast (by omega : 0 < P'.card)
    rw [hρ]; field_simp
  have hcpos : 0 < (1 - 2 * ρ) ^ (P \ P').card := pow_pos (by linarith) _
  have hφpos : (0 : ℝ) < Nat.totient L' := by exact_mod_cast Nat.totient_pos.2 (by omega)
  obtain ⟨u, v, huv⟩ := hg
  have hgg : ((g * u : ℤ) : ZMod L') = 1 := ABCarmichaelOmega.p244a_inv_cast L' g u v huv
  have hunit : IsUnit ((u : ℤ) : ZMod L') := by
    refine IsUnit.of_mul_eq_one ((g : ℤ) : ZMod L') ?_
    have h := hgg
    push_cast at h
    rw [mul_comm]; exact h
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = m + κ / 2 := ⟨_, rfl⟩
  rw [← hR]
  have hM := ABCarmichaelOmega.p244a_main_term P' qs m hm hmn ρ hρ
  rw [← hR] at hM
  obtain ⟨Iv, hIv⟩ : ∃ Iv : DirichletCharacter ℂ L' → ℂ, ∀ ϑ, Iv ϑ =
      ∫ θ in (0 : ℝ)..1, ABCarmichaelOmega.phase (-(R : ℝ) * θ) *
        ((∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L') * ABCarmichaelOmega.phase θ) +
            ((1 - ρ : ℝ) : ℂ))) *
          ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L') * ABCarmichaelOmega.phase θ) / 2)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : DirichletCharacter ℂ L' → ℂ, ∀ ϑ,
      S ϑ = ϑ ((u : ℤ) : ZMod L') * Iv ϑ := ⟨_, fun _ => rfl⟩
  have hA : ∀ ϑ : DirichletCharacter ℂ L', Iv ϑ =
      ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin κ)).powerset,
        if B.card + K.card = R then
          ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ κ : ℝ) : ℂ) *
            ϑ ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod L')
        else 0 :=
    fun ϑ => (hIv ϑ).trans (ABCarmichaelOmega.p212d_size_integral P' qs ρ L' ϑ R)
  have hOrth : (Nat.totient L' : ℂ) *
      (ABCarmichaelOmega.subsetProductSizeProb P' qs ρ L' g R : ℂ) = ∑ ϑ, S ϑ := by
    rw [ABCarmichaelOmega.p212d_size_orthogonality P' qs ρ L' g u hgg R]
    refine Finset.sum_congr rfl fun ϑ _ => ?_
    rw [hS, hA]
  have hS1 : S 1 = ((ABCarmichaelOmega.subsetProductSizeProb P' qs ρ 1 0 R : ℝ) : ℂ) := by
    rw [hS, MulChar.one_apply hunit, one_mul, hA]
    exact ABCarmichaelOmega.p244a_one_term P' qs ρ L' R hcopP' hcopq
  let xm : DirichletCharacter ℂ L' → (Σ f : ℕ, DirichletCharacter ℂ f) :=
    fun ϑ => ⟨ϑ.conductor, ϑ.primitiveCharacter⟩
  have h2 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.erase (1 : DirichletCharacter ℂ L'))
    (fun ϑ => xm ϑ ∈ ABCarmichael.exceptionalChars P D η) S
  set Cc := (Finset.univ.erase (1 : DirichletCharacter ℂ L')).filter
    (fun ϑ => xm ϑ ∈ ABCarmichael.exceptionalChars P D η) with hCc
  set Bb := (Finset.univ.erase (1 : DirichletCharacter ℂ L')).filter
    (fun ϑ => ¬ xm ϑ ∈ ABCarmichael.exceptionalChars P D η) with hBb
  have hsum' : (Nat.totient L' : ℂ) *
      (ABCarmichaelOmega.subsetProductSizeProb P' qs ρ L' g R : ℂ) =
      ((ABCarmichaelOmega.subsetProductSizeProb P' qs ρ 1 0 R : ℝ) : ℂ) +
        ∑ ϑ ∈ Cc, S ϑ + ∑ ϑ ∈ Bb, S ϑ := by
    rw [hOrth, ← Finset.add_sum_erase Finset.univ S
      (Finset.mem_univ (1 : DirichletCharacter ℂ L')), hS1, ← h2]
    ring
  -- class (b)
  set τ₂ : ℝ := (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
    Real.exp (4 / 3 * ρ * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * P'.card)) with hτ₂
  have hbϑ : ∀ ϑ ∈ Bb, ‖S ϑ‖ ≤ τ₂ := by
    intro ϑ hϑ
    rw [hS, norm_mul]
    have h1 : ‖ϑ ((u : ℤ) : ZMod L')‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h2' : ‖Iv ϑ‖ ≤ τ₂ := by
      rw [hIv, hR]
      exact ABCarmichaelOmega.p244a_class_b P P' hP' qs L' D η ρ hη hη3 hρ0 hρη hρ4 m hmρ
        (by omega) hD hsum hcopP' ϑ (Finset.mem_filter.1 hϑ).2
    calc ‖ϑ ((u : ℤ) : ZMod L')‖ * ‖Iv ϑ‖ ≤ 1 * ‖Iv ϑ‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2'
  have hb : ‖∑ ϑ ∈ Bb, S ϑ‖ ≤ (Nat.totient L' : ℝ) * τ₂ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ϑ ∈ Bb, ‖S ϑ‖ ≤ ∑ ϑ ∈ Bb, τ₂ := Finset.sum_le_sum hbϑ
      _ = Bb.card * τ₂ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (ABCarmichaelOmega.p244a_card_le L' Bb)
          (by positivity)
  -- class (c)
  obtain ⟨J, hJ⟩ : ∃ J : (Σ f : ℕ, DirichletCharacter ℂ f) → ℝ, ∀ x, J x =
      ∫ θ in (0 : ℝ)..1, ABCarmichaelOmega.poolWeight P ρ x θ *
        ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * ABCarmichaelOmega.phase θ) / 2‖ :=
    ⟨_, fun _ => rfl⟩
  have hJ0 : ∀ x, 0 ≤ J x := by
    intro x
    rw [hJ]
    exact intervalIntegral.integral_nonneg zero_le_one fun θ _ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hcϑ : ∀ ϑ ∈ Cc, ‖S ϑ‖ ≤ ((1 - 2 * ρ) ^ (P \ P').card)⁻¹ * J (xm ϑ) := by
    intro ϑ _
    rw [hS, norm_mul]
    have h1 : ‖ϑ ((u : ℤ) : ZMod L')‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h2' : ‖Iv ϑ‖ ≤ ((1 - 2 * ρ) ^ (P \ P').card)⁻¹ * J (xm ϑ) := by
      rw [hIv, hJ]
      have := ABCarmichaelOmega.p244a_int_le_int R
        (fun θ => (∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L') * ABCarmichaelOmega.phase θ) +
            ((1 - ρ : ℝ) : ℂ))) *
          ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L') * ABCarmichaelOmega.phase θ) / 2))
        (fun θ => ((1 - 2 * ρ) ^ (P \ P').card)⁻¹ *
          (ABCarmichaelOmega.poolWeight P ρ (xm ϑ) θ *
            ∏ j, ‖(1 + (xm ϑ).2 ((qs j : ℕ) : ZMod (xm ϑ).1) *
              ABCarmichaelOmega.phase θ) / 2‖))
        (ABCarmichaelOmega.p244a_cont_F P' qs ρ ϑ)
        (continuous_const.mul (ABCarmichaelOmega.p244a_cont_g P qs ρ (xm ϑ)))
        (fun θ => (le_inv_mul_iff₀ hcpos).2
          (ABCarmichaelOmega.p212d_class_c P P' hP' qs L' ρ hρ0.le hρ1 hcopP' hcopq ϑ θ))
      rw [intervalIntegral.integral_const_mul] at this
      exact this
    calc ‖ϑ ((u : ℤ) : ZMod L')‖ * ‖Iv ϑ‖ ≤ 1 * ‖Iv ϑ‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2'
  have hinj : ∀ a ∈ Cc, ∀ b ∈ Cc, xm a = xm b → a = b :=
    fun a _ b _ h => ABCarmichaelOmega.p244a_sigma_inj a b h
  have hX : {x : Σ f : ℕ, DirichletCharacter ℂ f |
      x ∈ ABCarmichael.exceptionalChars P D η ∧ x.2 ≠ 1 ∧ x.1 ∣ L'}.Finite :=
    (ABCarmichaelOmega.p244a_exc_finite P D η).subset fun x hx => hx.1
  have hsub : Cc.image xm ⊆ hX.toFinset := by
    intro x hx
    obtain ⟨ϑ, hϑ, rfl⟩ := Finset.mem_image.1 hx
    have hm' := Finset.mem_filter.1 hϑ
    have hne : ϑ ≠ 1 := (Finset.mem_erase.1 hm'.1).1
    exact hX.mem_toFinset.2
      ⟨hm'.2, ABCarmichaelOmega.p244a_prim_ne_one ϑ hne, ϑ.conductor_dvd_level⟩
  have hc : ‖∑ ϑ ∈ Cc, S ϑ‖ ≤ ((1 - 2 * ρ) ^ (P \ P').card)⁻¹ *
      ∑ᶠ x ∈ {x : Σ f : ℕ, DirichletCharacter ℂ f |
        x ∈ ABCarmichael.exceptionalChars P D η ∧ x.2 ≠ 1 ∧ x.1 ∣ L'}, J x := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ϑ ∈ Cc, ‖S ϑ‖ ≤ ∑ ϑ ∈ Cc, ((1 - 2 * ρ) ^ (P \ P').card)⁻¹ * J (xm ϑ) :=
          Finset.sum_le_sum hcϑ
      _ = ((1 - 2 * ρ) ^ (P \ P').card)⁻¹ * ∑ x ∈ Cc.image xm, J x := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
      _ ≤ ((1 - 2 * ρ) ^ (P \ P').card)⁻¹ * ∑ x ∈ hX.toFinset, J x :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hJ0 x)
            (inv_nonneg.2 hcpos.le)
      _ = _ := by rw [finsum_mem_eq_finite_toFinset_sum J hX]
  have hconv : ∑ᶠ x ∈ {x : Σ f : ℕ, DirichletCharacter ℂ f |
        x ∈ ABCarmichael.exceptionalChars P D η ∧ x.2 ≠ 1 ∧ x.1 ∣ L'}, J x =
      ∑ᶠ x ∈ {x : Σ f : ℕ, DirichletCharacter ℂ f |
        x ∈ ABCarmichael.exceptionalChars P D η ∧ x.2 ≠ 1 ∧ x.1 ∣ L'},
        (∫ θ in (0 : ℝ)..1, ABCarmichaelOmega.poolWeight P ρ x θ *
          ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * ABCarmichaelOmega.phase θ) / 2‖) :=
    finsum_mem_congr rfl fun x _ => hJ x
  rw [hconv] at hc
  -- assembly
  have hreal : |(Nat.totient L' : ℝ) *
        ABCarmichaelOmega.subsetProductSizeProb P' qs ρ L' g R -
        ABCarmichaelOmega.subsetProductSizeProb P' qs ρ 1 0 R| ≤
      ‖∑ ϑ ∈ Cc, S ϑ‖ + ‖∑ ϑ ∈ Bb, S ϑ‖ := by
    have hdiff : ((((Nat.totient L' : ℝ) *
        ABCarmichaelOmega.subsetProductSizeProb P' qs ρ L' g R -
        ABCarmichaelOmega.subsetProductSizeProb P' qs ρ 1 0 R : ℝ)) : ℂ) =
        ∑ ϑ ∈ Cc, S ϑ + ∑ ϑ ∈ Bb, S ϑ := by
      push_cast
      rw [hsum']; ring
    have := congrArg (fun z : ℂ => ‖z‖) hdiff
    simp only [Complex.norm_real, Real.norm_eq_abs] at this
    rw [this]
    exact norm_add_le _ _
  rw [inv_mul_le_iff₀ hφpos]
  obtain ⟨hl, hu⟩ := abs_le.1 hreal
  linarith
