/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.exact_size_fourier`, Prove2Me theorem 48de7513-c598-52e1-b3eb-deff23c422de
  https://prove2.me/theorems/48de7513-c598-52e1-b3eb-deff23c422de
Submission 51396ab5-a661-4535-914d-7a37446e0ce0 by vincentmele,
  submitted 2026-12-25 00:49 UTC, accepted 2026-12-25 00:50 UTC.
Statement by vincentmele, published 2026-12-25 00:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:50 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_exact_size_fourier`;
  13 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_p212d_size_integral
import Theorems.Thm_ABCarmichaelOmega_p212d_size_orthogonality
import Theorems.Thm_ABCarmichaelOmega_p212d_main_term
import Theorems.Thm_ABCarmichaelOmega_p212d_class_b
import Theorems.Thm_ABCarmichaelOmega_p212d_class_c
open ABCarmichael

namespace ABCarmichaelOmega

private lemma p212d_cont_phase : Continuous phase := by
  show Continuous fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma p212d_norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := by
  have : phase θ = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
    unfold phase; congr 1; push_cast; ring
  rw [this]
  exact Complex.norm_exp_ofReal_mul_I _

/-- the product `F(ϑ, θ)` of the Fourier step -/
private noncomputable def p212d_F {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) {L : ℕ}
    (ϑ : DirichletCharacter ℂ L) (θ : ℝ) : ℂ :=
  (∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * phase θ) + ((1 - ρ : ℝ) : ℂ))) *
    ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * phase θ) / 2)

private lemma p212d_cont_F {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) {L : ℕ}
    (ϑ : DirichletCharacter ℂ L) :
    Continuous fun θ : ℝ =>
      (∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * phase θ) + ((1 - ρ : ℝ) : ℂ))) *
        ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * phase θ) / 2) := by
  have hp := p212d_cont_phase
  refine Continuous.mul (continuous_finset_prod _ fun p _ => ?_)
    (continuous_finset_prod _ fun j _ => ?_)
  · exact (continuous_const.mul (continuous_const.mul hp)).add continuous_const
  · exact (continuous_const.add (continuous_const.mul hp)).div_const _

private lemma p212d_cont_g {k : ℕ} (P : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ)
    (x : Σ f : ℕ, DirichletCharacter ℂ f) :
    Continuous fun θ : ℝ => poolWeight P ρ x θ *
      ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖ := by
  have hp := p212d_cont_phase
  refine Continuous.mul ?_ (continuous_finset_prod _ fun j _ => ?_)
  · show Continuous fun θ : ℝ =>
      ∏ p ∈ P, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * x.2 (p : ZMod x.1) * phase θ‖
    exact continuous_finset_prod _ fun p _ =>
      (continuous_const.add (continuous_const.mul hp)).norm
  · exact ((continuous_const.add (continuous_const.mul hp)).div_const _).norm

private lemma p212d_int_le_const (R : ℕ) (G : ℝ → ℂ) (C : ℝ) (hG : ∀ θ, ‖G θ‖ ≤ C) :
    ‖∫ θ in (0 : ℝ)..1, phase (-(R : ℝ) * θ) * G θ‖ ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun θ => phase (-(R : ℝ) * θ) * G θ) (C := C)
    (fun θ _ => by
      show ‖phase (-(R : ℝ) * θ) * G θ‖ ≤ C
      rw [norm_mul, p212d_norm_phase, one_mul]
      exact hG θ)
  exact h.trans (by simp)

private lemma p212d_int_le_int (R : ℕ) (G : ℝ → ℂ) (H : ℝ → ℝ) (hGc : Continuous G)
    (hHc : Continuous H) (hG : ∀ θ, ‖G θ‖ ≤ H θ) :
    ‖∫ θ in (0 : ℝ)..1, phase (-(R : ℝ) * θ) * G θ‖ ≤ ∫ θ in (0 : ℝ)..1, H θ := by
  have hphc : Continuous fun θ : ℝ => phase (-(R : ℝ) * θ) :=
    p212d_cont_phase.comp (by fun_prop)
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
  · exact ((hphc.mul hGc).norm).intervalIntegrable _ _
  · exact hHc.intervalIntegrable _ _
  · intro θ _
    show ‖phase (-(R : ℝ) * θ) * G θ‖ ≤ H θ
    rw [norm_mul, p212d_norm_phase, one_mul]
    exact hG θ

private lemma p212d_sigma_inj {L : ℕ} [NeZero L] (ϑ₁ ϑ₂ : DirichletCharacter ℂ L)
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

private lemma p212d_prim_ne_one {L : ℕ} [NeZero L] (ϑ : DirichletCharacter ℂ L) (h : ϑ ≠ 1) :
    ϑ.primitiveCharacter ≠ 1 := by
  intro h1
  apply h
  calc ϑ = DirichletCharacter.changeLevel ϑ.conductor_dvd_level ϑ.primitiveCharacter :=
        (DirichletCharacter.changeLevel_primitiveCharacter ϑ).symm
    _ = 1 := by rw [h1]; exact DirichletCharacter.changeLevel_one ϑ.conductor_dvd_level

private lemma p212d_exc_finite (P : Finset ℕ) (D η : ℝ) : (exceptionalChars P D η).Finite := by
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

private lemma p212d_card_le (L : ℕ) [NeZero L] (T : Finset (DirichletCharacter ℂ L)) :
    (T.card : ℝ) ≤ (Nat.totient L : ℝ) := by
  have h1 : T.card ≤ Fintype.card (DirichletCharacter ℂ L) := Finset.card_le_univ T
  have h2 : Fintype.card (DirichletCharacter ℂ L) = Nat.totient L := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ L
  exact_mod_cast h1.trans h2.le

private lemma p212d_inv_cast (L : ℕ) (g u v : ℤ) (huv : u * g + v * L = 1) :
    ((g * u : ℤ) : ZMod L) = 1 := by
  have h := congrArg (Int.cast : ℤ → ZMod L) huv
  push_cast at h
  have hL : ((L : ℕ) : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff L L).2 dvd_rfl
  rw [hL, mul_zero, add_zero] at h
  push_cast
  rw [mul_comm]; exact h

private lemma p212d_one_term {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) (L : ℕ) (R : ℕ)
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

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_exact_size_fourier {k : ℕ} (P P' : Finset ℕ) (hPne : P.Nonempty) (hPp : ∀ p ∈ P, p.Prime)
    (hP' : P' ⊆ P) (qs : Fin k → ℕ) (hqp : ∀ j, (qs j).Prime) (hqinj : Function.Injective qs)
    (hqP' : ∀ j, qs j ∉ P') (L' : ℕ) (hL' : 1 ≤ L')
    (hcopP' : ∀ p ∈ P', Nat.Coprime p L') (hcopq : ∀ j, Nat.Coprime (qs j) L')
    (D : ℝ) (hD : (L' : ℝ) ≤ D) (η : ℝ) (hη : 0 < η)
    (m : ℕ) (hm : 1 ≤ m) (hmn : m < P'.card)
    (ρ : ℝ) (hρ : ρ = (m : ℝ) / P'.card) (hρ2 : ρ < 1 / 2)
    (g : ℤ) (hg : IsCoprime g (L' : ℤ)) :
    (Nat.totient L' : ℝ)⁻¹ *
      (3 / (20 * ((k : ℝ) + 1) * Real.sqrt m) -
        ((1 - 2 * ρ) ^ (P \ P').card)⁻¹ *
          ∑ᶠ x ∈ {x | x ∈ exceptionalChars P D η ∧ x.2 ≠ 1 ∧ x.1 ∣ L'},
            (∫ θ in (0 : ℝ)..1,
              ABCarmichaelOmega.poolWeight P ρ x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) *
                ABCarmichaelOmega.phase θ) / 2‖) -
        (Nat.totient L' : ℝ) *
          Real.exp (-(ρ * (1 - ρ) * ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ))))) ≤
      ABCarmichaelOmega.subsetProductSizeProb P' qs ρ L' g (m + k / 2) := by
  classical
  haveI : NeZero L' := ⟨by omega⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hcR : (0 : ℝ) < P'.card := by exact_mod_cast (by omega : 0 < P'.card)
    exact div_pos hmR hcR
  have hρ1 : ρ ≤ 1 / 2 := hρ2.le
  have hcpos : 0 < (1 - 2 * ρ) ^ (P \ P').card := pow_pos (by linarith) _
  have hφpos : (0 : ℝ) < Nat.totient L' := by exact_mod_cast Nat.totient_pos.2 (by omega)
  obtain ⟨u, v, huv⟩ := hg
  have hgg : ((g * u : ℤ) : ZMod L') = 1 := ABCarmichaelOmega.p212d_inv_cast L' g u v huv
  have hunit : IsUnit ((u : ℤ) : ZMod L') := by
    refine IsUnit.of_mul_eq_one ((g : ℤ) : ZMod L') ?_
    have h := hgg
    push_cast at h
    rw [mul_comm]; exact h
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = m + k / 2 := ⟨_, rfl⟩
  rw [← hR]
  have hM := ABCarmichaelOmega.p212d_main_term P' qs m hm hmn ρ hρ
  rw [← hR] at hM
  obtain ⟨Iv, hIv⟩ : ∃ Iv : DirichletCharacter ℂ L' → ℂ, ∀ ϑ, Iv ϑ =
      ∫ θ in (0 : ℝ)..1, ABCarmichaelOmega.phase (-(R : ℝ) * θ) *
        ABCarmichaelOmega.p212d_F P' qs ρ ϑ θ := ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : DirichletCharacter ℂ L' → ℂ, ∀ ϑ,
      S ϑ = ϑ ((u : ℤ) : ZMod L') * Iv ϑ := ⟨_, fun _ => rfl⟩
  have hA : ∀ ϑ : DirichletCharacter ℂ L', Iv ϑ =
      ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
        if B.card + K.card = R then
          ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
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
    exact ABCarmichaelOmega.p212d_one_term P' qs ρ L' R hcopP' hcopq
  let xm : DirichletCharacter ℂ L' → (Σ f : ℕ, DirichletCharacter ℂ f) :=
    fun ϑ => ⟨ϑ.conductor, ϑ.primitiveCharacter⟩
  have h2 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.erase (1 : DirichletCharacter ℂ L'))
    (fun ϑ => xm ϑ ∈ ABCarmichael.exceptionalChars P D η) S
  set Cc := (Finset.univ.erase (1 : DirichletCharacter ℂ L')).filter
    (fun ϑ => xm ϑ ∈ ABCarmichael.exceptionalChars P D η) with hCc
  set Bb := (Finset.univ.erase (1 : DirichletCharacter ℂ L')).filter
    (fun ϑ => ¬ xm ϑ ∈ ABCarmichael.exceptionalChars P D η) with hBb
  have hsum : (Nat.totient L' : ℂ) *
      (ABCarmichaelOmega.subsetProductSizeProb P' qs ρ L' g R : ℂ) =
      ((ABCarmichaelOmega.subsetProductSizeProb P' qs ρ 1 0 R : ℝ) : ℂ) +
        ∑ ϑ ∈ Cc, S ϑ + ∑ ϑ ∈ Bb, S ϑ := by
    rw [hOrth, ← Finset.add_sum_erase Finset.univ S
      (Finset.mem_univ (1 : DirichletCharacter ℂ L')), hS1, ← h2]
    ring
  -- class (b)
  have hbϑ : ∀ ϑ ∈ Bb, ‖S ϑ‖ ≤
      Real.exp (-(ρ * (1 - ρ) * ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ)))) := by
    intro ϑ hϑ
    rw [hS, norm_mul]
    have h1 : ‖ϑ ((u : ℤ) : ZMod L')‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h2' : ‖Iv ϑ‖ ≤
        Real.exp (-(ρ * (1 - ρ) * ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ)))) := by
      rw [hIv]
      exact ABCarmichaelOmega.p212d_int_le_const R (ABCarmichaelOmega.p212d_F P' qs ρ ϑ) _
        (fun θ => ABCarmichaelOmega.p212d_class_b P P' hP' qs L' D η ρ hρ0.le
          (by linarith) hD hcopP' ϑ (Finset.mem_filter.1 hϑ).2 θ)
    calc ‖ϑ ((u : ℤ) : ZMod L')‖ * ‖Iv ϑ‖ ≤ 1 * ‖Iv ϑ‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2'
  have hb : ‖∑ ϑ ∈ Bb, S ϑ‖ ≤ (Nat.totient L' : ℝ) *
      Real.exp (-(ρ * (1 - ρ) * ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ)))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ϑ ∈ Bb, ‖S ϑ‖ ≤ ∑ ϑ ∈ Bb,
          Real.exp (-(ρ * (1 - ρ) * ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ)))) :=
          Finset.sum_le_sum hbϑ
      _ = Bb.card * Real.exp
          (-(ρ * (1 - ρ) * ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ)))) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (ABCarmichaelOmega.p212d_card_le L' Bb)
          (Real.exp_pos _).le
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
      have := ABCarmichaelOmega.p212d_int_le_int R (ABCarmichaelOmega.p212d_F P' qs ρ ϑ)
        (fun θ => ((1 - 2 * ρ) ^ (P \ P').card)⁻¹ *
          (ABCarmichaelOmega.poolWeight P ρ (xm ϑ) θ *
            ∏ j, ‖(1 + (xm ϑ).2 ((qs j : ℕ) : ZMod (xm ϑ).1) *
              ABCarmichaelOmega.phase θ) / 2‖))
        (ABCarmichaelOmega.p212d_cont_F P' qs ρ ϑ)
        (continuous_const.mul (ABCarmichaelOmega.p212d_cont_g P qs ρ (xm ϑ)))
        (fun θ => (le_inv_mul_iff₀ hcpos).2
          (ABCarmichaelOmega.p212d_class_c P P' hP' qs L' ρ hρ0.le hρ1 hcopP' hcopq ϑ θ))
      rw [intervalIntegral.integral_const_mul] at this
      exact this
    calc ‖ϑ ((u : ℤ) : ZMod L')‖ * ‖Iv ϑ‖ ≤ 1 * ‖Iv ϑ‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2'
  have hinj : ∀ a ∈ Cc, ∀ b ∈ Cc, xm a = xm b → a = b :=
    fun a _ b _ h => ABCarmichaelOmega.p212d_sigma_inj a b h
  have hX : {x : Σ f : ℕ, DirichletCharacter ℂ f |
      x ∈ ABCarmichael.exceptionalChars P D η ∧ x.2 ≠ 1 ∧ x.1 ∣ L'}.Finite :=
    (ABCarmichaelOmega.p212d_exc_finite P D η).subset fun x hx => hx.1
  have hsub : Cc.image xm ⊆ hX.toFinset := by
    intro x hx
    obtain ⟨ϑ, hϑ, rfl⟩ := Finset.mem_image.1 hx
    have hm' := Finset.mem_filter.1 hϑ
    have hne : ϑ ≠ 1 := (Finset.mem_erase.1 hm'.1).1
    exact hX.mem_toFinset.2
      ⟨hm'.2, ABCarmichaelOmega.p212d_prim_ne_one ϑ hne, ϑ.conductor_dvd_level⟩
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
      rw [hsum]; ring
    have := congrArg (fun z : ℂ => ‖z‖) hdiff
    simp only [Complex.norm_real, Real.norm_eq_abs] at this
    rw [this]
    exact norm_add_le _ _
  rw [inv_mul_le_iff₀ hφpos]
  obtain ⟨hl, hu⟩ := abs_le.1 hreal
  linarith
