import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Definitions.Def_CarmichaelShortT11
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



-- (definitions imported from Definitions.Def_CarmichaelShortT11)


namespace CarmichaelShort.T11


theorem fou_alg (P' : Finset ℕ) {k : ℕ} (ρ : ℝ) (a : ℕ → ℂ) (b : Fin k → ℂ) :
    ∑ B ∈ P'.powerset, ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
      ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
        ((∏ p ∈ B, a p) * ∏ j ∈ I, b j) =
    (∏ p ∈ P', (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * a p)) * ∏ j, (1 + b j) / 2 := by
  classical
  have h1 : ∏ p ∈ P', (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * a p) =
      ∑ B ∈ P'.powerset, ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) : ℝ) : ℂ) * ∏ p ∈ B, a p := by
    have := Finset.prod_add (fun p => (ρ : ℂ) * a p) (fun _ => ((1 - ρ : ℝ) : ℂ)) P'
    rw [Finset.prod_congr rfl (fun p _ => add_comm (((1 - ρ : ℝ) : ℂ)) ((ρ : ℂ) * a p)), this]
    apply Finset.sum_congr rfl
    intro B hB
    have hBs : B ⊆ P' := Finset.mem_powerset.1 hB
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset hBs]
    push_cast
    ring
  have h2 : ∏ j, (1 + b j) / 2 =
      ((1 / 2 : ℝ) ^ k : ℝ) * ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset, ∏ j ∈ I, b j := by
    rw [Finset.prod_div_distrib, ← Finset.prod_one_add]
    simp
    ring
  rw [h1, h2, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  push_cast
  ring




theorem fou_cpow (p : ℕ) (hp : p ≠ 0) (ω : ℝ) :
    ((p : ℂ) ^ ((ω : ℂ) * Complex.I)) = Complex.exp (Complex.I * ω * Real.log p) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp), ← Complex.natCast_log]
  congr 1
  ring

theorem fou_term {L' : ℕ} [NeZero L'] {k : ℕ} (qs : Fin k → ℕ) (ϑ : DirichletCharacter ℂ L') (ω : ℝ)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p ≠ 0) (I : Finset (Fin k)) (hI : ∀ j, qs j ≠ 0) :
    ϑ ((((∏ p ∈ B, p) * ∏ j ∈ I, qs j : ℕ)) : ZMod L') *
        Complex.exp (Complex.I * ω * Real.log ((((∏ p ∈ B, p) * ∏ j ∈ I, qs j : ℕ)) : ℝ)) =
      (∏ p ∈ B, (ϑ (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)))) *
        ∏ j ∈ I, (ϑ (qs j : ZMod L') * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) := by
  have hB' : ∀ p ∈ B, (p : ℝ) ≠ 0 := fun p hp => by exact_mod_cast hB p hp
  have hI' : ∀ j ∈ I, ((qs j : ℕ) : ℝ) ≠ 0 := fun j _ => by exact_mod_cast hI j
  have hlog : Real.log ((((∏ p ∈ B, p) * ∏ j ∈ I, qs j : ℕ)) : ℝ) =
      ∑ p ∈ B, Real.log p + ∑ j ∈ I, Real.log (qs j) := by
    push_cast
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 hB') (Finset.prod_ne_zero_iff.2 hI'),
      Real.log_prod hB', Real.log_prod hI']
  have hexp : Complex.exp (Complex.I * ω * Real.log ((((∏ p ∈ B, p) * ∏ j ∈ I, qs j : ℕ)) : ℝ)) =
      (∏ p ∈ B, Complex.exp (Complex.I * ω * Real.log p)) *
        ∏ j ∈ I, Complex.exp (Complex.I * ω * Real.log (qs j)) := by
    rw [hlog]
    push_cast
    rw [mul_add, Complex.exp_add, Finset.mul_sum, Finset.mul_sum, Complex.exp_sum, Complex.exp_sum]
  have hch : ϑ ((((∏ p ∈ B, p) * ∏ j ∈ I, qs j : ℕ)) : ZMod L') =
      (∏ p ∈ B, ϑ (p : ZMod L')) * ∏ j ∈ I, ϑ (qs j : ZMod L') := by
    push_cast
    rw [map_mul, map_prod, map_prod]
  rw [hexp, hch, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hc1 : ∀ p ∈ B, ((p : ℂ) ^ ((ω : ℂ) * Complex.I)) =
      Complex.exp (Complex.I * ω * Real.log p) := fun p hp => fou_cpow p (hB p hp) ω
  have hc2 : ∀ j ∈ I, (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I)) =
      Complex.exp (Complex.I * ω * Real.log (qs j)) := fun j _ => fou_cpow (qs j) (hI j) ω
  rw [Finset.prod_congr rfl hc1, Finset.prod_congr rfl hc2]
  ring

theorem fou_pointwise {L' : ℕ} [NeZero L'] (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ : ℝ)
    (hP : ∀ p ∈ P', p.Prime) (hq : ∀ j, (qs j).Prime) (ϑ : DirichletCharacter ℂ L') (ω : ℝ) :
    ∑ B ∈ P'.powerset, ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
      ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
        (ϑ ((((∏ p ∈ B, p) * ∏ j ∈ I, qs j : ℕ)) : ZMod L') *
          Complex.exp (Complex.I * ω * Real.log ((((∏ p ∈ B, p) * ∏ j ∈ I, qs j : ℕ)) : ℝ))) =
      Fth P' qs ρ ϑ ω := by
  classical
  have := fou_alg P' (k := k) ρ (fun p => ϑ (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)))
    (fun j => ϑ (qs j : ZMod L') * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I)))
  unfold Fth
  rw [← this]
  apply Finset.sum_congr rfl
  intro B hB
  apply Finset.sum_congr rfl
  intro I _
  rw [fou_term qs ϑ ω B (fun p hp => (hP p (Finset.mem_powerset.1 hB hp)).ne_zero) I
    (fun j => (hq j).ne_zero)]




theorem fou_ind {L' : ℕ} [NeZero L'] (a : ZMod L') :
    ∑ ϑ : DirichletCharacter ℂ L', ϑ a =
      if a = 1 then (Fintype.card (DirichletCharacter ℂ L') : ℂ) else 0 := by
  rw [DirichletCharacter.sum_characters_eq]
  have : Fintype.card (DirichletCharacter ℂ L') = L'.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ L'
  rw [this]

theorem fou_card_pos (L' : ℕ) [NeZero L'] : 0 < Fintype.card (DirichletCharacter ℂ L') := by
  have : Fintype.card (DirichletCharacter ℂ L') = L'.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ L'
  rw [this]
  exact Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L'))

theorem fou_integrable (Φ : ℝ → ℝ) (hΦ : MeasureTheory.Integrable Φ) (u : ℝ → ℂ)
    (hu : Continuous u) (C : ℝ) (hC : ∀ ω, ‖u ω‖ ≤ C) :
    MeasureTheory.Integrable (fun ω => (Φ ω : ℂ) * u ω) := by
  exact (hΦ.ofReal).mul_bdd hu.aestronglyMeasurable (Filter.Eventually.of_forall hC)

theorem fou_normexp (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal t

/-- The `(B, I)` integrand. -/
noncomputable def fou_E {L' : ℕ} (Φ : ℝ → ℝ) (c : ℝ) (ϑ : DirichletCharacter ℂ L') (n : ℕ) (ω : ℝ) : ℂ :=
  (Φ ω : ℂ) * Complex.exp (-(Complex.I * ω * c)) * (ϑ (n : ZMod L') * Complex.exp (Complex.I * ω * Real.log n))

theorem fou_E_int {L' : ℕ} (Φ : ℝ → ℝ) (hΦ : MeasureTheory.Integrable Φ) (c : ℝ)
    (ϑ : DirichletCharacter ℂ L') (n : ℕ) :
    MeasureTheory.Integrable (fun ω => fou_E Φ c ϑ n ω) := by
  have h := fou_integrable Φ hΦ (fun ω => Complex.exp (-(Complex.I * ω * c)) *
      (ϑ (n : ZMod L') * Complex.exp (Complex.I * ω * Real.log n)))
    (by fun_prop) (‖ϑ (n : ZMod L')‖) (by
      intro ω
      have e1 : -(Complex.I * ω * c) = Complex.I * ((-(ω * c) : ℝ) : ℂ) := by push_cast; ring
      have e2 : Complex.I * ω * Real.log n = Complex.I * ((ω * Real.log n : ℝ) : ℂ) := by
        push_cast; ring
      rw [norm_mul, norm_mul, e1, e2, fou_normexp, fou_normexp]
      simp)
  refine h.congr (Filter.Eventually.of_forall (fun ω => ?_))
  simp only [fou_E]
  ring

theorem fou_term_ind {L' : ℕ} [NeZero L'] (Ψ Φ : ℝ → ℝ) (ℓ h : ℝ) (n : ℕ) (hn : n ≠ 0)
    (he : ∀ v : ℝ, (Ψ v : ℂ) =
      (1 / (2 * Real.pi) : ℝ) * ∫ ω : ℝ, (Φ ω : ℂ) * Complex.exp (Complex.I * ω * (v - h / 2))) :
    (((if ((n : ℕ) : ZMod L') = 1 then Ψ (Real.log n - ℓ) else 0 : ℝ)) : ℂ) =
      (1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) *
        ∑ ϑ : DirichletCharacter ℂ L',
          (((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ ω : ℝ, fou_E Φ (ℓ + h / 2) ϑ n ω := by
  have hcard : (Fintype.card (DirichletCharacter ℂ L') : ℂ) ≠ 0 := by
    exact_mod_cast (fou_card_pos L').ne'
  have hE : ∀ (ϑ : DirichletCharacter ℂ L'), ∫ ω : ℝ, fou_E Φ (ℓ + h / 2) ϑ n ω =
      ϑ (n : ZMod L') * ∫ ω : ℝ, (Φ ω : ℂ) *
        Complex.exp (Complex.I * ω * ((Real.log n - ℓ : ℝ) - h / 2)) := by
    intro ϑ
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext ω
    simp only [fou_E]
    have : Complex.exp (-(Complex.I * ω * ((ℓ + h / 2 : ℝ) : ℂ))) * Complex.exp (Complex.I * ω * Real.log n) =
        Complex.exp (Complex.I * ω * ((Real.log n - ℓ : ℝ) - h / 2)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (Φ ω : ℂ) * Complex.exp (-(Complex.I * ω * ((ℓ + h / 2 : ℝ) : ℂ))) *
          (ϑ (n : ZMod L') * Complex.exp (Complex.I * ω * Real.log n))
        = ϑ (n : ZMod L') * ((Φ ω : ℂ) * (Complex.exp (-(Complex.I * ω * ((ℓ + h / 2 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ω * Real.log n))) := by ring
      _ = _ := by rw [this]
  simp only [hE]
  have : ∑ ϑ : DirichletCharacter ℂ L', (((1 / (2 * Real.pi) : ℝ)) : ℂ) *
      (ϑ (n : ZMod L') * ∫ ω : ℝ, (Φ ω : ℂ) *
        Complex.exp (Complex.I * ω * ((Real.log n - ℓ : ℝ) - h / 2))) =
      (∑ ϑ : DirichletCharacter ℂ L', ϑ (n : ZMod L')) * Ψ (Real.log n - ℓ) := by
    rw [he (Real.log n - ℓ), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ϑ _
    ring
  rw [this, fou_ind]
  split_ifs
  · push_cast
    field_simp
  · simp




theorem fourier_identity (L' : ℕ) [NeZero L'] (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ ℓ h : ℝ)
    (hP : ∀ p ∈ P', p.Prime) (hq : ∀ j, (qs j).Prime)
    (Ψ Φ : ℝ → ℝ) (hΦi : MeasureTheory.Integrable Φ)
    (he : ∀ v : ℝ, (Ψ v : ℂ) =
      (1 / (2 * Real.pi) : ℝ) * ∫ ω : ℝ, (Φ ω : ℂ) * Complex.exp (Complex.I * ω * (v - h / 2))) :
    (Sexp L' P' qs ρ ℓ Ψ : ℂ) =
      (1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) *
        ∑ ϑ : DirichletCharacter ℂ L',
          (((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ ω : ℝ, Gint P' qs ρ ℓ h Φ ϑ ω := by
  classical
  -- weights
  have hnz : ∀ B ∈ P'.powerset, ∀ I : Finset (Fin k),
      ((∏ p ∈ B, p) * ∏ j ∈ I, qs j : ℕ) ≠ 0 := by
    intro B hB I
    apply Nat.pos_iff_ne_zero.1
    apply Nat.mul_pos
    · exact Finset.prod_pos (fun p hp => (hP p (Finset.mem_powerset.1 hB hp)).pos)
    · exact Finset.prod_pos (fun j _ => (hq j).pos)
  -- Gint as a sum of the (B,I)-integrands
  have hG : ∀ (ϑ : DirichletCharacter ℂ L') (ω : ℝ), Gint P' qs ρ ℓ h Φ ϑ ω =
      ∑ B ∈ P'.powerset, ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
          fou_E Φ (ℓ + h / 2) ϑ ((∏ p ∈ B, p) * ∏ j ∈ I, qs j) ω := by
    intro ϑ ω
    have := fou_pointwise P' qs ρ hP hq ϑ ω
    unfold Gint
    rw [← this, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    simp only [fou_E]
    push_cast
    ring
  have hGint : ∀ ϑ : DirichletCharacter ℂ L', ∫ ω : ℝ, Gint P' qs ρ ℓ h Φ ϑ ω =
      ∑ B ∈ P'.powerset, ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
          ∫ ω : ℝ, fou_E Φ (ℓ + h / 2) ϑ ((∏ p ∈ B, p) * ∏ j ∈ I, qs j) ω := by
    intro ϑ
    simp_rw [hG ϑ]
    rw [MeasureTheory.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro B _
      rw [MeasureTheory.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro I _
        rw [MeasureTheory.integral_const_mul]
      · intro I _
        exact (fou_E_int Φ hΦi _ ϑ _).const_mul _
    · intro B _
      exact MeasureTheory.integrable_finsetSum _ (fun I _ => (fou_E_int Φ hΦi _ ϑ _).const_mul _)
  -- the left side
  have hL : (Sexp L' P' qs ρ ℓ Ψ : ℂ) =
      ∑ B ∈ P'.powerset, ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
          ((1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) *
            ∑ ϑ : DirichletCharacter ℂ L', (((1 / (2 * Real.pi) : ℝ)) : ℂ) *
              ∫ ω : ℝ, fou_E Φ (ℓ + h / 2) ϑ ((∏ p ∈ B, p) * ∏ j ∈ I, qs j) ω) := by
    unfold Sexp
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro B hB
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro I _
    rw [Complex.ofReal_mul, ← fou_term_ind Ψ Φ ℓ h _ (hnz B hB I) he]
  rw [hL]
  simp_rw [hGint]
  have e1 : ∀ B I, ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
          ((1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) *
            ∑ ϑ : DirichletCharacter ℂ L', (((1 / (2 * Real.pi) : ℝ)) : ℂ) *
              ∫ ω : ℝ, fou_E Φ (ℓ + h / 2) ϑ ((∏ p ∈ B, p) * ∏ j ∈ I, qs j) ω) =
      ∑ ϑ : DirichletCharacter ℂ L',
        ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
          ((1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) * ((((1 / (2 * Real.pi) : ℝ)) : ℂ) *
              ∫ ω : ℝ, fou_E Φ (ℓ + h / 2) ϑ ((∏ p ∈ B, p) * ∏ j ∈ I, qs j) ω)) := by
    intro B I
    rw [Finset.mul_sum, Finset.mul_sum]
    try (apply Finset.sum_congr rfl; intro ϑ _; ring)
  have e2 : ∀ ϑ : DirichletCharacter ℂ L',
      (((1 / (2 * Real.pi) : ℝ)) : ℂ) *
        ∑ B ∈ P'.powerset, ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
          ∫ ω : ℝ, fou_E Φ (ℓ + h / 2) ϑ ((∏ p ∈ B, p) * ∏ j ∈ I, qs j) ω =
      ∑ B ∈ P'.powerset, ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
          ((((1 / (2 * Real.pi) : ℝ)) : ℂ) *
              ∫ ω : ℝ, fou_E Φ (ℓ + h / 2) ϑ ((∏ p ∈ B, p) * ∏ j ∈ I, qs j) ω) := by
    intro ϑ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    ring
  simp_rw [e1, e2]
  have e3 : ∀ G : DirichletCharacter ℂ L' → Finset ℕ → Finset (Fin k) → ℂ,
      (1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) *
        ∑ ϑ : DirichletCharacter ℂ L', ∑ B ∈ P'.powerset,
          ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset, G ϑ B I =
      ∑ ϑ : DirichletCharacter ℂ L', ∑ B ∈ P'.powerset,
          ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
            (1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) * G ϑ B I := by
    intro G
    simp only [Finset.mul_sum]
  rw [e3]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro ϑ _
  ring


end CarmichaelShort.T11

theorem solution (L' : ℕ) [NeZero L'] (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ ℓ h : ℝ)
    (hP : ∀ p ∈ P', p.Prime) (hq : ∀ j, (qs j).Prime)
    (Ψ Φ : ℝ → ℝ) (hΦi : MeasureTheory.Integrable Φ)
    (he : ∀ v : ℝ, (Ψ v : ℂ) =
      (1 / (2 * Real.pi) : ℝ) * ∫ ω : ℝ, (Φ ω : ℂ) * Complex.exp (Complex.I * ω * (v - h / 2))) :
    (T11.Sexp L' P' qs ρ ℓ Ψ : ℂ) =
      (1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) *
        ∑ ϑ : DirichletCharacter ℂ L',
          (((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ ω : ℝ, T11.Gint P' qs ρ ℓ h Φ ϑ ω :=
  T11.fourier_identity L' P' qs ρ ℓ h hP hq Ψ Φ hΦi he
