/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_deg_one`, Prove2Me theorem 82e67172-2402-5e03-be29-45fb50420eb0
  https://prove2.me/theorems/82e67172-2402-5e03-be29-45fb50420eb0
Submission ee0a900a-495e-458c-a0b7-602a9c5aad4e by vincentmele,
  submitted 2026-12-30 05:05 UTC, accepted 2026-12-30 05:06 UTC.
Statement by vincentmele, published 2026-12-30 04:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:06 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_deg_one`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! Ideals of prime norm `ℓ` in `F = ℚ(m^{1/s})` and the `s`-th roots of `m` modulo `ℓ`, for `ℓ ∤ s m`.

Ideals of norm `ℓ` ↔ ring homomorphisms `𝓞 F → ℤ/ℓ` ↔ ring homomorphisms `𝓞 F / ℓ → ℤ/ℓ`. The discriminant
`± s^s m^{s-1}` of the power basis of `α` lies in the conductor of `ℤ[α]`, so `ℓ` does not divide the exponent of `α`,
and `𝓞 F / ℓ ≅ (ℤ/ℓ)[X] / (X^s − m)` (Kummer–Dedekind). Homomorphisms from the latter to `ℤ/ℓ` are the roots. -/

namespace LarsenShiftedCarmichael.P246nD1

open Polynomial NumberField

/-- Ring homomorphisms to `ZMod ℓ` correspond to ideals of index `ℓ`. -/
private noncomputable def d1_homEquiv {O : Type*} [CommRing O] (ℓ : ℕ) (hℓ : ℓ.Prime) :
    (O →+* ZMod ℓ) ≃ {I : Ideal O // Nat.card (O ⧸ I) = ℓ} where
  toFun φ := ⟨RingHom.ker φ, by
    rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective φ)).toEquiv,
      Nat.card_zmod]⟩
  invFun I :=
    haveI : Finite (O ⧸ I.1) := Nat.finite_of_card_ne_zero (by rw [I.2]; exact hℓ.ne_zero)
    letI : Fintype (O ⧸ I.1) := Fintype.ofFinite _
    ((ZMod.ringEquivOfPrime (O ⧸ I.1) hℓ (by rw [← Nat.card_eq_fintype_card, I.2])).symm :
      (O ⧸ I.1) →+* ZMod ℓ).comp (Ideal.Quotient.mk I.1)
  left_inv φ := by
    apply ZMod.ringHom_eq_of_ker_eq
    rw [RingHom.ker_comp_of_injective _ (RingEquiv.injective _), Ideal.mk_ker]
  right_inv I := by
    apply Subtype.ext
    show RingHom.ker _ = I.1
    rw [RingHom.ker_comp_of_injective _ (RingEquiv.injective _), Ideal.mk_ker]

/-- Ring homomorphisms to `ZMod ℓ` factor through the quotient by `ℓ`. -/
private noncomputable def d1_quotEquiv {O : Type*} [CommRing O] (ℓ : ℕ) :
    (O →+* ZMod ℓ) ≃ (O ⧸ Ideal.span {(ℓ : O)} →+* ZMod ℓ) where
  toFun φ := Ideal.Quotient.lift _ φ (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_natCast, ZMod.natCast_self, mul_zero])
  invFun ψ := ψ.comp (Ideal.Quotient.mk _)
  left_inv φ := by
    ext a
    simp
  right_inv ψ := by
    apply Ideal.Quotient.ringHom_ext
    ext a
    simp

/-- Precomposition with a ring isomorphism. -/
private def d1_precomp {A B T : Type*} [Semiring A] [Semiring B] [Semiring T] (e : A ≃+* B) :
    (B →+* T) ≃ (A →+* T) where
  toFun φ := φ.comp e.toRingHom
  invFun ψ := ψ.comp e.symm.toRingHom
  left_inv φ := by
    ext a
    simp
  right_inv ψ := by
    ext a
    simp

private lemma d1_hom_eq_eval {ℓ : ℕ} (ψ : (ZMod ℓ)[X] →+* ZMod ℓ) : ψ = Polynomial.evalRingHom (ψ X) := by
  apply Polynomial.ringHom_ext
  · intro a
    have h : ψ.comp C = RingHom.id _ := RingHom.ext_zmod _ _
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_C]
    exact congrArg (fun f : ZMod ℓ →+* ZMod ℓ => f a) h
  · simp

/-- Ring homomorphisms from `(ZMod ℓ)[X] / (g)` to `ZMod ℓ` are the roots of `g`. -/
private noncomputable def d1_evalEquiv (ℓ : ℕ) (g : (ZMod ℓ)[X]) :
    ((ZMod ℓ)[X] ⧸ Ideal.span {g} →+* ZMod ℓ) ≃ {z : ZMod ℓ // g.eval z = 0} where
  toFun φ := ⟨φ (Ideal.Quotient.mk _ X), by
    have h1 := d1_hom_eq_eval (φ.comp (Ideal.Quotient.mk (Ideal.span {g})))
    have h2 : (φ.comp (Ideal.Quotient.mk (Ideal.span {g}))) g = 0 := by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g)),
        map_zero]
    rw [h1] at h2
    simpa using h2⟩
  invFun z := Ideal.Quotient.lift _ (Polynomial.evalRingHom z.1) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [z.2])
  left_inv φ := by
    apply Ideal.Quotient.ringHom_ext
    rw [Ideal.Quotient.lift_comp_mk]
    conv_rhs => rw [d1_hom_eq_eval (φ.comp (Ideal.Quotient.mk _))]
    rfl
  right_inv z := by
    ext
    simp

/-- An integer in the conductor, from an explicit `D 𝓞 ⊆ ℤ[θ]`. -/
private lemma d1_mem_conductor (F : Type) [Field F] [NumberField F] (θ : 𝓞 F) (D : ℤ)
    (h : ∀ y : 𝓞 F, ∃ P : ℤ[X], (D : F) * algebraMap (𝓞 F) F y = aeval (algebraMap (𝓞 F) F θ) P) :
    (D : 𝓞 F) ∈ conductor ℤ θ := by
  rw [mem_conductor_iff]
  intro y
  obtain ⟨P, hP⟩ := h y
  have : (D : 𝓞 F) * y = aeval θ P := by
    apply RingOfIntegers.coe_injective
    rw [Polynomial.aeval_algebraMap_apply] at hP
    simpa using hP
  rw [this, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨P, rfl⟩

private lemma d1_not_dvd_exponent (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (θ : 𝓞 F) (D : ℤ)
    (hD : (D : 𝓞 F) ∈ conductor ℤ θ) (hℓD : ¬ (ℓ : ℤ) ∣ D) : ¬ ℓ ∣ RingOfIntegers.exponent θ := by
  rw [RingOfIntegers.not_dvd_exponent_iff, codisjoint_iff, Ideal.eq_top_iff_one]
  have hirr : Irreducible (ℓ : ℤ) := (Nat.prime_iff_prime_int.mp (Fact.out : ℓ.Prime)).irreducible
  obtain ⟨u, v, huv⟩ := (Irreducible.coprime_iff_not_dvd hirr).mpr hℓD
  rw [← huv, add_comm]
  refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
  · apply Ideal.mul_mem_left
    rw [Ideal.mem_comap, eq_intCast]
    exact hD
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

end LarsenShiftedCarmichael.P246nD1

open LarsenShiftedCarmichael.P246nD1 in
open NumberField Polynomial in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_deg_one (s m ℓ : ℕ) (hℓ : ℓ.Prime) (hℓsm : ¬ ℓ ∣ s * m)
    (hirr : Irreducible (X ^ s - C (m : ℚ))) (F : Type) [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = s) (α : F) (hα : α ^ s = m) :
    Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = ℓ} = Nat.card {z : ZMod ℓ // z ^ s = (m : ZMod ℓ)} := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hs0 : s ≠ 0 := by
    rw [← hF]
    exact Module.finrank_pos.ne'
  have hint : IsIntegral ℤ α := ⟨X ^ s - C (m : ℤ), monic_X_pow_sub_C _ hs0, by simp [hα]⟩
  have hminQ : minpoly ℚ α = X ^ s - C (m : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hα]) (monic_X_pow_sub_C _ hs0)).symm
  let θ : 𝓞 F := ⟨α, hint⟩
  have hθ : algebraMap (𝓞 F) F θ = α := rfl
  have hminZ : minpoly ℤ θ = X ^ s - C (m : ℤ) := by
    rw [← RingOfIntegers.minpoly_coe]
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    rw [show (θ : F) = α from rfl, ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, hminQ]
    simp
  -- the power basis of `α`
  have hintQ : IsIntegral ℚ α := hint.tower_top
  have hadj : IntermediateField.adjoin ℚ {α} = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [IntermediateField.adjoin.finrank hintQ, hminQ, IntermediateField.finrank_top', hF,
      natDegree_X_pow_sub_C]
  let pb : PowerBasis ℚ F := (IntermediateField.adjoin.powerBasis hintQ).map
    ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv)
  have hgen : pb.gen = α := by
    simp [pb]
  have hdim : pb.dim = s := by
    simp only [pb, PowerBasis.map_dim, IntermediateField.adjoin.powerBasis_dim, hminQ]
    exact natDegree_X_pow_sub_C
  -- its discriminant `D = ± s^s m^{s-1}` lies in the conductor
  let D : ℤ := (-1) ^ (s * (s - 1) / 2) * ((s : ℤ) ^ s * ((-1) ^ s * (-(m : ℤ))) ^ (s - 1))
  have hdisc : Algebra.discr ℚ pb.basis = (D : ℚ) := by
    rw [Algebra.discr_powerBasis_eq_norm, hgen, hminQ, hF]
    have hnorm : Algebra.norm ℚ α = (-1) ^ s * (-(m : ℚ)) := by
      rw [← hgen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hdim, hgen, hminQ]
      simp [Ne.symm hs0]
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.norm_algebraMap, hnorm, hF, D]
    push_cast
    ring
  have hcond : (D : 𝓞 F) ∈ conductor ℤ θ := by
    apply d1_mem_conductor F θ D
    intro y
    have hintgen : IsIntegral ℤ pb.gen := by
      rw [hgen]
      exact hint
    have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hintgen (RingOfIntegers.isIntegral_coe y)
    rw [hdisc, hgen, Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨P, hP⟩ := hmem
    refine ⟨P, ?_⟩
    rw [hθ]
    have : ((D : ℚ) • algebraMap (𝓞 F) F y) = (D : F) * algebraMap (𝓞 F) F y := by
      rw [Algebra.smul_def, map_intCast]
    rw [← this]
    exact hP.symm
  have hℓD : ¬ (ℓ : ℤ) ∣ D := by
    intro h
    rw [Int.natCast_dvd] at h
    have habs : D.natAbs = s ^ s * m ^ (s - 1) := by
      simp [D, Int.natAbs_mul, Int.natAbs_pow]
    rw [habs] at h
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h1 | h1
    · exact hℓsm (dvd_mul_of_dvd_left (hℓ.dvd_of_dvd_pow h1) m)
    · exact hℓsm (dvd_mul_of_dvd_right (hℓ.dvd_of_dvd_pow h1) s)
  have hexp : ¬ ℓ ∣ RingOfIntegers.exponent θ := d1_not_dvd_exponent F ℓ θ D hcond hℓD
  calc Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = ℓ}
      = Nat.card {I : Ideal (𝓞 F) // Nat.card (𝓞 F ⧸ I) = ℓ} := by
        apply Nat.card_congr
        apply Equiv.subtypeEquivRight
        intro I
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    _ = Nat.card (𝓞 F →+* ZMod ℓ) := Nat.card_congr (d1_homEquiv ℓ hℓ).symm
    _ = Nat.card (𝓞 F ⧸ Ideal.span {(ℓ : 𝓞 F)} →+* ZMod ℓ) := Nat.card_congr (d1_quotEquiv ℓ)
    _ = Nat.card ((ZMod ℓ)[X] ⧸ Ideal.span {map (Int.castRingHom (ZMod ℓ)) (minpoly ℤ θ)} →+* ZMod ℓ) :=
        Nat.card_congr (d1_precomp (RingOfIntegers.ZModXQuotSpanEquivQuotSpan hexp))
    _ = Nat.card {z : ZMod ℓ // (map (Int.castRingHom (ZMod ℓ)) (minpoly ℤ θ)).eval z = 0} :=
        Nat.card_congr (d1_evalEquiv ℓ _)
    _ = Nat.card {z : ZMod ℓ // z ^ s = (m : ZMod ℓ)} := by
        apply Nat.card_congr
        apply Equiv.subtypeEquivRight
        intro z
        rw [hminZ]
        simp [sub_eq_zero]
