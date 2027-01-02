/-
Stage 5b of the existence chain (2): `kummer_cyclotomic_automorphism` of the Prove2Me mission (statement verbatim from
every-base/statements/Theorems/Thm_PomeranceWagstaffBases_kummer_cyclotomic_automorphism.lean),
with its helper lemmas.  Imports Mathlib and PWChebDegree (this stage's `kummer_cyclotomic_degree` file; only its lemma
`not_pow_of_isCyclotomicExtension` is used).  Written by a session of Claude Sonnet 5.5, 1 Jan 2027.

Route: a field automorphism tau of F = k(zeta) with tau zeta = zeta^c exists (`exists_aut_pow`: autToPow is injective and the
groups have the same finite cardinality phi(W)); it extends to sigma0 of L (`AlgEquiv.restrictNormalHom_surjective`).  If a = b^l
in N then alpha = zeta^i b with zeta^(i l) = 1, and c = 1 + l m gives sigma0 alpha = alpha.  Otherwise X^l - a is irreducible over F
(`not_pow_of_isCyclotomicExtension`), so alpha and sigma0 alpha have the same minimal polynomial over F, and some rho in Gal(L/F)
maps sigma0 alpha back to alpha; rho sigma0 is the required automorphism.
-/
import Mathlib
import PWChebDegree
open Polynomial
open scoped IntermediateField

namespace PomeranceWagstaffBases

/-- In a cyclotomic extension `F / k` (with irreducible cyclotomic polynomial), for every primitive
`W`-th root of unity `ζ` and `c` prime to `W` there is `τ ∈ Gal(F/k)` with `τ ζ = ζ ^ c`. -/
lemma exists_aut_pow {k F : Type*} [Field k] [Field F] [Algebra k F] {W : ℕ} [NeZero W]
    [IsCyclotomicExtension {W} k F] (hirr : Irreducible (cyclotomic W k)) {ζ : F}
    (hζ : IsPrimitiveRoot ζ W) {c : ℕ} (hc : Nat.Coprime c W) :
    ∃ τ : F ≃ₐ[k] F, τ ζ = ζ ^ c := by
  have hbij : Function.Bijective (hζ.autToPow k : Gal(F/k) →* (ZMod W)ˣ) := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨hζ.autToPow_injective k, ?_⟩
    have hgal : IsGalois k F := IsCyclotomicExtension.isGalois {W} k F
    have hfd : FiniteDimensional k F := IsCyclotomicExtension.finiteDimensional {W} k F
    rw [IsGalois.card_aut_eq_finrank k F, IsCyclotomicExtension.finrank F hirr, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  obtain ⟨τ, hτ⟩ := hbij.2 (ZMod.unitOfCoprime c hc)
  refine ⟨τ, ?_⟩
  rw [← hζ.autToPow_spec k τ, hτ]
  simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div c W, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

lemma kummer_aut_generic {k : Type*} [Field k] [CharZero k] {W ℓ a c : ℕ} (hW : 0 < W)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓW : ℓ ∣ W) (ha : 0 < a) (hc : Nat.Coprime c W)
    (hc1 : c ≡ 1 [MOD ℓ])
    (hq : (∀ b : ℕ, b ^ ℓ ≠ a) → ∀ q : k, q ^ ℓ ≠ (a : k))
    (hcyc_irr : ∀ m : ℕ, 0 < m → Irreducible (cyclotomic m k))
    (L : Type*) [Field L] [Algebra k L] [FiniteDimensional k L]
    [IsSplittingField k L ((X ^ W - 1) * (X ^ ℓ - C (a : k)))]
    (α ζ : L) (hα : α ^ ℓ = (a : L)) (hζ : IsPrimitiveRoot ζ W) :
    ∃ σ : L ≃ₐ[k] L, σ α = α ∧ σ ζ = ζ ^ c := by
  have hNZ : NeZero W := ⟨hW.ne'⟩
  have hℓ0 : 0 < ℓ := hℓ.pos
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have ha0 : a ≠ 0 := ha.ne'
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ0.ne'] at hα
    exact ha0 (Nat.cast_eq_zero.1 hα.symm)
  have hNormL : Normal k L := Normal.of_isSplittingField ((X ^ W - 1) * (X ^ ℓ - C (a : k)) : k[X])
  -- the cyclotomic subfield
  have hcyc := hζ.intermediateField_adjoin_isCyclotomicExtension k
  have hζF : ζ ∈ k⟮ζ⟯ := IntermediateField.mem_adjoin_simple_self k ζ
  set ζ' : k⟮ζ⟯ := ⟨ζ, hζF⟩ with hζ'
  have hζ'prim : IsPrimitiveRoot ζ' W := by
    have h1 : IsPrimitiveRoot ((k⟮ζ⟯).val ζ') W := hζ
    exact IsPrimitiveRoot.of_map_of_injective (f := (k⟮ζ⟯).val) h1 (k⟮ζ⟯).val.injective
  have hirr := hcyc_irr W hW
  obtain ⟨τ, hτ⟩ := exists_aut_pow hirr hζ'prim hc
  have hGalF := IsCyclotomicExtension.isGalois {W} k k⟮ζ⟯
  have hNormF : Normal k k⟮ζ⟯ := inferInstance
  obtain ⟨σ₀, hσ₀⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) L (K₁ := k⟮ζ⟯) τ
  have hσζ : σ₀ ζ = ζ ^ c := by
    have h1 := AlgEquiv.restrictNormal_commutes σ₀ k⟮ζ⟯ ζ'
    have h2 : σ₀.restrictNormal k⟮ζ⟯ = τ := hσ₀
    rw [h2, hτ] at h1
    have h3 : ((ζ' ^ c : k⟮ζ⟯) : L) = ζ ^ c := by simp [hζ']
    have h4 : (algebraMap k⟮ζ⟯ L) (ζ' ^ c) = ζ ^ c := by rw [← h3]; rfl
    rw [← h4, h1]; rfl
  have hℓ1 : 1 < ℓ := hℓ.one_lt
  by_cases hpow : ∃ b : ℕ, b ^ ℓ = a
  · obtain ⟨b, hb⟩ := hpow
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact ha0 (by simpa [hℓ0.ne'] using hb.symm)
    have hb0' : (b : L) ≠ 0 := by exact_mod_cast hb0
    have hdiv : (α / b) ^ ℓ = 1 := by
      rw [div_pow, hα, ← hb]
      push_cast
      exact div_self (pow_ne_zero _ hb0')
    have hdivW : (α / b) ^ W = 1 := by
      obtain ⟨m, hm⟩ := hℓW
      rw [hm, pow_mul, hdiv, one_pow]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hdivW
    have hαi : α = ζ ^ i * b := by rw [hi, div_mul_cancel₀ _ hb0']
    have hζi : (ζ ^ i) ^ ℓ = 1 := by rw [hi, hdiv]
    have hcm : c = ℓ * (c / ℓ) + 1 := by
      have h1 := Nat.div_add_mod c ℓ
      have h2 : c % ℓ = 1 := by rw [hc1, Nat.mod_eq_of_lt hℓ1]
      omega
    refine ⟨σ₀, ?_, hσζ⟩
    have hpow' : (ζ ^ i) ^ c = ζ ^ i := by
      rw [hcm, pow_succ, pow_mul, hζi, one_pow, one_mul]
    calc σ₀ α = σ₀ (ζ ^ i * b) := by rw [← hαi]
      _ = (ζ ^ c) ^ i * b := by rw [map_mul, map_pow, hσζ, map_natCast]
      _ = (ζ ^ i) ^ c * b := by rw [← pow_mul, ← pow_mul, mul_comm c i]
      _ = α := by rw [hpow', hαi]
  · push Not at hpow
    have hirrF : Irreducible (X ^ ℓ - C (a : k⟮ζ⟯)) :=
      (X_pow_sub_C_irreducible_iff_of_prime hℓ).2
        (not_pow_of_isCyclotomicExtension (n := W) hℓ hℓ2 hpow (hq hpow) hcyc_irr)
    have hNormLF : Normal k⟮ζ⟯ L := Normal.tower_top_of_normal k k⟮ζ⟯ L
    have hmin : ∀ x : L, x ^ ℓ = (a : L) → minpoly k⟮ζ⟯ x = X ^ ℓ - C (a : k⟮ζ⟯) := by
      intro x hx
      refine (minpoly.eq_of_irreducible_of_monic hirrF ?_ (monic_X_pow_sub_C _ hℓ0.ne')).symm
      simp [hx]
    have hσα : (σ₀ α) ^ ℓ = (a : L) := by rw [← map_pow, hα, map_natCast]
    obtain ⟨ρ, hρ⟩ := MulAction.mem_orbit_iff.1
      ((Normal.minpoly_eq_iff_mem_orbit L).1 ((hmin α hα).trans (hmin _ hσα).symm))
    have hρα : ρ (σ₀ α) = α := hρ
    have hρζ : ρ ζ = ζ := ρ.commutes ζ'
    refine ⟨σ₀.trans (ρ.restrictScalars k), ?_, ?_⟩
    · exact hρα
    · show ρ (σ₀ ζ) = ζ ^ c
      rw [hσζ, map_pow, hρζ]

theorem kummer_cyclotomic_automorphism (W ℓ a c : ℕ) (hW : 0 < W) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓW : ℓ ∣ W) (ha : 0 < a) (hc : Nat.Coprime c W) (hc1 : c ≡ 1 [MOD ℓ])
    (L : Type) [Field L] [NumberField L]
    [Polynomial.IsSplittingField ℚ L
      ((Polynomial.X ^ W - 1) * (Polynomial.X ^ ℓ - Polynomial.C (a : ℚ)))]
    (α ζ : L) (hα : α ^ ℓ = (a : L)) (hζ : IsPrimitiveRoot ζ W) :
    ∃ σ : L ≃ₐ[ℚ] L, σ α = α ∧ σ ζ = ζ ^ c := by
  exact kummer_aut_generic hW hℓ hℓ2 hℓW ha hc hc1 (fun h => not_pow_rat hℓ.pos h)
    (fun m hm => cyclotomic.irreducible_rat hm) L α ζ hα hζ

end PomeranceWagstaffBases

#print axioms PomeranceWagstaffBases.kummer_cyclotomic_automorphism
