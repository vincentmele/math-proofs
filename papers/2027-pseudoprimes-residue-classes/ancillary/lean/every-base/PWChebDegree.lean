/-
Stage 5b of the existence chain (1): `kummer_cyclotomic_degree` of the Prove2Me mission (statement verbatim from
every-base/statements/Theorems/Thm_PomeranceWagstaffBases_kummer_cyclotomic_degree.lean),
with its helper lemmas.  Imports only Mathlib.  Written by a session of Claude Sonnet 5.5, 1 Jan 2027.

Route: the splitting field K of (X^n - 1)(X^l - a) over a field k of characteristic 0 is generated over F = k(zeta) by one
root alpha of X^l - a (every other root is zeta^i alpha); [F : k] = phi(n) (cyclotomic); X^l - a is irreducible over F because
no element b of the abelian extension F with b^l = a exists (`not_pow_of_isCyclotomicExtension`: k(b) would be Galois over k,
so it would contain a second root, whose ratio to b is a primitive l-th root of unity, and phi(l) = l - 1 does not divide l).
The lemmas are stated for a general field k of characteristic 0 (`kummer_degree_generic`); the headline is the case k = Q.
-/
import Mathlib
open Polynomial
open scoped IntermediateField

namespace PomeranceWagstaffBases

lemma X_pow_sub_one_ne_zero' {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) : (X ^ n - 1 : K[X]) ≠ 0 := by
  simpa using X_pow_sub_C_ne_zero hn (1 : K)

lemma splits_factors {k K : Type*} [Field k] [Field K] (n ℓ a : ℕ) [Algebra k K]
    [IsSplittingField k K ((X ^ n - 1) * (X ^ ℓ - C (a : k)))] (hn : 0 < n) (hℓ : 0 < ℓ) :
    (X ^ n - 1 : K[X]).Splits ∧ (X ^ ℓ - C (a : K) : K[X]).Splits := by
  have h := IsSplittingField.splits K ((X ^ n - 1) * (X ^ ℓ - C (a : k)) : k[X])
  have hm : ((X ^ n - 1) * (X ^ ℓ - C (a : k)) : k[X]).map (algebraMap k K)
      = (X ^ n - 1 : K[X]) * (X ^ ℓ - C (a : K)) := by
    simp [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow]
  rw [hm] at h
  have h1 := X_pow_sub_one_ne_zero' (K := K) hn
  have h2 : (X ^ ℓ - C (a : K) : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hℓ _
  exact ⟨h.of_dvd (mul_ne_zero h1 h2) (dvd_mul_right _ _), h.of_dvd (mul_ne_zero h1 h2) (dvd_mul_left _ _)⟩

lemma exists_primitiveRoot_of_splits {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 0 < n)
    (h : (X ^ n - 1 : K[X]).Splits) : ∃ ζ : K, IsPrimitiveRoot ζ n := by
  have : NeZero n := ⟨hn.ne'⟩
  have h1 := X_pow_sub_one_ne_zero' (K := K) hn
  have hc : (cyclotomic n K).Splits := h.of_dvd h1 (cyclotomic.dvd_X_pow_sub_one n K)
  obtain ⟨ζ, hζ⟩ := hc.exists_eval_eq_zero (degree_cyclotomic_pos n K hn).ne'
  exact ⟨ζ, (isRoot_cyclotomic_iff).1 hζ⟩

lemma exists_root_pow {K : Type*} [Field K] {ℓ : ℕ} (a : K) (hℓ : 0 < ℓ)
    (h : (X ^ ℓ - C a : K[X]).Splits) : ∃ α : K, α ^ ℓ = a := by
  obtain ⟨α, hα⟩ := h.exists_eval_eq_zero (by
    rw [degree_X_pow_sub_C hℓ]; exact_mod_cast hℓ.ne')
  exact ⟨α, by simpa [sub_eq_zero] using hα⟩

/-- a natural number that is not an ℓ-th power in ℕ is not an ℓ-th power in ℚ -/
lemma not_pow_rat {ℓ a : ℕ} (hℓ : 0 < ℓ) (ha : ∀ b : ℕ, b ^ ℓ ≠ a) (q : ℚ) : q ^ ℓ ≠ (a : ℚ) := by
  intro hq
  have hint : IsIntegral ℤ q := by
    refine IsIntegral.of_pow hℓ ?_
    rw [hq]
    have := isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := (a : ℤ))
    simpa using this
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  subst hy
  apply ha y.natAbs
  have h2 : (y : ℚ) ^ ℓ = ((a : ℤ) : ℚ) := by simpa using hq
  have h3 : y ^ ℓ = (a : ℤ) := by exact_mod_cast h2
  have h4 := congrArg Int.natAbs h3
  simpa [Int.natAbs_pow] using h4

/-- In an abelian extension `F / k`, a conjugate of an integral element `b` of degree `> 1`
lies in `k⟮b⟯` (the extension `k⟮b⟯ / k` is Galois): another root of the minimal polynomial. -/
lemma exists_conj_mem_adjoin (k F : Type*) [Field k] [Field F] [Algebra k F] [IsAbelianGalois k F]
    (b : F) (hint : IsIntegral k b) (h2 : 1 < (minpoly k b).natDegree) :
    ∃ c : F, c ∈ k⟮b⟯ ∧ c ≠ b ∧ aeval c (minpoly k b) = 0 := by
  have hfd : FiniteDimensional k k⟮b⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hgal : IsGalois k k⟮b⟯ := (IsAbelianGalois.tower_bot k k⟮b⟯ F).toIsGalois
  have hcard : Nat.card Gal(k⟮b⟯/k) = (minpoly k b).natDegree := by
    rw [IsGalois.card_aut_eq_finrank k k⟮b⟯, IntermediateField.adjoin.finrank hint]
  have hnt : Nontrivial Gal(k⟮b⟯/k) := by
    have : Finite Gal(k⟮b⟯/k) := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]; exact h2
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(k⟮b⟯/k))
  set b' : k⟮b⟯ := IntermediateField.AdjoinSimple.gen k b with hb'
  have key : ∀ φ₁ φ₂ : k⟮b⟯ →ₐ[k] k⟮b⟯, φ₁ b' = φ₂ b' → φ₁ = φ₂ := fun φ₁ φ₂ h =>
    IntermediateField.algHom_ext_of_eq_adjoin k (s := {b}) rfl (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact h)
  have hσb : σ b' ≠ b' := by
    intro h
    apply hσ
    have := key σ.toAlgHom (1 : Gal(k⟮b⟯/k)).toAlgHom h
    exact AlgEquiv.ext fun x => by simpa using congrArg (fun f => f x) this
  refine ⟨(σ b' : F), (σ b').2, fun h => hσb (Subtype.ext h), ?_⟩
  have h1 := minpoly.aeval_algHom k (σ.toAlgHom) b'
  have h2' : minpoly k b' = minpoly k b := IntermediateField.minpoly_eq b'
  rw [h2'] at h1
  have := congrArg (fun x : k⟮b⟯ => (x : F)) h1
  simpa [IntermediateField.aeval_coe] using this

/-- an element of an abelian (cyclotomic) extension of `k` whose `ℓ`-th power is a natural number
that is not an `ℓ`-th power in `k`, `ℓ` an odd prime, does not exist -/
lemma not_pow_of_isCyclotomicExtension {k : Type*} [Field k] [CharZero k] {ℓ a n : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (ha : ∀ b : ℕ, b ^ ℓ ≠ a) (hq : ∀ q : k, q ^ ℓ ≠ (a : k))
    (hcyc_irr : ∀ m : ℕ, 0 < m → Irreducible (cyclotomic m k))
    {F : Type*} [Field F] [Algebra k F] [IsCyclotomicExtension {n} k F]
    (b : F) : b ^ ℓ ≠ (a : F) := by
  intro hb
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ0 : 0 < ℓ := hℓ.pos
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hab : IsAbelianGalois k F := IsCyclotomicExtension.isAbelianGalois {n} k F
  have hirr : Irreducible (X ^ ℓ - C (a : k)) :=
    (X_pow_sub_C_irreducible_iff_of_prime hℓ).2 hq
  have hint : IsIntegral k b := by
    refine IsIntegral.of_pow hℓ0 ?_
    rw [hb]
    have := isIntegral_algebraMap (R := k) (A := F) (x := (a : k))
    simpa using this
  have hroot : (aeval b) (X ^ ℓ - C (a : k)) = 0 := by simp [hb]
  have hmin : minpoly k b = X ^ ℓ - C (a : k) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C _ hℓ0.ne')).symm
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha 0 (by simp [hℓ0.ne'])
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ0.ne'] at hb
    exact ha0 (Nat.cast_eq_zero.1 hb.symm)
  have hdeg : 1 < (minpoly k b).natDegree := by
    rw [hmin, natDegree_X_pow_sub_C]; omega
  obtain ⟨c, hcM, hcb, hc⟩ := exists_conj_mem_adjoin k F b hint hdeg
  rw [hmin] at hc
  have hcpow : c ^ ℓ = (a : F) := by simpa [sub_eq_zero] using hc
  set ω : F := c / b with hω
  have hωM : ω ∈ k⟮b⟯ := div_mem hcM (IntermediateField.mem_adjoin_simple_self k b)
  have hωpow : ω ^ ℓ = 1 := by
    rw [hω, div_pow, hcpow, hb, div_self]
    exact_mod_cast ha0
  have hω1 : ω ≠ 1 := by
    intro h
    apply hcb
    rw [hω, div_eq_one_iff_eq hb0] at h
    exact h
  have hprim : IsPrimitiveRoot ω ℓ := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime hωpow hω1)
  have hNZ : NeZero ℓ := ⟨hℓ0.ne'⟩
  have hcyc := hprim.intermediateField_adjoin_isCyclotomicExtension k
  have hfr := IsCyclotomicExtension.finrank k⟮ω⟯ (hcyc_irr ℓ hℓ0)
  rw [Nat.totient_prime hℓ] at hfr
  have hle : k⟮ω⟯ ≤ k⟮b⟯ := IntermediateField.adjoin_simple_le_iff.2 hωM
  have hdvd := IntermediateField.finrank_dvd_of_le_right hle
  rw [hfr, IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C] at hdvd
  have h1 : ℓ - 1 ∣ 1 := by
    have := Nat.dvd_sub hdvd (dvd_refl (ℓ - 1))
    have e : ℓ - (ℓ - 1) = 1 := by omega
    rwa [e] at this
  have := Nat.le_of_dvd one_pos h1
  omega

lemma kummer_degree_generic {k : Type*} [Field k] [CharZero k] {n ℓ a : ℕ} (hn : 0 < n)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓn : ℓ ∣ n) (ha : ∀ b : ℕ, b ^ ℓ ≠ a)
    (hq : ∀ q : k, q ^ ℓ ≠ (a : k)) (hcyc_irr : ∀ m : ℕ, 0 < m → Irreducible (cyclotomic m k))
    (K : Type*) [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsSplittingField k K ((X ^ n - 1) * (X ^ ℓ - C (a : k)))] :
    Module.finrank k K = ℓ * n.totient := by
  have hNZ : NeZero n := ⟨hn.ne'⟩
  have hℓ0 : 0 < ℓ := hℓ.pos
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨hs1, hs2⟩ := splits_factors (k := k) (K := K) n ℓ a hn hℓ0
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_of_splits hn hs1
  obtain ⟨α, hα⟩ := exists_root_pow (a : K) hℓ0 hs2
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha 0 (by simp [hℓ0.ne'])
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ0.ne'] at hα
    exact ha0 (Nat.cast_eq_zero.1 hα.symm)
  have hcyc := hζ.intermediateField_adjoin_isCyclotomicExtension k
  have hFrank := IsCyclotomicExtension.finrank k⟮ζ⟯ (hcyc_irr n hn)
  have hintK : ∀ x : K, IsIntegral k x := fun x => Algebra.IsIntegral.isIntegral x
  -- the field E = F⟮α⟯ over F = k⟮ζ⟯ is everything
  set F : IntermediateField k K := k⟮ζ⟯ with hF
  set E : IntermediateField F K := IntermediateField.adjoin F {α} with hE
  have hzF : ∀ j : ℕ, ζ ^ j ∈ E.restrictScalars k := by
    intro j
    have h1 : ζ ^ j ∈ F := pow_mem (IntermediateField.mem_adjoin_simple_self k ζ) j
    exact E.algebraMap_mem ⟨ζ ^ j, h1⟩
  have hαE : α ∈ E.restrictScalars k := IntermediateField.mem_adjoin_simple_self F α
  have hroots : Algebra.adjoin k (((X ^ n - 1) * (X ^ ℓ - C (a : k)) : k[X]).rootSet K) ≤
      (E.restrictScalars k).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    intro β hβ
    rw [mem_rootSet] at hβ
    obtain ⟨-, hβ⟩ := hβ
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one, map_natCast, mul_eq_zero,
      sub_eq_zero] at hβ
    rcases hβ with hβ | hβ
    · obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hβ
      rw [← hi]; exact hzF i
    · have hdiv : (β / α) ^ n = 1 := by
        obtain ⟨m, hm⟩ := hℓn
        rw [hm, pow_mul, div_pow, hβ, hα, div_self, one_pow]
        exact_mod_cast ha0
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hdiv
      have : β = ζ ^ i * α := by rw [hi, div_mul_cancel₀ _ hα0]
      rw [this]
      exact mul_mem (hzF i) hαE
  have hEtop : E = ⊤ := by
    have h1 : (⊤ : Subalgebra k K) ≤ (E.restrictScalars k).toSubalgebra := by
      rw [← IsSplittingField.adjoin_rootSet K ((X ^ n - 1) * (X ^ ℓ - C (a : k)) : k[X])]
      exact hroots
    have h2 : E.restrictScalars k = ⊤ := by
      apply IntermediateField.toSubalgebra_injective
      rw [IntermediateField.top_toSubalgebra]
      exact top_le_iff.1 h1
    exact IntermediateField.restrictScalars_eq_top_iff.1 h2
  -- the degree of α over F
  have hintF : IsIntegral F α := (hintK α).tower_top
  have hirrF : Irreducible (X ^ ℓ - C (a : F)) :=
    (X_pow_sub_C_irreducible_iff_of_prime hℓ).2
      (not_pow_of_isCyclotomicExtension (n := n) hℓ hℓ2 ha hq hcyc_irr)
  have hrootF : (aeval α) (X ^ ℓ - C (a : F)) = 0 := by simp [hα]
  have hminF : minpoly F α = X ^ ℓ - C (a : F) :=
    (minpoly.eq_of_irreducible_of_monic hirrF hrootF (monic_X_pow_sub_C _ hℓ0.ne')).symm
  have hE : Module.finrank F K = ℓ := by
    have h1 : Module.finrank F E = ℓ := by
      rw [hE, IntermediateField.adjoin.finrank hintF, hminF, natDegree_X_pow_sub_C]
    rw [← h1, hEtop, IntermediateField.finrank_top']
  rw [← Module.finrank_mul_finrank k F K, hE, hFrank, mul_comm]

theorem kummer_cyclotomic_degree (n ℓ a : ℕ) (hn : 0 < n) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓn : ℓ ∣ n) (ha : ∀ b : ℕ, b ^ ℓ ≠ a) (K : Type*) [Field K] [NumberField K]
    [Polynomial.IsSplittingField ℚ K
      ((Polynomial.X ^ n - 1) * (Polynomial.X ^ ℓ - Polynomial.C (a : ℚ)))] :
    Module.finrank ℚ K = ℓ * n.totient := by
  exact kummer_degree_generic hn hℓ hℓ2 hℓn ha (not_pow_rat hℓ.pos ha)
    (fun m hm => cyclotomic.irreducible_rat hm) K

end PomeranceWagstaffBases

#print axioms PomeranceWagstaffBases.kummer_cyclotomic_degree
