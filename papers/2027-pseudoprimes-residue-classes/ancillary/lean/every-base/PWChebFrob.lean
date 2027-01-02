/-
Stage 5b of the existence chain (3): `power_residue_primes_of_frobenius` of the Prove2Me mission (statement verbatim from
every-base/statements/Theorems/Thm_PomeranceWagstaffBases_power_residue_primes_of_frobenius.lean),
with its helper lemmas.  Imports Mathlib and PWChebAuto (`kummer_cyclotomic_automorphism`, `splits_factors`, ...).
Written by a session of Claude Sonnet 5.5, 1 Jan 2027.

Route: in the splitting field L of (X^W - 1)(X^l - a) over Q take a primitive W-th root zeta and a root alpha of X^l - a, and the
automorphism sigma with sigma alpha = alpha, sigma zeta = zeta^c (`kummer_cyclotomic_automorphism`).  For any finite set S the
hypothesis hF gives a prime p > m + W outside S and a maximal P over p with sigma x = x^p mod P for every integer x of L
(`IsArithFrobAt`, and `Nat.card (Z / P ∩ Z) = p`).  With x = zeta: zeta^c = zeta^p mod P, and p does not divide W, so c = p mod W
(`modEq_of_pow_sub_mem`: prod (1 - zeta^k) = W is not in P).  With x = alpha: alpha^p = alpha mod P, so the residue of alpha
lies in the prime field F_p (`Subfield.mem_bot_iff_pow_eq_self`), and a = alpha^l is an l-th power mod p.  So p = c^1 (mod W)
with j = 1 is coprime to the order.  The conclusion is the set of such p is infinite (one p above every m).
-/
import Mathlib
import PWChebAuto
open Polynomial
open scoped IntermediateField

namespace PomeranceWagstaffBases

/-- the contraction to `ℤ` of a prime `P ∋ p` is `(p)` -/
lemma under_eq_span {R : Type*} [CommRing R] {P : Ideal R} [P.IsPrime] {p : ℕ} (hp : p.Prime)
    (hpP : (p : R) ∈ P) : P.under ℤ = Ideal.span {(p : ℤ)} := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : Ideal.span {(p : ℤ)} ≤ P.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show algebraMap ℤ R (p : ℤ) ∈ P
    simpa using hpP
  exact ((Int.ideal_span_isMaximal_of_prime p).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm

/-- the residue field of a prime of `R` over `p` has `p` elements in its prime field:
`Nat.card (ℤ ⧸ P ∩ ℤ) = p` -/
lemma card_under_eq {R : Type*} [CommRing R] {P : Ideal R} [P.IsPrime] {p : ℕ} (hp : p.Prime)
    (hpP : (p : R) ∈ P) : Nat.card (ℤ ⧸ P.under ℤ) = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [under_eq_span hp hpP, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

/-- a natural number prime to a prime `p ∈ P` is not in `P` -/
lemma natCast_notMem {R : Type*} [CommRing R] {P : Ideal R} [P.IsPrime] {p W : ℕ} (hp : p.Prime)
    (hpP : (p : R) ∈ P) (hW : ¬ p ∣ W) : (W : R) ∉ P := by
  intro hWP
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hW)
  have : (1 : R) ∈ P := by
    have h1 : ((u * p + v * W : ℤ) : R) = 1 := by rw [huv]; simp
    rw [← h1]
    push_cast
    exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hWP)
  exact Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one P).2 this)

/-- distinct powers of a primitive `W`-th root of unity stay distinct modulo a prime not containing `W` -/
lemma modEq_of_pow_sub_mem {R : Type*} [CommRing R] [IsDomain R] {P : Ideal R} [P.IsPrime] {ζ : R}
    {W : ℕ} (hW : 0 < W) (hζ : IsPrimitiveRoot ζ W) (hWP : (W : R) ∉ P) {i j : ℕ}
    (h : ζ ^ i - ζ ^ j ∈ P) : i ≡ j [MOD W] := by
  have aux : ∀ i j : ℕ, j ≤ i → ζ ^ i - ζ ^ j ∈ P → i ≡ j [MOD W] := by
    intro i j hji h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
    obtain ⟨u, hu⟩ := (hζ.isUnit hW.ne').pow j
    have h1 : ζ ^ d - 1 ∈ P := by
      have : ζ ^ d - 1 = ((↑u⁻¹ : R)) * (ζ ^ (j + d) - ζ ^ j) := by
        rw [pow_add, ← hu]
        simp only [← mul_sub_one, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]; exact P.mul_mem_left _ h
    suffices hdvd : W ∣ d by
      exact ((Nat.modEq_iff_dvd' (Nat.le_add_right j d)).2 (by simpa using hdvd)).symm
    by_contra hnd
    obtain ⟨n, rfl⟩ : ∃ n, W = n + 1 := ⟨W - 1, by omega⟩
    have he : 0 < d % (n + 1) := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
    have hlt : d % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
    have hde : ζ ^ d = ζ ^ (d % (n + 1)) := by
      conv_lhs => rw [← Nat.mod_add_div d (n + 1), pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    rw [hde] at h1
    have h2 : 1 - ζ ^ (d % (n + 1)) ∈ P := by simpa using P.neg_mem h1
    have hmem : d % (n + 1) - 1 ∈ Finset.range n := by simp; omega
    have hdvdp : (1 - ζ ^ (d % (n + 1) - 1 + 1)) ∣ ∏ k ∈ Finset.range n, (1 - ζ ^ (k + 1)) :=
      Finset.dvd_prod_of_mem (fun k => 1 - ζ ^ (k + 1)) hmem
    rw [hζ.prod_one_sub_pow_eq_order, Nat.sub_add_cancel he] at hdvdp
    obtain ⟨r, hr⟩ := hdvdp
    apply hWP
    have : ((n : R) + 1) ∈ P := by rw [hr]; exact P.mul_mem_right _ h2
    simpa using this
  rcases le_total j i with hji | hij
  · exact aux i j hji h
  · exact (aux j i hij (by simpa using P.neg_mem h)).symm

lemma exists_numberField_splittingField (f : ℚ[X]) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L), IsSplittingField ℚ L f := by
  refine ⟨f.SplittingField, inferInstance, ⟨⟩, ?_⟩
  have := Polynomial.IsSplittingField.splittingField f
  convert this
  exact Subsingleton.elim _ _

/-- if `x ∈ 𝓞 L` satisfies `x ^ p ≡ x (mod P)` and `P ∋ p`, its residue is an integer -/
lemma exists_int_of_pow_sub_mem {R : Type*} [CommRing R] {P : Ideal R} [hP : P.IsMaximal] {p : ℕ}
    (hp : p.Prime) (hpP : (p : R) ∈ P) (x : R) (hx : x - x ^ p ∈ P) :
    ∃ n : ℤ, ((n : R) - x) ∈ P := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Field (R ⧸ P) := Ideal.Quotient.field P
  have hchar : CharP (R ⧸ P) p := by
    refine (CharP.charP_iff_prime_eq_zero hp).2 ?_
    have : ((p : R) : R ⧸ P) = 0 := (Ideal.Quotient.eq_zero_iff_mem).2 hpP
    simpa using this
  have hx' : (Ideal.Quotient.mk P x) ^ p = Ideal.Quotient.mk P x := by
    have := (Ideal.Quotient.eq_zero_iff_mem).2 hx
    rw [map_sub, map_pow, sub_eq_zero] at this
    exact this.symm
  have hbot : Ideal.Quotient.mk P x ∈ (⊥ : Subfield (R ⧸ P)) :=
    (Subfield.mem_bot_iff_pow_eq_self (R ⧸ P) p).2 hx'
  obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p (R ⧸ P)).1 hbot
  refine ⟨n, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_intCast, hn, sub_self]

theorem power_residue_primes_of_frobenius
    (hF : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
      [IsGalois K L] (σ : L ≃ₐ[K] L) (S : Finset ℕ),
      ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ ∃ P : Ideal (NumberField.RingOfIntegers L), P.IsMaximal ∧
        (p : NumberField.RingOfIntegers L) ∈ P ∧ IsArithFrobAt ℤ σ P)
    (a ℓ W c : ℕ) (ha : 2 ≤ a) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hW : 0 < W) (hℓW : ℓ ∣ W) (hc : Nat.Coprime c W) (hc1 : c ≡ 1 [MOD ℓ]) :
    {p : ℕ | p.Prime ∧ (∃ j : ℕ, Nat.Coprime j (orderOf (c : ZMod W)) ∧ p ≡ c ^ j [MOD W]) ∧
      ∃ x : ZMod p, x ^ ℓ = (a : ZMod p)}.Infinite := by
  classical
  have hℓ0 : 0 < ℓ := hℓ.pos
  obtain ⟨L, _, _, hL⟩ := exists_numberField_splittingField ((X ^ W - 1) * (X ^ ℓ - C (a : ℚ)))
  have hNormal : Normal ℚ L := Normal.of_isSplittingField ((X ^ W - 1) * (X ^ ℓ - C (a : ℚ)) : ℚ[X])
  have hGalois : IsGalois ℚ L := ⟨⟩
  obtain ⟨hs1, hs2⟩ := splits_factors (k := ℚ) (K := L) W ℓ a hW hℓ0
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_of_splits hW hs1
  obtain ⟨α, hα⟩ := exists_root_pow (a : L) hℓ0 hs2
  obtain ⟨σ, hσα, hσζ⟩ := kummer_cyclotomic_automorphism W ℓ a c hW hℓ hℓ2 hℓW (by omega) hc hc1
    L α ζ hα hζ
  -- integral elements
  have hζint : IsIntegral ℤ ζ := hζ.isIntegral hW
  have hαint : IsIntegral ℤ α := by
    refine IsIntegral.of_pow hℓ0 ?_
    rw [hα]
    simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := (a : ℤ))
  set ζ' : NumberField.RingOfIntegers L := ⟨ζ, hζint⟩ with hζ'
  set α' : NumberField.RingOfIntegers L := ⟨α, hαint⟩ with hα'
  have hζ'prim : IsPrimitiveRoot ζ' W := by
    have h1 : IsPrimitiveRoot (algebraMap (NumberField.RingOfIntegers L) L ζ') W := hζ
    exact IsPrimitiveRoot.of_map_of_injective h1 (IsFractionRing.injective _ L)
  have hα'pow : α' ^ ℓ = (a : NumberField.RingOfIntegers L) := by
    apply Subtype.ext
    exact_mod_cast hα
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨p, hp, hpS, P, hPmax, hpP, hfrob⟩ := hF ℚ L σ (Finset.range (m + W + 1))
  have hp1 : m + W + 1 ≤ p := by simpa using hpS
  have hpW : ¬ p ∣ W := fun h => by have := Nat.le_of_dvd hW h; omega
  have : Fact p.Prime := ⟨hp⟩
  have hPprime : P.IsPrime := hPmax.isPrime
  have hcard := card_under_eq hp hpP
  have hfrob' : ∀ x : NumberField.RingOfIntegers L, σ • x - x ^ p ∈ P := by
    intro x
    have := hfrob x
    rwa [hcard] at this
  refine ⟨p, ⟨hp, ⟨1, Nat.coprime_one_left _, ?_⟩, ?_⟩, by omega⟩
  · -- p ≡ c mod W
    have h1 := hfrob' ζ'
    have h2 : σ • ζ' = ζ' ^ c := by
      apply Subtype.ext
      exact hσζ
    rw [h2] at h1
    have := modEq_of_pow_sub_mem hW hζ'prim (natCast_notMem hp hpP hpW) h1
    simpa using this.symm
  · -- a is an l-th power mod p
    have h1 := hfrob' α'
    have h2 : σ • α' = α' := by
      apply Subtype.ext
      exact hσα
    rw [h2] at h1
    have h3 : α' - α' ^ p ∈ P := h1
    obtain ⟨n, hn⟩ := exists_int_of_pow_sub_mem hp hpP α' h3
    refine ⟨(n : ZMod p), ?_⟩
    have h4 : ((n : NumberField.RingOfIntegers L) ^ ℓ - α' ^ ℓ) ∈ P := by
      obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow (n : NumberField.RingOfIntegers L) α' ℓ
      rw [hr]; exact P.mul_mem_right _ hn
    rw [hα'pow] at h4
    have h5 : ((n ^ ℓ - (a : ℤ) : ℤ) : NumberField.RingOfIntegers L) ∈ P := by
      push_cast; exact h4
    have h6 : (n ^ ℓ - (a : ℤ) : ℤ) ∈ P.under ℤ := h5
    rw [under_eq_span hp hpP, Ideal.mem_span_singleton] at h6
    have h7 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ ℓ - (a : ℤ)) p).2 h6
    push_cast at h7
    exact sub_eq_zero.1 h7

end PomeranceWagstaffBases

#print axioms PomeranceWagstaffBases.power_residue_primes_of_frobenius
