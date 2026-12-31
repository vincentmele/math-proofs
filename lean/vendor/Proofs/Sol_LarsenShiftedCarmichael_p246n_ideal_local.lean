/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_ideal_local`, Prove2Me theorem 90a4ab5a-c8ce-58ae-a4dc-625bff6efc3d
  https://prove2.me/theorems/90a4ab5a-c8ce-58ae-a4dc-625bff6efc3d
Submission 288675ea-6457-4cb0-954c-480b9def9633 by vincentmele,
  submitted 2026-12-30 05:02 UTC, accepted 2026-12-30 05:03 UTC.
Statement by vincentmele, published 2026-12-30 04:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_ideal_local`;
  16 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! Ideals of prime-power norm in a number field. Let `𝒫` be the set of prime ideals dividing `ℓ 𝓞_K`, with norms
`ℓ ^ d_P`. Unique factorisation of ideals makes `e ↦ ∏_P P ^ (e P)` a bijection from the exponent vectors with
`∑ e_P d_P = k` onto the ideals of norm `ℓ ^ k`; and `∑ d_P ≤ [K : ℚ]` because `ℓ 𝓞_K` has norm `ℓ ^ [K : ℚ]`. -/

namespace LarsenShiftedCarmichael.P246nIL

open NumberField UniqueFactorizationMonoid

open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- The prime ideals dividing `ℓ 𝓞_K`. -/
private noncomputable def il_P (ℓ : ℕ) : Finset (Ideal (𝓞 K)) :=
  (normalizedFactors (Ideal.span {(ℓ : 𝓞 K)})).toFinset

/-- The residue degree, read off the norm. -/
private noncomputable def il_d (ℓ : ℕ) (Q : Ideal (𝓞 K)) : ℕ := Nat.log ℓ (Ideal.absNorm Q)

private lemma il_span_ne {ℓ : ℕ} (hℓ : ℓ.Prime) : Ideal.span {(ℓ : 𝓞 K)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact_mod_cast hℓ.ne_zero

private lemma il_norm_span (ℓ : ℕ) :
    Ideal.absNorm (Ideal.span {(ℓ : 𝓞 K)}) = ℓ ^ Module.finrank ℚ K := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

private lemma il_prime_of_mem {I Q : Ideal (𝓞 K)} (hQ : Q ∈ normalizedFactors I) : Prime Q :=
  prime_of_normalized_factor Q hQ

/-- An ideal of norm a power of `ℓ` has all its prime factors in `𝒫`, of norm `ℓ ^ d` with `d ≥ 1`. -/
private lemma il_factor {ℓ k : ℕ} (hℓ : ℓ.Prime) {I Q : Ideal (𝓞 K)} (hI : Ideal.absNorm I = ℓ ^ k)
    (hQ : Q ∈ normalizedFactors I) :
    Q ∈ il_P (K := K) ℓ ∧ Ideal.absNorm Q = ℓ ^ il_d ℓ Q ∧ 1 ≤ il_d ℓ Q := by
  have hQp : Prime Q := il_prime_of_mem hQ
  have hQ0 : Q ≠ ⊥ := hQp.ne_zero
  have hQi : Q.IsPrime := Ideal.isPrime_of_prime hQp
  have hQI : I ≤ Q := Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hQ)
  have hdvd : Ideal.absNorm Q ∣ ℓ ^ k := hI ▸ Ideal.absNorm_dvd_absNorm_of_le hQI
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
  have hd : il_d ℓ Q = j := by
    rw [il_d, hj, Nat.log_pow hℓ.one_lt]
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, pow_zero, Ideal.absNorm_eq_one_iff] at hj
      exact absurd hj hQi.ne_top
    · exact h0
  refine ⟨?_, by rw [hd, hj], by rw [hd]; exact hj1⟩
  -- `ℓ ∈ Q`, so `Q` divides `ℓ 𝓞_K`
  have hmem : ((ℓ ^ j : ℕ) : 𝓞 K) ∈ Q := by
    have := Ideal.absNorm_mem Q
    rwa [hj] at this
  push_cast at hmem
  have hℓQ : (ℓ : 𝓞 K) ∈ Q := hQi.mem_of_pow_mem j hmem
  have hdvd' : Q ∣ Ideal.span {(ℓ : 𝓞 K)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hℓQ)
  obtain ⟨q, hq, hassoc⟩ := exists_mem_normalizedFactors_of_dvd (il_span_ne hℓ) hQp.irreducible hdvd'
  rw [associated_iff_eq] at hassoc
  rw [il_P, Multiset.mem_toFinset, hassoc]
  exact hq

private lemma il_mem_P {ℓ : ℕ} (hℓ : ℓ.Prime) {Q : Ideal (𝓞 K)} (hQ : Q ∈ il_P (K := K) ℓ) :
    Prime Q ∧ Ideal.absNorm Q = ℓ ^ il_d ℓ Q ∧ 1 ≤ il_d ℓ Q := by
  rw [il_P, Multiset.mem_toFinset] at hQ
  exact ⟨il_prime_of_mem hQ, (il_factor hℓ (il_norm_span ℓ) hQ).2⟩

/-- The multiset `∑_P e_P • {P}`. -/
private noncomputable def il_M (ℓ : ℕ) (e : il_P (K := K) ℓ → ℕ) : Multiset (Ideal (𝓞 K)) :=
  ∑ i : il_P (K := K) ℓ, e i • {(i : Ideal (𝓞 K))}

private lemma il_count_M {ℓ : ℕ} (e : il_P (K := K) ℓ → ℕ) (Q : Ideal (𝓞 K)) :
    Multiset.count Q (il_M ℓ e) = if h : Q ∈ il_P (K := K) ℓ then e ⟨Q, h⟩ else 0 := by
  rw [il_M, Multiset.count_sum']
  simp only [Multiset.count_nsmul, Multiset.count_singleton]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨Q, h⟩]
    · simp
    · intro b _ hb
      have : Q ≠ (b : Ideal (𝓞 K)) := fun h' => hb (Subtype.ext h'.symm)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have : Q ≠ (b : Ideal (𝓞 K)) := fun h' => h (h' ▸ b.2)
    simp [this]

private lemma il_prod_M {ℓ : ℕ} (e : il_P (K := K) ℓ → ℕ) :
    (il_M ℓ e).prod = ∏ i : il_P (K := K) ℓ, (i : Ideal (𝓞 K)) ^ e i := by
  rw [il_M, Multiset.prod_sum]
  simp [Multiset.prod_nsmul]

private lemma il_nf_M {ℓ : ℕ} (hℓ : ℓ.Prime) (e : il_P (K := K) ℓ → ℕ) :
    normalizedFactors (il_M ℓ e).prod = il_M ℓ e := by
  apply normalizedFactors_prod_of_prime
  intro p hp
  rw [il_M, Multiset.mem_sum] at hp
  obtain ⟨i, -, hi⟩ := hp
  have := Multiset.mem_of_mem_nsmul hi
  rw [Multiset.mem_singleton] at this
  rw [this]
  exact (il_mem_P hℓ i.2).1

private lemma il_norm_prod {ℓ : ℕ} (hℓ : ℓ.Prime) (e : il_P (K := K) ℓ → ℕ) :
    Ideal.absNorm (∏ i : il_P (K := K) ℓ, (i : Ideal (𝓞 K)) ^ e i) =
      ℓ ^ ∑ i : il_P (K := K) ℓ, e i * il_d ℓ (i : Ideal (𝓞 K)) := by
  rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, (il_mem_P hℓ i.2).2.1, ← pow_mul, mul_comm]

/-- Every ideal of norm `ℓ ^ k` is `∏ P ^ e_P` with `e_P` its multiplicity at `P`. -/
private lemma il_surj {ℓ k : ℕ} (hℓ : ℓ.Prime) (I : Ideal (𝓞 K)) (hI : Ideal.absNorm I = ℓ ^ k) :
    ∏ i : il_P (K := K) ℓ, (i : Ideal (𝓞 K)) ^ (Multiset.count (i : Ideal (𝓞 K)) (normalizedFactors I)) = I ∧
      ∑ i : il_P (K := K) ℓ, Multiset.count (i : Ideal (𝓞 K)) (normalizedFactors I) * il_d ℓ (i : Ideal (𝓞 K)) =
        k := by
  have hI0 : I ≠ 0 := by
    intro h0
    rw [h0, Ideal.zero_eq_bot, Ideal.absNorm_bot] at hI
    exact absurd hI.symm (pow_ne_zero _ hℓ.ne_zero)
  set e : il_P (K := K) ℓ → ℕ := fun i => Multiset.count (i : Ideal (𝓞 K)) (normalizedFactors I) with he
  have hM : il_M ℓ e = normalizedFactors I := by
    ext Q
    rw [il_count_M]
    split_ifs with h
    · rfl
    · symm
      rw [Multiset.count_eq_zero]
      intro hQ
      exact h (il_factor hℓ hI hQ).1
  have hprod : ∏ i : il_P (K := K) ℓ, (i : Ideal (𝓞 K)) ^ e i = I := by
    rw [← il_prod_M, hM]
    exact associated_iff_eq.mp (prod_normalizedFactors hI0)
  refine ⟨hprod, ?_⟩
  have h1 := il_norm_prod hℓ e
  rw [hprod, hI] at h1
  exact (Nat.pow_right_injective hℓ.two_le h1).symm

private lemma il_inj {ℓ : ℕ} (hℓ : ℓ.Prime) {e e' : il_P (K := K) ℓ → ℕ}
    (h : ∏ i : il_P (K := K) ℓ, (i : Ideal (𝓞 K)) ^ e i = ∏ i : il_P (K := K) ℓ, (i : Ideal (𝓞 K)) ^ e' i) :
    e = e' := by
  have h1 : il_M ℓ e = il_M ℓ e' := by
    rw [← il_nf_M hℓ e, ← il_nf_M hℓ e', il_prod_M, il_prod_M, h]
  funext i
  have h2 := congrArg (Multiset.count (i : Ideal (𝓞 K))) h1
  rw [il_count_M, il_count_M, dif_pos i.2, dif_pos i.2] at h2
  exact h2

private lemma il_card {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = ℓ ^ k} =
      Nat.card {e : il_P (K := K) ℓ → ℕ // ∑ i, e i * il_d ℓ (i : Ideal (𝓞 K)) = k} := by
  symm
  apply Nat.card_eq_of_bijective (fun e => (⟨∏ i : il_P (K := K) ℓ, (i : Ideal (𝓞 K)) ^ e.1 i,
    by rw [il_norm_prod hℓ, e.2]⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = ℓ ^ k}))
  constructor
  · intro e e' h
    exact Subtype.ext (il_inj hℓ (congrArg Subtype.val h))
  · rintro ⟨I, hI⟩
    obtain ⟨h1, h2⟩ := il_surj hℓ I hI
    exact ⟨⟨_, h2⟩, Subtype.ext h1⟩

private lemma il_sum_le {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∑ i : il_P (K := K) ℓ, il_d ℓ (i : Ideal (𝓞 K)) ≤ Module.finrank ℚ K := by
  obtain ⟨-, h2⟩ := il_surj hℓ (Ideal.span {(ℓ : 𝓞 K)}) (il_norm_span ℓ)
  rw [← h2]
  apply Finset.sum_le_sum
  intro i _
  have hpos : 1 ≤ Multiset.count (i : Ideal (𝓞 K)) (normalizedFactors (Ideal.span {(ℓ : 𝓞 K)})) := by
    have hi : (i : Ideal (𝓞 K)) ∈ normalizedFactors (Ideal.span {(ℓ : 𝓞 K)}) :=
      Multiset.mem_toFinset.mp i.2
    exact Multiset.one_le_count_iff_mem.mpr hi
  nlinarith

end LarsenShiftedCarmichael.P246nIL

open LarsenShiftedCarmichael.P246nIL in
open NumberField in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_ideal_local (K : Type) [Field K] [NumberField K] (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ (g : ℕ) (d : Fin g → ℕ), (∀ i, 1 ≤ d i) ∧ ∑ i, d i ≤ Module.finrank ℚ K ∧
      ∀ k : ℕ, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = ℓ ^ k} =
        Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k} := by
  classical
  let ι := il_P (K := K) ℓ
  let eq : Fin ι.card ≃ ι := ι.equivFin.symm
  refine ⟨ι.card, fun i => il_d ℓ ((eq i : ι) : Ideal (𝓞 K)), fun i => (il_mem_P hℓ (eq i).2).2.2, ?_, ?_⟩
  · calc ∑ i : Fin ι.card, il_d ℓ ((eq i : ι) : Ideal (𝓞 K))
        = ∑ j : ι, il_d ℓ (j : Ideal (𝓞 K)) := Equiv.sum_comp eq (fun j : ι => il_d ℓ (j : Ideal (𝓞 K)))
      _ ≤ Module.finrank ℚ K := il_sum_le hℓ
  · intro k
    rw [il_card hℓ k]
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (Equiv.arrowCongr eq.symm (Equiv.refl ℕ)) ?_
    intro e
    simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply, Equiv.symm_symm]
    rw [← Equiv.sum_comp eq.symm]
    simp only [Equiv.apply_symm_apply]
    exact Iff.rfl
