/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_ideal_mult`, Prove2Me theorem 9f122b42-b338-5f95-9942-08a6b8db32e0
  https://prove2.me/theorems/9f122b42-b338-5f95-9942-08a6b8db32e0
Submission f9ae8f9f-6d43-4ad6-9e77-1f1324b83323 by vincentmele,
  submitted 2026-12-30 05:01 UTC, accepted 2026-12-30 05:01 UTC.
Statement by vincentmele, published 2026-12-30 04:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:01 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_ideal_mult`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! The number of ideals of norm `n` of a number field is multiplicative: for coprime `m, n` the map
`(I, J) ↦ I * J` is a bijection from pairs of ideals of norms `m` and `n` onto the ideals of norm `m n`. -/

namespace LarsenShiftedCarmichael.P246nIM

open NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma im_one_mem {m n : ℕ} (hmn : m.Coprime n) {I J : Ideal (𝓞 K)} (hm : (m : 𝓞 K) ∈ I)
    (hn : (n : 𝓞 K) ∈ J) : I ⊔ J = ⊤ := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hmn
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : 𝓞 K) = (u : 𝓞 K) * m + (v : 𝓞 K) * n := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) huv
    push_cast at this
    exact this.symm
  rw [h1]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hm))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hn))

private lemma im_norm_mem (I : Ideal (𝓞 K)) {m : ℕ} (hI : Ideal.absNorm I = m) : (m : 𝓞 K) ∈ I := by
  have := Ideal.absNorm_mem I
  rwa [hI] at this

private lemma im_le {I J I' J' : Ideal (𝓞 K)} (h : I * J = I' * J') (hc : I ⊔ J' = ⊤) : I' ≤ I := by
  calc I' = I' * (I ⊔ J') := by rw [hc, Ideal.mul_top]
    _ = I' * I ⊔ I' * J' := Ideal.mul_sup _ _ _
    _ ≤ I := sup_le Ideal.mul_le_right (by rw [← h]; exact Ideal.mul_le_left)

private lemma im_arith {a b m n d : ℕ} (hmn : m.Coprime n) (hm : 0 < m) (hn : 0 < n) (hab : a * b = m * n)
    (ha : a ∣ m ^ d) (hb : b ∣ n ^ d) : a = m ∧ b = n := by
  have hcopa : a.Coprime n := Nat.Coprime.coprime_dvd_left ha (Nat.Coprime.pow_left d hmn)
  have hcopb : b.Coprime m := Nat.Coprime.coprime_dvd_left hb (Nat.Coprime.pow_left d hmn.symm)
  have ham : a ∣ m := hcopa.dvd_of_dvd_mul_right ⟨b, by rw [← hab]⟩
  have hbn : b ∣ n := hcopb.dvd_of_dvd_mul_left ⟨a, by rw [← hab, mul_comm]⟩
  obtain ⟨u, hu⟩ := ham
  obtain ⟨v, hv⟩ := hbn
  have hab0 : 0 < a * b := by rw [hab]; positivity
  have h1 : a * b * 1 = a * b * (u * v) := by
    calc a * b * 1 = m * n := by rw [mul_one, hab]
      _ = a * b * (u * v) := by rw [hu, hv]; ring
  have huv : u * v = 1 := (Nat.eq_of_mul_eq_mul_left hab0 h1).symm
  have hu1 : u = 1 := Nat.eq_one_of_mul_eq_one_right huv
  have hv1 : v = 1 := Nat.eq_one_of_mul_eq_one_left huv
  exact ⟨by rw [hu, hu1, mul_one], by rw [hv, hv1, mul_one]⟩

private lemma im_card_one : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ((Ideal.absNorm_eq_one_iff.mp a.2).trans
    (Ideal.absNorm_eq_one_iff.mp b.2).symm)⟩, ⟨⟨⊤, Ideal.absNorm_top⟩⟩⟩

private lemma im_prod_eq (L : Ideal (𝓞 K)) {m n : ℕ} (hmn : m.Coprime n) (hL : Ideal.absNorm L = m * n) :
    (L ⊔ Ideal.span {(m : 𝓞 K)}) * (L ⊔ Ideal.span {(n : 𝓞 K)}) = L := by
  apply le_antisymm
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem, ← Nat.cast_mul]
    exact im_norm_mem L hL
  · have htop : Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)} = ⊤ :=
      im_one_mem hmn (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _)
    calc L = L * (Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)}) := by rw [htop, Ideal.mul_top]
      _ = L * Ideal.span {(m : 𝓞 K)} ⊔ L * Ideal.span {(n : 𝓞 K)} := Ideal.mul_sup _ _ _
      _ ≤ _ := by
        refine sup_le ?_ ?_
        · rw [mul_comm (L ⊔ _)]
          exact Ideal.mul_mono le_sup_left le_sup_right
        · exact Ideal.mul_mono le_sup_left le_sup_right

private lemma im_main (m n : ℕ) (hmn : m.Coprime n) (hm : 0 < m) (hn : 0 < n) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} =
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} *
        Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [← Nat.card_prod]
  symm
  apply Nat.card_eq_of_bijective (fun p => (⟨p.1.1 * p.2.1, by rw [map_mul, p.1.2, p.2.2]⟩ :
    {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n}))
  constructor
  · rintro ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ ⟨⟨I', hI'⟩, ⟨J', hJ'⟩⟩ h
    simp only [Subtype.mk.injEq] at h
    have h1 : I' ≤ I := im_le h (im_one_mem hmn (im_norm_mem I hI) (im_norm_mem J' hJ'))
    have h2 : I ≤ I' := im_le h.symm (im_one_mem hmn (im_norm_mem I' hI') (im_norm_mem J hJ))
    have hII : I = I' := le_antisymm h2 h1
    subst hII
    have hI0 : I ≠ 0 := by
      intro h0
      rw [h0, Ideal.zero_eq_bot, Ideal.absNorm_bot] at hI
      omega
    have hJJ : J = J' := mul_left_cancel₀ hI0 h
    subst hJJ
    rfl
  · rintro ⟨L, hL⟩
    have hprod := im_prod_eq L hmn hL
    have hnorm : Ideal.absNorm (L ⊔ Ideal.span {(m : 𝓞 K)}) * Ideal.absNorm (L ⊔ Ideal.span {(n : 𝓞 K)}) =
        m * n := by rw [← map_mul, hprod, hL]
    have hdm : Ideal.absNorm (L ⊔ Ideal.span {(m : 𝓞 K)}) ∣ m ^ Module.finrank ℤ (𝓞 K) := by
      rw [← Ideal.absNorm_span_natCast]
      exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
    have hdn : Ideal.absNorm (L ⊔ Ideal.span {(n : 𝓞 K)}) ∣ n ^ Module.finrank ℤ (𝓞 K) := by
      rw [← Ideal.absNorm_span_natCast]
      exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
    obtain ⟨h1, h2⟩ := im_arith hmn hm hn hnorm hdm hdn
    exact ⟨(⟨_, h1⟩, ⟨_, h2⟩), Subtype.ext hprod⟩

end LarsenShiftedCarmichael.P246nIM

open LarsenShiftedCarmichael.P246nIM in
open NumberField in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_ideal_mult (K : Type) [Field K] [NumberField K] (m n : ℕ) (hmn : m.Coprime n) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} =
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} * Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hn : n = 1 := Nat.coprime_zero_left _ |>.mp hmn
    subst hn
    rw [im_card_one, mul_one, mul_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm1 : m = 1 := Nat.coprime_zero_right _ |>.mp hmn
    subst hm1
    rw [im_card_one, one_mul, one_mul]
  exact im_main m n hmn hm hn
