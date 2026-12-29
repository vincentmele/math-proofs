/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.thm_1_2_mod12`, Prove2Me theorem 3be1f904-a8a4-5ff4-bb75-a12b4ca8915c
  https://prove2.me/theorems/3be1f904-a8a4-5ff4-bb75-a12b4ca8915c
Submission dfeb250f-a228-4434-9d69-8b52ce1be90b by vincentmele,
  submitted 2026-12-27 02:31 UTC, accepted 2026-12-27 02:32 UTC.
Statement by vincentmele, published 2026-12-26 20:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:32 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_thm_1_2_mod12`;
  17 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_cor_2_5

open L2MinusVanishing Polynomial

namespace P245BMod

private lemma quad_discr (a b : ℤ) : (quadPoly a b).discr = a ^ 2 - 4 * b := by
  have hdeg : (quadPoly a b).degree = 2 := by
    unfold quadPoly; compute_degree!
  rw [discr_of_degree_eq_two hdeg]
  simp only [quadPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private lemma quad_coeff0 (a b : ℤ) : (quadPoly a b).coeff 0 = b := by
  simp only [quadPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private lemma quad_monic (a b : ℤ) : (quadPoly a b).Monic := by
  unfold quadPoly; monicity!

private lemma quad_natDegree (a b : ℤ) : (quadPoly a b).natDegree = 2 := by
  unfold quadPoly; compute_degree!

private lemma span_pair_of_dvd {R : Type*} [CommRing R] (f g : R) (h : f ∣ g) :
    Ideal.span {g, f} = Ideal.span {f} := by
  rw [Ideal.span_insert, sup_eq_right]
  exact Ideal.span_singleton_le_span_singleton.2 h

private lemma top_of_unit {R : Type*} [CommRing R] (f g : R)
    (h : IsUnit (Ideal.Quotient.mk (Ideal.span {f}) g)) : Ideal.span {g, f} = ⊤ := by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  obtain ⟨u', rfl⟩ := Ideal.Quotient.mk_surjective u
  have h0 : Ideal.Quotient.mk (Ideal.span {f}) (g * u' - 1) = 0 := by
    rw [map_sub, map_mul, hu, map_one, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  obtain ⟨c, hc⟩ := h0
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : R) = g * u' - f * c := by rw [← hc]; ring
  rw [h1]
  exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

private lemma liar_of_data (n : ℕ) (a b : ℤ) (hno : Odd n) (hn1 : 1 < n) (hnp : ¬ n.Prime)
    (hgcd : Int.gcd (n : ℤ) (b * (a ^ 2 - 4 * b)) = 1) (hjac : jacobiSym (a ^ 2 - 4 * b) n = -1)
    (f : (ZMod n)[X]) (hf : (quadPoly a b).map (Int.castRingHom (ZMod n)) = f)
    (h1 : Ideal.span {(X : (ZMod n)[X]) ^ n - X, f} = ⊤)
    (h2 : f ∣ (X : (ZMod n)[X]) ^ (n ^ 2) - X)
    (h3 : f ∣ f.comp ((X : (ZMod n)[X]) ^ n)) : IsMinusLiar n a b := by
  have : Fact (1 < n) := ⟨hn1⟩
  have hdeg : f.natDegree = 2 := by
    rw [← hf, (quad_monic a b).natDegree_map, quad_natDegree]
  have hmonic : f.Monic := by rw [← hf]; exact (quad_monic a b).map _
  unfold IsMinusLiar WilliamsClasses.FrobeniusPseudoprime WilliamsClasses.FrobeniusPRP
  refine ⟨by rw [quad_discr]; exact hjac, hnp, quad_monic a b, hno, hn1, ?_,
    fun i => if i = 1 then 1 else f, fun i => if i = 2 then 1 else f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [quad_coeff0, quad_discr]; exact hgcd
  · simpa using hf.symm
  · rw [quad_natDegree]
    intro i hi1 hi2
    interval_cases i
    · refine ⟨by simp, ?_, by simp⟩
      simpa using h1
    · refine ⟨by simpa using hmonic, ?_, by simp⟩
      simpa using span_pair_of_dvd f _ h2
  · rw [quad_natDegree]; simp
  · rw [quad_natDegree]
    intro i hi1 hi2
    interval_cases i
    simpa using h3
  · rw [quad_natDegree, quad_discr]
    have : (Finset.Icc 1 2).filter Even = {2} := by decide
    rw [this]
    simp [hdeg, hjac]

private lemma unit_two (n : ℕ) (hno : Odd n) (Q : Type*) [CommRing Q] (φ : ZMod n →+* Q) : IsUnit (2 : Q) := by
  have h2u : IsUnit ((2 : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 hno)
  have := h2u.map φ
  rwa [map_natCast, Nat.cast_ofNat] at this

private lemma unit_three (n : ℕ) (h3 : n % 3 = 2) (Q : Type*) [CommRing Q] (φ : ZMod n →+* Q) :
    IsUnit (3 : Q) := by
  have hc : Nat.Coprime 3 n := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
  have h3u : IsUnit ((3 : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime 3 n).2 hc
  have := h3u.map φ
  rwa [map_natCast, Nat.cast_ofNat] at this

private lemma powA {Q : Type*} [CommRing Q] (x : Q) (hf0 : x ^ 2 + 1 = 0) (m : ℕ) (hm : m % 4 = 3) :
    x ^ m = -x ∧ x ^ (m ^ 2) = x := by
  have hx4 : x ^ 4 = 1 := by linear_combination (x ^ 2 - 1) * hf0
  obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [hq, pow_add, pow_mul, hx4, one_pow, one_mul]
    linear_combination x * hf0
  · have : m ^ 2 = 4 * (4 * q ^ 2 + 6 * q + 2) + 1 := by rw [hq]; ring
    rw [this, pow_succ, pow_mul, hx4, one_pow, one_mul]

private lemma powB {Q : Type*} [CommRing Q] (x : Q) (hf0 : x ^ 2 + x + 1 = 0) (m : ℕ) (hm : m % 3 = 2) :
    x ^ m = x ^ 2 ∧ x ^ (m ^ 2) = x := by
  have hx3 : x ^ 3 = 1 := by linear_combination (x - 1) * hf0
  obtain ⟨q, hq⟩ : ∃ q, m = 3 * q + 2 := ⟨m / 3, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [hq, pow_add, pow_mul, hx3, one_pow, one_mul]
  · have : m ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by rw [hq]; ring
    rw [this, pow_succ, pow_mul, hx3, one_pow, one_mul]

private lemma caseA (n : ℕ) (hno : Odd n) (h4 : n % 4 = 3) :
    Ideal.span {(X : (ZMod n)[X]) ^ n - X, (X ^ 2 + 1 : (ZMod n)[X])} = ⊤ ∧
    (X ^ 2 + 1 : (ZMod n)[X]) ∣ (X : (ZMod n)[X]) ^ (n ^ 2) - X ∧
    (X ^ 2 + 1 : (ZMod n)[X]) ∣ (X ^ 2 + 1 : (ZMod n)[X]).comp ((X : (ZMod n)[X]) ^ n) := by
  set f : (ZMod n)[X] := X ^ 2 + 1 with hfdef
  set x : (ZMod n)[X] ⧸ Ideal.span {f} := Ideal.Quotient.mk (Ideal.span {f}) X with hx
  have hmk : ∀ g : (ZMod n)[X], Ideal.Quotient.mk (Ideal.span {f}) g = 0 → f ∣ g :=
    fun g => (Ideal.Quotient.eq_zero_iff_dvd f g).1
  have hf0 : x ^ 2 + 1 = 0 := by
    have : Ideal.Quotient.mk (Ideal.span {f}) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    simpa [hfdef, hx] using this
  obtain ⟨hxn, hxn2⟩ := powA x hf0 n h4
  refine ⟨?_, ?_, ?_⟩
  · apply top_of_unit
    have hux : IsUnit x := by
      exact IsUnit.of_mul_eq_one (-x) (by linear_combination (-1 : _) * hf0)
    have hu2 : IsUnit (2 : (ZMod n)[X] ⧸ Ideal.span {f}) :=
      unit_two n hno _ ((Ideal.Quotient.mk (Ideal.span {f})).comp C)
    have : Ideal.Quotient.mk (Ideal.span {f}) ((X : (ZMod n)[X]) ^ n - X) = -(2 * x) := by
      rw [map_sub, map_pow, ← hx, hxn]; ring
    rw [this]
    exact (hu2.mul hux).neg
  · apply hmk
    rw [map_sub, map_pow, ← hx, hxn2, sub_self]
  · apply hmk
    have : f.comp ((X : (ZMod n)[X]) ^ n) = (X ^ n) ^ 2 + 1 := by simp [hfdef]
    rw [this, map_add, map_pow, map_pow, ← hx, hxn, map_one]
    linear_combination hf0

private lemma caseB (n : ℕ) (h3 : n % 3 = 2) :
    Ideal.span {(X : (ZMod n)[X]) ^ n - X, (X ^ 2 + X + 1 : (ZMod n)[X])} = ⊤ ∧
    (X ^ 2 + X + 1 : (ZMod n)[X]) ∣ (X : (ZMod n)[X]) ^ (n ^ 2) - X ∧
    (X ^ 2 + X + 1 : (ZMod n)[X]) ∣ (X ^ 2 + X + 1 : (ZMod n)[X]).comp ((X : (ZMod n)[X]) ^ n) := by
  set f : (ZMod n)[X] := X ^ 2 + X + 1 with hfdef
  set x : (ZMod n)[X] ⧸ Ideal.span {f} := Ideal.Quotient.mk (Ideal.span {f}) X with hx
  have hmk : ∀ g : (ZMod n)[X], Ideal.Quotient.mk (Ideal.span {f}) g = 0 → f ∣ g :=
    fun g => (Ideal.Quotient.eq_zero_iff_dvd f g).1
  have hf0 : x ^ 2 + x + 1 = 0 := by
    have : Ideal.Quotient.mk (Ideal.span {f}) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    simpa [hfdef, hx] using this
  have hx3 : x ^ 3 = 1 := by linear_combination (x - 1) * hf0
  obtain ⟨hxn, hxn2⟩ := powB x hf0 n h3
  refine ⟨?_, ?_, ?_⟩
  · apply top_of_unit
    have hu3 : IsUnit (3 : (ZMod n)[X] ⧸ Ideal.span {f}) :=
      unit_three n h3 _ ((Ideal.Quotient.mk (Ideal.span {f})).comp C)
    have hux : IsUnit x := by
      exact IsUnit.of_mul_eq_one (x ^ 2) (by linear_combination hx3)
    have hux1 : IsUnit (x - 1) := by
      refine isUnit_of_mul_isUnit_left (y := x + 2) ?_
      have : (x - 1) * (x + 2) = -3 := by linear_combination hf0
      rw [this]; exact hu3.neg
    have : Ideal.Quotient.mk (Ideal.span {f}) ((X : (ZMod n)[X]) ^ n - X) = x * (x - 1) := by
      rw [map_sub, map_pow, ← hx, hxn]; ring
    rw [this]
    exact hux.mul hux1
  · apply hmk
    rw [map_sub, map_pow, ← hx, hxn2, sub_self]
  · apply hmk
    have : f.comp ((X : (ZMod n)[X]) ^ n) = (X ^ n) ^ 2 + X ^ n + 1 := by simp [hfdef]
    rw [this, map_add, map_add, map_pow, map_pow, ← hx, hxn, map_one]
    linear_combination hf0 + x * hx3

private lemma jac_A (n : ℕ) (hno : Odd n) (h4 : n % 4 = 3) :
    jacobiSym ((0 : ℤ) ^ 2 - 4 * 1) n = -1 := by
  have h : ((0 : ℤ) ^ 2 - 4 * 1) = -((2 : ℤ) ^ 2) := by norm_num
  have hg : Int.gcd 2 (n : ℤ) = 1 := by
    have h1 := Int.gcd_natCast_natCast 2 n
    rw [Nat.cast_ofNat] at h1
    rw [h1]; exact Nat.coprime_two_left.2 hno
  rw [h, jacobiSym.neg _ hno, jacobiSym.sq_one' hg, ZMod.χ₄_nat_three_mod_four h4]
  norm_num

private lemma gcd_A (n : ℕ) (h4 : n % 4 = 3) : Int.gcd (n : ℤ) (1 * ((0 : ℤ) ^ 2 - 4 * 1)) = 1 := by
  have e : (1 * ((0 : ℤ) ^ 2 - 4 * 1)) = -((4 : ℕ) : ℤ) := by norm_num
  rw [e, Int.gcd_neg, Int.gcd_natCast_natCast, Nat.gcd_comm, Nat.gcd_rec, h4]
  norm_num

private lemma jac_B (n : ℕ) (hno : Odd n) (h3 : n % 3 = 2) :
    jacobiSym ((1 : ℤ) ^ 2 - 4 * 1) n = -1 := by
  have h : ((1 : ℤ) ^ 2 - 4 * 1) = -((3 : ℕ) : ℤ) := by norm_num
  rw [h, jacobiSym.neg _ hno]
  have hn3 : jacobiSym (n : ℤ) 3 = -1 := by
    rw [jacobiSym.mod_left]
    have : (n : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
    rw [this]
    norm_num
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.1 hno) with h1 | h1
  · have := jacobiSym.quadratic_reciprocity_one_mod_four h1 (show Odd 3 by decide)
    rw [ZMod.χ₄_nat_one_mod_four h1, ← this, hn3]; norm_num
  · have := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := n) (by norm_num) h1
    rw [ZMod.χ₄_nat_three_mod_four h1, this, hn3]; norm_num

private lemma gcd_B (n : ℕ) (h3 : n % 3 = 2) : Int.gcd (n : ℤ) (1 * ((1 : ℤ) ^ 2 - 4 * 1)) = 1 := by
  have e : (1 * ((1 : ℤ) ^ 2 - 4 * 1)) = -((3 : ℕ) : ℤ) := by norm_num
  rw [e, Int.gcd_neg, Int.gcd_natCast_natCast, Nat.gcd_comm, Nat.gcd_rec, h3]
  norm_num

end P245BMod

open P245BMod in
theorem _root_.P2MRelease.sol_L2MinusVanishing_thm_1_2_mod12 (n : ℕ) (hn : IsOddComposite n) :
    (n % 4 = 3 → IsMinusLiar n 0 1 ∧ 1 ≤ L2minus n) ∧
    (n % 3 = 2 → IsMinusLiar n 1 1 ∧ 1 ≤ L2minus n) ∧
    (n % 4 = 1 → 3 ∣ n → L2minus n = 0) ∧
    (n % 12 = 9 → L2minus n = 0) ∧
    (IsSquare n → L2minus n = 0) ∧
    (n % 12 = 1 → 7 ∣ n → L2minus n = 0) := by
  obtain ⟨hno, hn1, hnp⟩ := hn
  obtain ⟨c1, c2, -, c4, c5, c6, -⟩ := cor_2_5 n ⟨hno, hn1, hnp⟩
  refine ⟨fun h4 => ⟨?_, c1 h4⟩, fun h3 => ⟨?_, c2 h3⟩, c4, fun h => c4 (by omega) (by omega), c6, c5⟩
  · obtain ⟨h1, h2, h3⟩ := caseA n hno h4
    exact liar_of_data n 0 1 hno hn1 hnp (gcd_A n h4) (jac_A n hno h4) _ (by simp [quadPoly]) h1 h2 h3
  · obtain ⟨h1, h2, h3'⟩ := caseB n h3
    exact liar_of_data n 1 1 hno hn1 hnp (gcd_B n h3) (jac_B n hno h3) _ (by simp [quadPoly]) h1 h2 h3'
