/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210h_power_eq`, Prove2Me theorem e38defbc-05ac-57e5-a193-cbc041ee8f16
  https://prove2.me/theorems/e38defbc-05ac-57e5-a193-cbc041ee8f16
Submission 633f2c5e-2b16-4287-8ad4-92ea79060a2a by vincentmele,
  submitted 2026-12-24 16:58 UTC, accepted 2026-12-24 16:59 UTC.
Statement by vincentmele, published 2026-12-24 16:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 16:59 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210h_power_eq`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

open Polynomial

namespace P210h

private lemma X_pow_sub_X_dvd {R : Type*} [CommRing R] {q a b : ℕ} (hq : 1 ≤ q) (hb : 1 ≤ b)
    (hab : b ≤ a) (hd : (q - 1) ∣ (a - b)) :
    (X ^ q - X : R[X]) ∣ X ^ a - X ^ b := by
  obtain ⟨t, ht⟩ := hd
  have h1 : (X ^ q - X : R[X]) = X * (X ^ (q - 1) - 1) := by
    rw [mul_sub, mul_one, ← pow_succ']
    congr 2; omega
  have h2 : (X ^ a - X ^ b : R[X]) = X ^ b * (X ^ (a - b) - 1) := by
    rw [mul_sub, mul_one, ← pow_add]
    congr 2; omega
  rw [h1, h2]
  apply mul_dvd_mul
  · exact dvd_pow_self X (by omega)
  · rw [ht, pow_mul]
    simpa using sub_dvd_pow_sub_pow ((X ^ (q - 1)) : R[X]) 1 t

private lemma irr_dvd_H {p k J m : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hJ : ∀ r : ℕ, 1 ≤ r → r ≤ m → k ≡ p ^ J [MOD p ^ r - 1])
    {f : (ZMod p)[X]} (hf : Irreducible f) (hd : f.natDegree ≤ m) :
    f ∣ (X ^ k - X ^ (p ^ J) : (ZMod p)[X]) := by
  have hpos : 1 ≤ f.natDegree := hf.natDegree_pos
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h1 : f ∣ (X ^ (p ^ f.natDegree) - X : (ZMod p)[X]) := by
    have := (hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (k := ZMod p) (n := f.natDegree)).1
      dvd_rfl
    simpa [Nat.card_eq_fintype_card, ZMod.card] using this
  refine h1.trans ?_
  have hqpos : 1 ≤ p ^ f.natDegree := Nat.one_le_pow _ _ (by omega)
  have hbpos : 1 ≤ p ^ J := Nat.one_le_pow _ _ (by omega)
  have hcong := hJ f.natDegree hpos hd
  rcases le_total (p ^ J) k with hle | hle
  · exact X_pow_sub_X_dvd hqpos hbpos hle ((Nat.modEq_iff_dvd' hle).1 hcong.symm)
  · have := X_pow_sub_X_dvd (R := ZMod p) hqpos hk hle ((Nat.modEq_iff_dvd' hle).1 hcong)
    rw [← dvd_neg, neg_sub] at this
    exact this

private lemma dvd_pow_of_degree {p k J m : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hJ : ∀ r : ℕ, 1 ≤ r → r ≤ m → k ≡ p ^ J [MOD p ^ r - 1]) :
    ∀ t : ℕ, t ≤ m → ∀ g : (ZMod p)[X], g ≠ 0 → g.natDegree ≤ t →
      g ∣ (X ^ k - X ^ (p ^ J) : (ZMod p)[X]) ^ t := by
  intro t
  induction t with
  | zero =>
    intro _ g hg hdeg
    have : g.natDegree = 0 := by omega
    rw [pow_zero]
    have hu : IsUnit g :=
      Polynomial.isUnit_iff_degree_eq_zero.2 ((Polynomial.degree_eq_iff_natDegree_eq hg).2 this)
    exact hu.dvd
  | succ t ih =>
    intro htm g hg hdeg
    by_cases hu : IsUnit g
    · exact hu.dvd
    · obtain ⟨f, hf, hfg⟩ := WfDvdMonoid.exists_irreducible_factor hu hg
      obtain ⟨g', rfl⟩ := hfg
      have hg' : g' ≠ 0 := right_ne_zero_of_mul hg
      have hf0 : f ≠ 0 := hf.ne_zero
      have hdf : f.natDegree + g'.natDegree ≤ t + 1 := by
        rw [← Polynomial.natDegree_mul hf0 hg']; exact hdeg
      have hfpos : 1 ≤ f.natDegree := hf.natDegree_pos
      have hH := irr_dvd_H hk hJ hf (by omega)
      have hrest := ih (by omega) g' hg' (by omega)
      rw [pow_succ']
      exact mul_dvd_mul hH hrest

end P210h

theorem _root_.P2MRelease.sol_HigherCarmichael_p210h_power_eq (p m k J : ℕ) [Fact p.Prime] (hmp : m ≤ p) (hk : 1 ≤ k)
    (hJ : ∀ r : ℕ, 1 ≤ r → r ≤ m → k ≡ p ^ J [MOD p ^ r - 1])
    (A : Type) [CommRing A] [Algebra (ZMod p) A]
    (hgen : ∃ s : Finset A, s.card ≤ m ∧ Submodule.span (ZMod p) (s : Set A) = ⊤)
    (x : A) : x ^ (p * k) = x ^ (p ^ (J + 1)) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  obtain ⟨s, hcard, hspan⟩ := hgen
  have hfin : Module.Finite (ZMod p) A := Module.finite_def.2 ⟨s, hspan⟩
  have hfr : Module.finrank (ZMod p) A ≤ m := by
    have h := finrank_span_finset_le_card (R := ZMod p) s
    rw [Set.finrank, hspan, finrank_top] at h
    omega
  have hint : IsIntegral (ZMod p) x := IsIntegral.of_finite (ZMod p) x
  have hdeg : (minpoly (ZMod p) x).natDegree ≤ m :=
    (minpoly.natDegree_le (A := ZMod p) (B := A) (x := x)).trans hfr
  have hdvd := P210h.dvd_pow_of_degree (p := p) hk hJ m le_rfl (minpoly (ZMod p) x)
    (minpoly.ne_zero hint) hdeg
  obtain ⟨c, hc⟩ := hdvd
  have hz : (aeval x (X ^ k - X ^ (p ^ J) : (ZMod p)[X])) ^ m = 0 := by
    rw [← map_pow, hc, map_mul, minpoly.aeval, zero_mul]
  have hz2 : (aeval x (X ^ k - X ^ (p ^ J) : (ZMod p)[X])) ^ p = 0 := by
    exact pow_eq_zero_of_le hmp hz
  have hpoly : (X ^ k - X ^ (p ^ J) : (ZMod p)[X]) ^ p = X ^ (p * k) - X ^ (p ^ (J + 1)) := by
    rw [sub_pow_char, ← pow_mul, ← pow_mul, mul_comm k p, pow_succ]
  rw [← map_pow, hpoly] at hz2
  simpa [sub_eq_zero] using hz2
