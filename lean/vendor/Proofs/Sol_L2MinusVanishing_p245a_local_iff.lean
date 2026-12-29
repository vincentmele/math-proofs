/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245a_local_iff`, Prove2Me theorem e2d2fae9-99eb-5b80-a417-3255c9591f6b
  https://prove2.me/theorems/e2d2fae9-99eb-5b80-a417-3255c9591f6b
Submission e7c1d32a-8dd1-43c1-bd0d-51fca5ac7160 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC.
Statement by vincentmele, published 2026-12-27 01:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245a_local_iff`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing
namespace LocAux
open Polynomial

variable {R : Type*} [CommRing R]

private lemma deg (a b : ℤ) : (quadPoly a b).degree = 2 := by
  unfold quadPoly; compute_degree!

private lemma discr_eq (a b : ℤ) : (quadPoly a b).discr = a ^ 2 - 4 * b := by
  rw [discr_of_degree_eq_two (deg a b)]
  simp only [quadPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private lemma map_eq (m : ℕ) (a b : ℤ) :
    (quadPoly a b).map (Int.castRingHom (ZMod m)) = X ^ 2 + C (a : ZMod m) * X + C (b : ZMod m) := by
  simp [quadPoly]

private lemma span_eq (H f : R[X]) (h : f ∣ H) : Ideal.span {H, f} = Ideal.span {f} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact Ideal.mem_span_singleton.2 h
    · exact Ideal.mem_span_singleton_self _
  · exact Ideal.span_mono (by intro x hx; simp at hx ⊢; right; exact hx)

private lemma fwd (a b : R) (n : ℕ) (hD : IsUnit (a ^ 2 - 4 * b))
    (h2 : Ideal.span {(X : R[X]) ^ n - X, X ^ 2 + C a * X + C b} = ⊤)
    (h4 : (X ^ 2 + C a * X + C b : R[X]) ∣ (X ^ 2 + C a * X + C b).comp (X ^ n)) :
    (X ^ 2 + C a * X + C b : R[X]) ∣ X ^ n + X + C a := by
  set f : R[X] := X ^ 2 + C a * X + C b with hf
  have h1 : (1 : R[X]) ∈ Ideal.span {(X : R[X]) ^ n - X, f} := by rw [h2]; trivial
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 h1
  have hcomp : f.comp (X ^ n) = f + (X ^ n - X) * (X ^ n + X + C a) := by
    simp only [hf]; simp; ring
  have hd : f ∣ (X ^ n - X) * (X ^ n + X + C a) := by
    have : f ∣ f.comp (X ^ n) - f := dvd_sub h4 dvd_rfl
    rw [hcomp] at this; simpa using this
  have : (X ^ n + X + C a : R[X]) = u * ((X ^ n - X) * (X ^ n + X + C a)) + (v * (X ^ n + X + C a)) * f := by
    calc (X ^ n + X + C a : R[X]) = (u * (X ^ n - X) + v * f) * (X ^ n + X + C a) := by rw [huv]; ring
      _ = _ := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_left _ _)

private lemma bwd (a b : R) (n : ℕ) (hD : IsUnit (a ^ 2 - 4 * b))
    (h : (X ^ 2 + C a * X + C b : R[X]) ∣ X ^ n + X + C a) :
    Ideal.span {(X : R[X]) ^ n - X, X ^ 2 + C a * X + C b} = ⊤ ∧
    (X ^ 2 + C a * X + C b : R[X]) ∣ X ^ (n ^ 2) - X ∧
    (X ^ 2 + C a * X + C b : R[X]) ∣ (X ^ 2 + C a * X + C b).comp (X ^ n) := by
  set f : R[X] := X ^ 2 + C a * X + C b with hf
  have hcomp : f.comp (X ^ n) = f + (X ^ n - X) * (X ^ n + X + C a) := by
    simp only [hf]; simp; ring
  refine ⟨?_, ?_, ?_⟩
  · set I := Ideal.span {(X : R[X]) ^ n - X, f} with hI
    have hfI : f ∈ I := Ideal.subset_span (by simp)
    have hXI : (X : R[X]) ^ n - X ∈ I := Ideal.subset_span (by simp)
    have hhI : (X ^ n + X + C a : R[X]) ∈ I := by
      obtain ⟨c, hc⟩ := h
      rw [hc]; exact I.mul_mem_right _ hfI
    have h2 : (2 * X + C a : R[X]) ∈ I := by
      have : (2 * X + C a : R[X]) = (X ^ n + X + C a) - (X ^ n - X) := by ring
      rw [this]; exact I.sub_mem hhI hXI
    have h3 : (C (a ^ 2 - 4 * b) : R[X]) ∈ I := by
      have : (C (a ^ 2 - 4 * b) : R[X]) = (2 * X + C a) * (2 * X + C a) - 4 * f := by
        rw [hf]; simp only [map_sub, map_pow, map_mul, map_ofNat]; ring
      rw [this]; exact I.sub_mem (I.mul_mem_left _ h2) (I.mul_mem_left _ hfI)
    obtain ⟨w, hw⟩ := hD.exists_left_inv
    have : (1 : R[X]) = C w * C (a ^ 2 - 4 * b) := by rw [← C_mul, hw]; simp
    rw [Ideal.eq_top_iff_one, this]
    exact I.mul_mem_left _ h3
  · -- X ^ (n ^ 2) ≡ X
    have hφ : f.comp (-X - C a) = f := by
      simp only [hf]; simp; ring
    have hdvd1 : f ∣ (-X - C a) ^ n - X := by
      obtain ⟨c, hc⟩ := h
      have := congrArg (fun P : R[X] => P.comp (-X - C a)) hc
      simp only [mul_comp, hφ] at this
      have e1 : (X ^ n + X + C a : R[X]).comp (-X - C a) = (-X - C a) ^ n - X := by
        simp only [add_comp, pow_comp, X_comp, C_comp]; ring
      rw [e1] at this
      exact ⟨_, this⟩
    have h5 : f ∣ (X ^ n : R[X]) ^ n - (-X - C a) ^ n := by
      have := sub_dvd_pow_sub_pow (X ^ n : R[X]) (-X - C a) n
      have e : (X ^ n : R[X]) - (-X - C a) = X ^ n + X + C a := by ring
      rw [e] at this
      exact dvd_trans h this
    have e2 : (X : R[X]) ^ (n ^ 2) - X = ((X ^ n) ^ n - (-X - C a) ^ n) + ((-X - C a) ^ n - X) := by
      rw [sq, pow_mul]; ring
    rw [e2]; exact dvd_add h5 hdvd1
  · rw [hcomp]; exact dvd_add dvd_rfl (dvd_mul_of_dvd_right h _)

end LocAux

open LocAux Polynomial in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245a_local_iff (n p r : ℕ) (a b : ℤ) :
    LocalMinusTest n p r a b ↔
      (IsUnit (((a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r)))) ∧ ¬ (p : ℤ) ∣ b ∧
        (X ^ 2 + C (a : ZMod (p ^ r)) * X + C (b : ZMod (p ^ r))) ∣ (X ^ n + X + C (a : ZMod (p ^ r)))) := by
  unfold LocalMinusTest
  rw [discr_eq, map_eq]
  push_cast
  constructor
  · rintro ⟨hu, hb, h2, h3, h4⟩
    exact ⟨hu, hb, fwd _ _ n hu h2 h4⟩
  · rintro ⟨hu, hb, h⟩
    obtain ⟨h2, h3, h4⟩ := bwd _ _ n hu h
    exact ⟨hu, hb, h2, LocAux.span_eq _ _ h3, h4⟩
