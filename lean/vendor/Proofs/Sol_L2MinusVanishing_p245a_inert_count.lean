/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245a_inert_count`, Prove2Me theorem 44c0210d-4958-564c-a40a-f379e496f50b
  https://prove2.me/theorems/44c0210d-4958-564c-a40a-f379e496f50b
Submission 4849fb71-b418-47d6-a0c8-000914ec9ff5 by vincentmele,
  submitted 2026-12-27 02:12 UTC, accepted 2026-12-27 02:15 UTC.
Statement by vincentmele, published 2026-12-27 01:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:15 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245a_inert_count`;
  22 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245a_unit_iff
import Theorems.Thm_L2MinusVanishing_p245a_sqrt_lift
import Theorems.Thm_L2MinusVanishing_p245a_inert_omega

open L2MinusVanishing Polynomial
namespace InertCount

private lemma rootpair_dvd {T : Type*} [CommRing T] (α β : T) (hu : IsUnit (α - β)) (h : T[X])
    (ha : h.eval α = 0) (hb : h.eval β = 0) : (X - C α) * (X - C β) ∣ h := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 ha
  have hq0 : q.eval β = 0 := by
    rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hb
    have hu' : IsUnit (β - α) := by rw [← neg_sub]; exact hu.neg
    exact (hu'.mul_right_eq_zero).1 hb
  obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.2 hq0
  exact ⟨q', by rw [hq, hq']; ring⟩

private lemma quad_eq {T : Type*} [CommRing T] (x y α β : T) (hs : α + β = -x) (hpr : α * β = y) :
    (X ^ 2 + C x * X + C y : T[X]) = (X - C α) * (X - C β) := by
  have hx : x = -(α + β) := by rw [hs]; ring
  subst hx hpr
  simp only [map_neg, map_add, map_mul]
  ring

private lemma desc {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : Function.Injective φ) (f h : A[X])
    (hf : f.Monic) (hd : f.map φ ∣ h.map φ) : f ∣ h := by
  rw [← modByMonic_eq_zero_iff_dvd hf]
  apply Polynomial.map_injective φ hφ
  rw [map_modByMonic _ hf, (modByMonic_eq_zero_iff_dvd (hf.map _)).2 hd]
  simp

variable {p r n : ℕ} [Fact p.Prime]

/-- reduction of coefficients -/
private def piR (hr : r ≠ 0) : ZMod (p ^ r) →+* ZMod p := ZMod.castHom (dvd_pow_self p hr) (ZMod p)

private lemma unit_iff' (hr : r ≠ 0) (y : ZMod (p ^ r)) : IsUnit y ↔ piR hr y ≠ 0 :=
  p245a_unit_iff p r Fact.out hr y

private lemma two_unit (hp2 : p ≠ 2) (hr : r ≠ 0) : IsUnit (2 : ZMod (p ^ r)) := by
  rw [unit_iff' hr, piR, map_ofNat]
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)

private lemma unit_or (hr : r ≠ 0) (u v : ZMod (p ^ r)) (h : IsUnit (u - v)) : IsUnit u ∨ IsUnit v := by
  rw [unit_iff' hr] at h ⊢
  rw [unit_iff' hr]
  by_contra hc
  push Not at hc
  rw [map_sub, hc.1, hc.2] at h
  simp at h

private lemma nonsq_mul (hp2 : p ≠ 2) (a b : ZMod p) (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  have hb0 : b ≠ 0 := by rintro rfl; exact hb ⟨0, by simp⟩
  have h1 : a ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p ha0 with h | h
    · exact absurd ((ZMod.euler_criterion p ha0).2 h) ha
    · exact h
  have h2 : b ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hb0 with h | h
    · exact absurd ((ZMod.euler_criterion p hb0).2 h) hb
    · exact h
  exact (ZMod.euler_criterion p (mul_ne_zero ha0 hb0)).2 (by rw [mul_pow, h1, h2]; norm_num)

private abbrev SS (p r : ℕ) (D : ZMod (p ^ r)) := QuadraticAlgebra (ZMod (p ^ r)) D 0

private noncomputable instance (D : ZMod (p ^ r)) : Fintype (SS p r D) :=
  haveI : Finite (QuadraticAlgebra (ZMod (p ^ r)) D 0) :=
    Finite.of_equiv _ (QuadraticAlgebra.equivProd D 0).symm
  Fintype.ofFinite _

private def Psi (D : ZMod (p ^ r)) (α : SS p r D) : ZMod (p ^ r) × ZMod (p ^ r) :=
  (-(2 * α.re), α.re ^ 2 - D * α.im ^ 2)

private def IsOm (hr : r ≠ 0) (D : ZMod (p ^ r)) (n : ℕ) (α : SS p r D) : Prop :=
  α ^ (n ^ 2 - 1) = 1 ∧ α ^ n = star α ∧ piR hr α.im ≠ 0

open Classical in
private noncomputable def Om (hr : r ≠ 0) (D : ZMod (p ^ r)) (n : ℕ) : Finset (SS p r D) :=
  Finset.univ.filter fun α => IsOm hr D n α

open Classical in
private noncomputable def Gs (hr : r ≠ 0) (D : ZMod (p ^ r)) (n : ℕ) : Finset (ZMod (p ^ r) × ZMod (p ^ r)) :=
  Finset.univ.filter fun xy => IsUnit (xy.1 ^ 2 - 4 * xy.2) ∧
    ¬ IsSquare (piR hr (xy.1 ^ 2 - 4 * xy.2)) ∧ IsUnit xy.2 ∧
    (X ^ 2 + C xy.1 * X + C xy.2) ∣ (X ^ n + X + C xy.1)

private lemma sp (D : ZMod (p ^ r)) (α : SS p r D) :
    α + star α = -algebraMap _ _ (Psi D α).1 ∧ α * star α = algebraMap _ _ (Psi D α).2 := by
  rw [QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.algebraMap_eq]
  constructor
  · ext <;> simp [Psi] <;> ring
  · ext <;> simp [Psi] <;> ring

private lemma om_star (hr : r ≠ 0) (D : ZMod (p ^ r)) (α : SS p r D) (h : IsOm hr D n α) : IsOm hr D n (star α) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← star_pow, h1, star_one], ?_, ?_⟩
  · rw [← star_pow, h2]
  · simpa using h3

private lemma psi_star (D : ZMod (p ^ r)) (α : SS p r D) : Psi D (star α) = Psi D α := by
  simp [Psi]

private lemma isUnit_D (hr : r ≠ 0) (d0 : ZMod p) (hd0 : ¬ IsSquare d0) (D : ZMod (p ^ r))
    (hD : piR hr D = d0) : IsUnit D :=
  (unit_iff' hr D).2 (by rw [hD]; rintro rfl; exact hd0 ⟨0, by simp⟩)

private lemma norm_psi (D : ZMod (p ^ r)) (α : SS p r D) : α.norm = (Psi D α).2 := by
  simp [QuadraticAlgebra.norm_def, Psi]; ring

private lemma psi_mem (hp2 : p ≠ 2) (hr : r ≠ 0) (hn3 : 3 ≤ n) (d0 : ZMod p) (hd0 : ¬ IsSquare d0)
    (D : ZMod (p ^ r)) (hD : piR hr D = d0) (α : SS p r D) (hα : IsOm hr D n α) :
    Psi D α ∈ Gs hr D n := by
  classical
  obtain ⟨h1, h2, h3⟩ := hα
  have hv : IsUnit α.im := (unit_iff' hr _).2 h3
  have hm : n ^ 2 - 1 ≠ 0 := by
    have : 9 ≤ n ^ 2 := by nlinarith
    omega
  have hαu : IsUnit α := IsUnit.of_pow_eq_one h1 hm
  have hnorm : IsUnit (Psi D α).2 := by
    rw [← norm_psi]; exact QuadraticAlgebra.isUnit_iff_norm_isUnit.1 hαu
  have hDu := isUnit_D hr d0 hd0 D hD
  have h2u := two_unit hp2 hr
  have hΔ : (Psi D α).1 ^ 2 - 4 * (Psi D α).2 = (2 * α.im) ^ 2 * D := by simp [Psi]; ring
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, hnorm, ?_⟩
  · rw [hΔ]; exact ((h2u.mul hv).pow 2).mul hDu
  · rw [hΔ]
    rintro ⟨s, hs⟩
    rw [map_mul, map_pow, hD] at hs
    apply hd0
    have hc : piR hr (2 * α.im) ≠ 0 := (unit_iff' hr _).1 (h2u.mul hv)
    refine ⟨s * (piR hr (2 * α.im))⁻¹, ?_⟩
    field_simp
    linear_combination hs
  · obtain ⟨hsum, hprod⟩ := sp D α
    have hq := quad_eq _ _ α (star α) hsum hprod
    have hdiffu : IsUnit (α - star α) := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
      have : (α - star α).norm = -(D * (2 * α.im) * (2 * α.im)) := by
        simp [QuadraticAlgebra.norm_def]; ring
      rw [this]; exact ((hDu.mul (h2u.mul hv)).mul (h2u.mul hv)).neg
    apply desc (algebraMap (ZMod (p ^ r)) (SS p r D)) QuadraticAlgebra.algebraMap_injective
    · monicity!
    · have e1 : ((X ^ 2 + C (Psi D α).1 * X + C (Psi D α).2 : (ZMod (p ^ r))[X])).map
          (algebraMap (ZMod (p ^ r)) (SS p r D)) =
          X ^ 2 + C (algebraMap _ _ (Psi D α).1) * X + C (algebraMap _ _ (Psi D α).2) := by simp
      have e2 : ((X ^ n + X + C (Psi D α).1 : (ZMod (p ^ r))[X])).map
          (algebraMap (ZMod (p ^ r)) (SS p r D)) = X ^ n + X + C (algebraMap _ _ (Psi D α).1) := by simp
      rw [e1, e2, hq]
      apply rootpair_dvd α (star α) hdiffu
      · simp only [eval_add, eval_pow, eval_X, eval_C]
        rw [h2]; linear_combination hsum
      · simp only [eval_add, eval_pow, eval_X, eval_C]
        rw [← star_pow, h2, star_star]; linear_combination hsum

private lemma fiber_card (hp2 : p ≠ 2) (hr : r ≠ 0) (hn3 : 3 ≤ n) (d0 : ZMod p) (hd0 : ¬ IsSquare d0)
    (D : ZMod (p ^ r)) (hD : piR hr D = d0) (g : ZMod (p ^ r) × ZMod (p ^ r)) (hg : g ∈ Gs hr D n) :
    ((Om hr D n).filter fun α => Psi D α = g).card = 2 := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨a, b⟩ := g
  obtain ⟨-, hΔ, hns, hb, hdvd⟩ := Finset.mem_filter.1 hg
  simp only at hΔ hns hb hdvd
  have hDu := isUnit_D hr d0 hd0 D hD
  have h2u := two_unit hp2 hr
  obtain ⟨t, ht⟩ := h2u.exists_right_inv
  have htu : IsUnit t := isUnit_iff_exists_inv.2 ⟨2, by rw [mul_comm]; exact ht⟩
  obtain ⟨Di, hDi⟩ := hDu.exists_right_inv
  have hDiu : IsUnit Di := isUnit_iff_exists_inv.2 ⟨D, by rw [mul_comm]; exact hDi⟩
  set Δ := a ^ 2 - 4 * b with hΔdef
  set q := Δ * t ^ 2 * Di with hqdef
  have hqu : IsUnit q := (hΔ.mul (htu.pow 2)).mul hDiu
  have hπDi : piR hr Di = d0⁻¹ := by
    have : piR hr D * piR hr Di = 1 := by rw [← map_mul, hDi, map_one]
    rw [hD] at this
    exact eq_inv_of_mul_eq_one_right this
  have hsq : IsSquare (piR hr q) := by
    obtain ⟨c, hc⟩ := nonsq_mul hp2 _ _ hns hd0
    have hd0' : d0 ≠ 0 := by rintro rfl; exact hd0 ⟨0, by simp⟩
    refine ⟨c * piR hr t * d0⁻¹, ?_⟩
    rw [hqdef, map_mul, map_mul, map_pow, hπDi]
    field_simp
    linear_combination (piR hr t) ^ 2 * hc
  obtain ⟨w, hw⟩ := p245a_sqrt_lift p r hp hp2 hr q hqu hsq
  have e1 : D * (w * w) = Δ * t ^ 2 := by
    rw [← hw, hqdef]; linear_combination (Δ * t ^ 2) * hDi
  have e2 : 4 * t ^ 2 = 1 := by linear_combination (2 * t + 1) * ht
  have hwu : IsUnit w := by
    have : IsUnit (D * (w * w)) := by rw [e1]; exact hΔ.mul (htu.pow 2)
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right this)
  set α₀ : SS p r D := ⟨-(a * t), w⟩ with hα₀
  have hΨ : Psi D α₀ = (a, b) := by
    refine Prod.ext ?_ ?_
    · simp only [Psi, hα₀]; linear_combination a * ht
    · simp only [Psi, hα₀]
      linear_combination (-1 : ZMod (p ^ r)) * e1 + b * e2
  obtain ⟨hsum, hprod⟩ := sp D α₀
  rw [hΨ] at hsum hprod
  have hq0 := quad_eq _ _ α₀ (star α₀) hsum hprod
  have hmem : IsOm hr D n α₀ := by
    have hroot : α₀ ^ n + α₀ + algebraMap _ _ a = 0 := by
      have hd := Polynomial.map_dvd (algebraMap (ZMod (p ^ r)) (SS p r D)) hdvd
      have e1' : ((X ^ 2 + C a * X + C b : (ZMod (p ^ r))[X])).map (algebraMap (ZMod (p ^ r)) (SS p r D)) =
          X ^ 2 + C (algebraMap _ _ a) * X + C (algebraMap _ _ b) := by simp
      have e2' : ((X ^ n + X + C a : (ZMod (p ^ r))[X])).map (algebraMap (ZMod (p ^ r)) (SS p r D)) =
          X ^ n + X + C (algebraMap _ _ a) := by simp
      rw [e1', e2', hq0] at hd
      obtain ⟨c, hc⟩ := hd
      have := congrArg (Polynomial.eval α₀) hc
      simpa using this
    have hstar : α₀ ^ n = star α₀ := by linear_combination hroot - hsum
    have hnormu : IsUnit α₀ := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, norm_psi, hΨ]; exact hb
    refine ⟨?_, hstar, ?_⟩
    · have h1 : α₀ ^ (n ^ 2) = α₀ := by
        rw [sq, pow_mul, hstar, ← star_pow, hstar, star_star]
      have h2 : α₀ * α₀ ^ (n ^ 2 - 1) = α₀ * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), h1, mul_one]
      exact hnormu.mul_left_cancel h2
    · exact (unit_iff' hr _).1 hwu
  have hmem' : IsOm hr D n (star α₀) := om_star hr D α₀ hmem
  have hfib : ((Om hr D n).filter fun α => Psi D α = (a, b)) = {α₀, star α₀} := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hα, hαΨ⟩
      have hα' : IsOm hr D n α := by simpa [Om] using hα
      have h1 : -(2 * α.re) = a := congrArg Prod.fst hαΨ
      have h2 : α.re ^ 2 - D * α.im ^ 2 = b := congrArg Prod.snd hαΨ
      have hre : α.re = α₀.re := by
        have : 2 * α.re = 2 * α₀.re := by
          have h0 : -(2 * α₀.re) = a := congrArg Prod.fst hΨ
          linear_combination (-1 : ZMod (p ^ r)) * h1 + h0
        exact h2u.mul_left_cancel this
      have him : α.im ^ 2 = w ^ 2 := by
        have h0 : α₀.re ^ 2 - D * α₀.im ^ 2 = b := congrArg Prod.snd hΨ
        have : D * (α.im ^ 2) = D * (w ^ 2) := by
          have hh : α₀.im = w := rfl
          rw [hh] at h0
          rw [hre] at h2
          linear_combination (-1 : ZMod (p ^ r)) * h2 + h0
        exact hDu.mul_left_cancel this
      have hz : (α.im - w) * (α.im + w) = 0 := by linear_combination him
      have hαv : IsUnit α.im := (unit_iff' hr _).2 hα'.2.2
      have hu : IsUnit ((α.im - w) - (-(α.im + w))) := by
        have : (α.im - w) - (-(α.im + w)) = 2 * α.im := by ring
        rw [this]; exact h2u.mul hαv
      rcases unit_or hr _ _ hu with hu1 | hu1
      · right
        have : α.im + w = 0 := (hu1.mul_right_eq_zero).1 hz
        ext
        · simp [hre, hα₀]
        · simp [hα₀]; linear_combination this
      · left
        have hu2 : IsUnit (α.im + w) := by simpa using hu1.neg
        have : α.im - w = 0 := (hu2.mul_left_eq_zero).1 hz
        ext
        · simp [hre, hα₀]
        · simp [hα₀]; linear_combination this
    · rintro (rfl | rfl)
      · exact ⟨by simpa [Om] using hmem, hΨ⟩
      · exact ⟨by simpa [Om] using hmem', by rw [psi_star]; exact hΨ⟩
  rw [hfib]
  have : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow hr hp.one_lt⟩
  apply Finset.card_pair
  intro h
  have h' := congrArg QuadraticAlgebra.im h
  simp only [hα₀, QuadraticAlgebra.im_star] at h'
  have : (2 * w) = 0 := by linear_combination h'
  exact (h2u.mul hwu).ne_zero this

open Classical in
private lemma main (hp2 : p ≠ 2) (hr : r ≠ 0) (hn : 0 < n) (hpn : p ∣ n) (d0 : ZMod p) (hd0 : ¬ IsSquare d0)
    (D : ZMod (p ^ r)) (hD : piR hr D = d0) :
    2 * (Gs hr D n).card + Nat.gcd (n - 1) (p - 1) = Nat.gcd (p ^ 2 - 1) (n - p) := by
  have hp : p.Prime := Fact.out
  have hn3 : 3 ≤ n := by
    have := Nat.le_of_dvd hn hpn
    have := hp.two_le
    omega
  have h1 := p245a_inert_omega p r n hp2 hr hn hpn d0 hd0 D hD
  have hcard : Nat.card {α : QuadraticAlgebra (ZMod (p ^ r)) D 0 // α ^ (n ^ 2 - 1) = 1 ∧ α ^ n = star α ∧
      ZMod.castHom (dvd_pow_self p hr) (ZMod p) α.im ≠ 0} = (Om hr D n).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (by
      ext x
      unfold Om
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [IsOm, piR, Finset.mem_univ, true_and])
  have h2 : (Om hr D n).card = ∑ g ∈ Gs hr D n, ((Om hr D n).filter fun α => Psi D α = g).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun α hα => psi_mem hp2 hr hn3 d0 hd0 D hD α (by simpa [Om] using hα))
  rw [Finset.sum_congr rfl (fun g hg => fiber_card hp2 hr hn3 d0 hd0 D hD g hg), Finset.sum_const,
    smul_eq_mul] at h2
  omega

end InertCount

open L2MinusVanishing Polynomial InertCount in
open Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245a_inert_count (p r n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hr : r ≠ 0) (hn : 0 < n) (hpn : p ∣ n) :
    2 * (Finset.univ.filter fun xy : ZMod (p ^ r) × ZMod (p ^ r) =>
      IsUnit (xy.1 ^ 2 - 4 * xy.2) ∧
      ¬ IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) (xy.1 ^ 2 - 4 * xy.2)) ∧ IsUnit xy.2 ∧
      (X ^ 2 + C xy.1 * X + C xy.2) ∣ (X ^ n + X + C xy.1)).card + Nat.gcd (n - 1) (p - 1) =
      Nat.gcd (p ^ 2 - 1) (n - p) := by
  obtain ⟨d0, hd0⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hD : piR hr (((d0.val : ℕ) : ZMod (p ^ r))) = d0 := by
    rw [piR, map_natCast, ZMod.natCast_zmod_val]
  exact main hp2 hr hn hpn d0 hd0 _ hD
