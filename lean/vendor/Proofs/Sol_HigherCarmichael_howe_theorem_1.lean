/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.howe_theorem_1`, Prove2Me theorem cdf5d56b-8534-570e-8340-a72558d27dd3
  https://prove2.me/theorems/cdf5d56b-8534-570e-8340-a72558d27dd3
Submission a9d95572-37fb-40b4-9be4-efa87bffeb22 by vincentmele,
  submitted 2026-12-24 17:00 UTC, accepted 2026-12-24 17:00 UTC.
Statement by vincentmele, published 2026-12-24 16:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:00 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_howe_theorem_1`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_p210h_necessity
import Theorems.Thm_HigherCarmichael_p210h_exponent
import Theorems.Thm_HigherCarmichael_p210h_power_eq
open Real Filter
open scoped Topology

open ShuniaWilliams HigherCarmichael

namespace P210h

private lemma exists_other_prime {n p : ℕ} (hsf : Squarefree n) (hnc : ¬ n.Prime)
    (hp : p ∈ n.primeFactors) : ∃ q ∈ n.primeFactors, q ≠ p := by
  by_contra hcon
  push_neg at hcon
  have hsub : n.primeFactors = {p} := by
    ext q
    simp only [Finset.mem_singleton]
    exact ⟨fun hq => hcon q hq, fun hq => hq ▸ hp⟩
  have h1 : ∏ q ∈ n.primeFactors, q = n := Nat.prod_primeFactors_of_squarefree hsf
  rw [hsub, Finset.prod_singleton] at h1
  exact hnc (h1 ▸ Nat.prime_of_mem_primeFactors hp)

private lemma coprime_p_pow_sub_one {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    Nat.Coprime p (p ^ r - 1) := by
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  have hp2dvd : p ∣ p ^ r := dvd_pow_self p (by omega)
  have hsub : p ∣ p ^ r - (p ^ r - 1) := Nat.dvd_sub hp2dvd hdvd
  have h1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
  have hone : p ^ r - (p ^ r - 1) = 1 := by omega
  rw [hone] at hsub
  exact hp.ne_one (Nat.dvd_one.mp hsub)

private lemma m_add_two_le {m n p : ℕ} (hsf : Squarefree n) (hnc : ¬ n.Prime)
    (hcrit : ∀ q ∈ n.primeFactors, HoweLocal m q n) (hp : p ∈ n.primeFactors) :
    m + 2 ≤ p := by
  by_contra hlt
  push_neg at hlt
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hqp⟩ := exists_other_prime hsf hnc hp
  have hqp' : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hp2 := hpp.two_le
  obtain ⟨i, hi⟩ := hcrit q hq (p - 1) (by omega) (by omega)
  have hcop : Nat.Coprime q p := (Nat.coprime_primes hqp' hpp).2 hqp
  have hferm : q ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hpp] at this
  have hdvd : p ∣ q ^ (p - 1) - 1 := by
    have h1 : 1 ≤ q ^ (p - 1) := Nat.one_le_pow _ _ hqp'.pos
    exact (Nat.modEq_iff_dvd' h1).1 hferm.symm
  have h2 : n ≡ q ^ i [MOD p] := hi.of_dvd hdvd
  have h3 : n ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 hpn
  have h4 : p ∣ q ^ i := (Nat.modEq_zero_iff_dvd).1 (h2.symm.trans h3)
  exact hqp ((Nat.prime_dvd_prime_iff_eq hpp hqp').1 (hpp.dvd_of_dvd_pow h4)).symm

private lemma exists_J {m n p : ℕ} (hpp : p.Prime) (hpn : p ∣ n) (hloc : HoweLocal m p n) :
    ∃ J : ℕ, ∀ r : ℕ, 1 ≤ r → r ≤ m → n / p ≡ p ^ J [MOD p ^ r - 1] := by
  have hp2 := hpp.two_le
  apply HigherCarmichael.p210h_exponent m p (n / p) hp2
  intro r hr1 hr2
  obtain ⟨i, hi⟩ := hloc r hr1 hr2
  have hone : p ^ r ≡ 1 [MOD p ^ r - 1] := by
    have h1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hpp.pos
    exact ((Nat.modEq_iff_dvd' h1).2 dvd_rfl).symm
  have hshift : p ^ i ≡ p ^ (i + r) [MOD p ^ r - 1] := by
    have := (Nat.ModEq.refl (p ^ i)).mul hone
    simpa [pow_add] using this.symm
  have hpow : p ^ (i + r) = p * p ^ (i + r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hn : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
  have h1 : p * (n / p) ≡ p * p ^ (i + r - 1) [MOD p ^ r - 1] := by
    rw [← hn, ← hpow]; exact hi.trans hshift
  have hcop : Nat.gcd (p ^ r - 1) p = 1 := (coprime_p_pow_sub_one hpp hr1).symm
  have h2 := Nat.ModEq.cancel_left_of_coprime hcop h1
  exact ⟨i + r - 1, h2⟩

end P210h



namespace P210h

private lemma exists_idem_zmod (n : ℕ) (hsf : Squarefree n) :
    ∃ e : (n.primeFactors) → ZMod n,
      CompleteOrthogonalIdempotents e ∧
      ∀ p : n.primeFactors, ((p : ℕ) : ZMod n) * e p = 0 := by
  classical
  have hprod : n = ∏ q : n.primeFactors, (q : ℕ) := by
    calc
      n = ∏ p ∈ n.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsf).symm
      _ = ∏ q : n.primeFactors, (q : ℕ) :=
        (Finset.prod_coe_sort n.primeFactors (fun x : ℕ => x)).symm
  have hcop : Pairwise (fun p q : n.primeFactors => Nat.Coprime (p : ℕ) (q : ℕ)) := by
    intro p q hpq
    rw [Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
      (Nat.prime_of_mem_primeFactors q.2)]
    intro hval
    exact hpq (Subtype.ext hval)
  let eiso : ZMod n ≃+* (Π q : n.primeFactors, ZMod (q : ℕ)) :=
    (ZMod.ringEquivCongr hprod).trans
      (ZMod.prodEquivPi (fun q : n.primeFactors => (q : ℕ)) hcop)
  let e : (p : n.primeFactors) → ZMod n := fun p => eiso.symm (Pi.single p 1)
  refine ⟨e, ?_, ?_⟩
  · have hsingle : CompleteOrthogonalIdempotents
        (fun p : n.primeFactors => Pi.single p (1 : ZMod (p : ℕ))) :=
      CompleteOrthogonalIdempotents.single (fun q : n.primeFactors => ZMod (q : ℕ))
    have hmap := hsingle.map eiso.symm.toRingHom
    simpa [e, Function.comp_def] using hmap
  · intro p
    apply eiso.injective
    rw [map_mul, map_zero, map_natCast]
    have heapply : eiso (e p) = Pi.single p (1 : ZMod (p : ℕ)) := by
      simp [e]
    rw [heapply]
    ext q
    by_cases hq : q = p
    · subst hq
      simp
    · simp [Pi.single, hq]




private lemma zmod_ringHom_unique {n : ℕ} [NeZero n] {A : Type*} [CommRing A]
    (f g : ZMod n →+* A) : f = g := by
  ext a
  rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast, map_natCast]

private lemma corner_subsingleton_of_eq_zero {R : Type*} [CommRing R] {e : R}
    (he : IsIdempotentElem e) (hzero : e = 0) : Subsingleton he.Corner := by
  subst e
  constructor
  intro a b
  have ha0 : a.1 = 0 := by
    have h := ((Subsemigroup.mem_corner_iff he).mp a.2).1
    simpa using h.symm
  have hb0 : b.1 = 0 := by
    have h := ((Subsemigroup.mem_corner_iff he).mp b.2).1
    simpa using h.symm
  exact Subtype.ext (by rw [ha0, hb0])

private lemma corner_natCast_val {R : Type*} [CommRing R] {e : R} (he : IsIdempotentElem e)
    (k : ℕ) : ((k : he.Corner).1 : R) = (k : R) * e := by
  induction k with
  | zero =>
      rw [Nat.cast_zero, Nat.cast_zero]
      have h0 : ((0 : he.Corner).1 : R) = 0 := rfl
      rw [h0, zero_mul]
  | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      change ((k : he.Corner).1 : R) + ((1 : he.Corner).1 : R) = ((k : R) + 1) * e
      rw [ih]
      have hone : ((1 : he.Corner).1 : R) = e := rfl
      rw [hone, add_mul, one_mul]

private lemma corner_nontrivial {R : Type*} [CommRing R] {e : R} (he : IsIdempotentElem e)
    (hne : e ≠ 0) : Nontrivial he.Corner := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  apply hne
  have hv := congrArg (fun x : he.Corner => (x.1 : R)) h
  have h1 : ((1 : he.Corner).1 : R) = e := rfl
  have h0 : ((0 : he.Corner).1 : R) = 0 := rfl
  rw [h1, h0] at hv
  exact hv



private lemma reverse_carmichael {m n : ℕ} (hn : 1 < n) (hnc : ¬ n.Prime)
    (hsf : Squarefree n)
    (hloc : ∀ p ∈ n.primeFactors, ∃ k J : ℕ, n = p * k ∧ 1 ≤ k ∧ m ≤ p ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ m → k ≡ p ^ J [MOD p ^ r - 1]) :
    IsCarmichaelOfOrder m n := by
  classical
  refine ⟨hn, hnc, ?_⟩
  intro R _ _ hgen
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨e0, he0, hp_e0⟩ := exists_idem_zmod n hsf
  let E : (p : n.primeFactors) → R := fun p => algebraMap (ZMod n) R (e0 p)
  have hE : CompleteOrthogonalIdempotents E := by
    have hm := he0.map (algebraMap (ZMod n) R)
    simpa [E, Function.comp_def] using hm
  let equiv : R ≃+* (Π q : n.primeFactors, (hE.idem q).Corner) :=
    hE.ringEquivOfComm
  have hcomp : ∀ p : n.primeFactors,
      ∀ z w : (hE.idem p).Corner, (z + w) ^ n = z ^ n + w ^ n := by
    intro p z w
    let Cp := (hE.idem p).Corner
    let P : ℕ := (p : ℕ)
    have hpP : P.Prime := Nat.prime_of_mem_primeFactors p.2
    have hpdiv : P ∣ n := Nat.dvd_of_mem_primeFactors p.2
    obtain ⟨k, J, hnk, hk1, hmp, hJ⟩ := hloc p p.2
    by_cases hEzero : E p = 0
    · haveI : Subsingleton Cp := corner_subsingleton_of_eq_zero (hE.idem p) hEzero
      exact Subsingleton.elim _ _
    · haveI : Nontrivial Cp := corner_nontrivial (hE.idem p) hEzero
      have hPE : ((P : ℕ) : R) * E p = 0 := by
        have h1 : algebraMap (ZMod n) R (((P : ℕ) : ZMod n) * e0 p) = 0 := by
          rw [hp_e0 p, map_zero]
        rw [map_mul, map_natCast] at h1
        simpa [E] using h1
      have hPcast_zero : ((P : ℕ) : Cp) = 0 := by
        apply Subtype.ext
        rw [corner_natCast_val (hE.idem p) P]
        have h0 : ((0 : Cp).1 : R) = 0 := rfl
        rw [hPE, h0]
      haveI : CharP Cp P := (CharP.charP_iff_prime_eq_zero hpP).2 hPcast_zero
      letI : Algebra (ZMod P) Cp := ZMod.algebra Cp P
      haveI : Fact P.Prime := ⟨hpP⟩
      let proj : R →+* Cp :=
        { toFun := fun x => equiv x p
          map_one' := by simp [equiv]
          map_mul' := fun x y => by simp [equiv]
          map_zero' := by simp [equiv]
          map_add' := fun x y => by simp [equiv] }
      have huniq : proj.comp (algebraMap (ZMod n) R) =
          (algebraMap (ZMod P) Cp).comp (ZMod.castHom hpdiv (ZMod P)) :=
        zmod_ringHom_unique _ _
      have hscalar : ∀ (a : ZMod n) (x : R),
          proj (a • x) = (ZMod.castHom hpdiv (ZMod P) a) • proj x := by
        intro a x
        have h := RingHom.congr_fun huniq a
        have h' : proj (algebraMap (ZMod n) R a) =
            algebraMap (ZMod P) Cp (ZMod.castHom hpdiv (ZMod P) a) := by
          simpa [RingHom.comp_apply] using h
        rw [Algebra.smul_def, map_mul, Algebra.smul_def, h']
      obtain ⟨s, hscard, hspan_n⟩ := hgen
      have hsurj : Function.Surjective proj := by
        intro y
        refine ⟨equiv.symm (Pi.single p y), ?_⟩
        simp [proj, equiv]
      let sp : Finset Cp := s.image (fun x => proj x)
      have hspcard : sp.card ≤ m := le_trans Finset.card_image_le hscard
      have hspan_p : Submodule.span (ZMod P) (sp : Set Cp) = ⊤ := by
        rw [eq_top_iff]
        intro z _
        obtain ⟨y, hy⟩ := hsurj z
        have hy_mem : y ∈ Submodule.span (ZMod n) (s : Set R) := by
          rw [hspan_n]; trivial
        have hmap_mem : ∀ y ∈ Submodule.span (ZMod n) (s : Set R),
            proj y ∈ Submodule.span (ZMod P) (sp : Set Cp) := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem y hy =>
              exact Submodule.subset_span (by
                simp only [sp, Finset.mem_coe, Finset.mem_image]
                exact ⟨y, hy, rfl⟩)
          | zero =>
              rw [map_zero]
              exact Submodule.zero_mem _
          | add y1 y2 hy1 hy2 ih1 ih2 =>
              rw [map_add]
              exact Submodule.add_mem _ ih1 ih2
          | smul a y hy ih =>
              rw [hscalar a y]
              exact Submodule.smul_mem _ _ ih
        rw [← hy]
        exact hmap_mem y hy_mem
      have hgenCp : ∃ sp : Finset Cp, sp.card ≤ m ∧
          Submodule.span (ZMod P) (sp : Set Cp) = ⊤ :=
        ⟨sp, hspcard, hspan_p⟩
      have hpow : ∀ x : Cp, x ^ n = x ^ (P ^ (J + 1)) := fun x =>
        (congrArg (fun e => x ^ e) hnk).trans
          (HigherCarmichael.p210h_power_eq P m k J hmp hk1 hJ Cp hgenCp x)
      calc (z + w) ^ n = (z + w) ^ (P ^ (J + 1)) := hpow (z + w)
        _ = z ^ (P ^ (J + 1)) + w ^ (P ^ (J + 1)) := add_pow_char_pow z w P (J + 1)
        _ = z ^ n + w ^ n := by rw [← hpow z, ← hpow w]
  intro x y
  apply equiv.injective
  ext p
  have h := hcomp p (equiv x p) (equiv y p)
  simpa [map_pow, map_add] using h

end P210h

theorem _root_.P2MRelease.sol_HigherCarmichael_howe_theorem_1 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 < n) (hnc : ¬ n.Prime) :
    ShuniaWilliams.IsCarmichaelOfOrder m n ↔ HoweCriterion m n := by
  constructor
  · intro hc
    exact HigherCarmichael.p210h_necessity m n hm hn hc
  · rintro ⟨hsf, hcrit⟩
    refine P210h.reverse_carmichael hn hnc hsf ?_
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨J, hJ⟩ := P210h.exists_J hpp hpn (hcrit p hp)
    refine ⟨n / p, J, (Nat.mul_div_cancel' hpn).symm, ?_, ?_, hJ⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hpp.pos
    · have := P210h.m_add_two_le hsf hnc hcrit hp
      omega
