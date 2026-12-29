/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.fs_prop_8`, Prove2Me theorem 6b50a53c-4a54-56a9-9bfb-c0825ca69277
  https://prove2.me/theorems/6b50a53c-4a54-56a9-9bfb-c0825ca69277
Submission bb934d87-d621-42ab-8ee1-247e694c456d by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC.
Statement by vincentmele, published 2026-12-26 20:00 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_fs_prop_8`;
  17 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing
namespace P8Aux
open Polynomial

private lemma p8_deg (a b : ℤ) : (quadPoly a b).degree = 2 := by
  unfold quadPoly; compute_degree!

private lemma p8_natDeg (a b : ℤ) : (quadPoly a b).natDegree = 2 :=
  natDegree_eq_of_degree_eq_some (p8_deg a b)

private lemma p8_monic (a b : ℤ) : (quadPoly a b).Monic := by
  unfold quadPoly; monicity!

private lemma p8_discr (a b : ℤ) : (quadPoly a b).discr = a ^ 2 - 4 * b := by
  rw [discr_of_degree_eq_two (p8_deg a b)]
  simp only [quadPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private lemma p8_map (m : ℕ) (a b : ℤ) :
    (quadPoly a b).map (Int.castRingHom (ZMod m)) = X ^ 2 + C (a : ZMod m) * X + C (b : ZMod m) := by
  simp [quadPoly]

/-- an element of `ZMod n` that vanishes in every `ZMod (p ^ v_p n)` is zero -/
private lemma p8_zero_of_local (n : ℕ) (hn : 0 < n) (c : ZMod n)
    (h : ∀ p ∈ n.primeFactors, ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) c = 0) :
    c = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  by_cases hc : c.val = 0
  · exact (ZMod.val_eq_zero c).1 hc
  have hdvd : n ∣ c.val := by
    rw [← Nat.factorization_le_iff_dvd hn.ne' hc]
    intro q
    by_cases hq : q ∈ n.primeFactors
    · have hq' := h q hq
      have : q ^ n.factorization q ∣ c.val := by
        have h2 := ZMod.natCast_zmod_val c
        rw [← h2] at hq'
        rw [map_natCast] at hq'
        exact (ZMod.natCast_eq_zero_iff _ _).1 hq'
      have hqp := Nat.prime_of_mem_primeFactors hq
      exact (hqp.pow_dvd_iff_le_factorization hc).1 this
    · have : n.factorization q = 0 := by
        apply Finsupp.notMem_support_iff.1
        rwa [Nat.support_factorization]
      rw [this]; exact Nat.zero_le _
  have := (ZMod.natCast_zmod_val c).symm
  rw [this]
  exact (ZMod.natCast_eq_zero_iff _ _).2 hdvd

/-- polynomial version -/
private lemma p8_poly_zero_of_local (n : ℕ) (hn : 0 < n) (P : (ZMod n)[X])
    (h : ∀ p ∈ n.primeFactors,
      P.map (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))) = 0) : P = 0 := by
  ext k
  apply p8_zero_of_local n hn
  intro p hp
  have := congrArg (fun Q => Q.coeff k) (h p hp)
  simpa [coeff_map] using this


private lemma p8_dvd_of_local (n : ℕ) (hn : 0 < n) (f H : (ZMod n)[X]) (hf : f.Monic)
    (h : ∀ p ∈ n.primeFactors,
      f.map (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))) ∣
        H.map (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))) : f ∣ H := by
  rw [← modByMonic_eq_zero_iff_dvd hf]
  apply p8_poly_zero_of_local n hn
  intro p hp
  rw [map_modByMonic _ hf]
  exact (modByMonic_eq_zero_iff_dvd (hf.map _)).2 (h p hp)

private lemma p8_top_of_local (n : ℕ) (hn : 0 < n) (f H : (ZMod n)[X])
    (h : ∀ p ∈ n.primeFactors,
      Ideal.span {H.map (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))),
        f.map (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))} = ⊤) :
    Ideal.span {H, f} = ⊤ := by
  set I : Ideal (ZMod n)[X] := Ideal.span {H, f} with hI
  set J : ℕ → Ideal (ZMod n)[X] := fun p =>
    RingHom.ker (mapRingHom (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))) with hJ
  have h1 : ∀ p ∈ n.primeFactors, I ⊔ J p = ⊤ := by
    intro p hp
    have h1 : (1 : (ZMod (p ^ n.factorization p))[X]) ∈ Ideal.span {H.map (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))),
        f.map (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))} := by
      rw [h p hp]; exact Submodule.mem_top
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 h1
    have hs : Function.Surjective (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))) :=
      ZMod.castHom_surjective _
    obtain ⟨U, rfl⟩ := Polynomial.map_surjective _ hs u
    obtain ⟨V, rfl⟩ := Polynomial.map_surjective _ hs v
    rw [Ideal.eq_top_iff_one]
    have hW : U * H + V * f - 1 ∈ J p := by
      simp only [hJ, RingHom.mem_ker, coe_mapRingHom, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one]
      rw [huv]; ring
    have : (1 : (ZMod n)[X]) = (U * H + V * f) - (U * H + V * f - 1) := by ring
    rw [this]
    exact Submodule.sub_mem_sup (Ideal.mem_span_pair.2 ⟨U, V, rfl⟩) hW
  have h2 : I ⊔ ∏ p ∈ n.primeFactors, J p = ⊤ := Ideal.sup_prod_eq_top h1
  have h3 : ∏ p ∈ n.primeFactors, J p = ⊥ := by
    apply le_bot_iff.1
    refine le_trans Ideal.prod_le_inf ?_
    intro P hP
    rw [Submodule.mem_bot]
    apply p8_poly_zero_of_local n hn
    intro p hp
    have := (Submodule.mem_finsetInf.1 hP) p hp
    simpa [hJ, RingHom.mem_ker] using this
  rw [h3, sup_bot_eq] at h2
  exact h2


private lemma p8_top_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (H f : A[X])
    (h : Ideal.span {H, f} = ⊤) : Ideal.span {H.map φ, f.map φ} = ⊤ := by
  have : (1 : A[X]) ∈ Ideal.span {H, f} := by rw [h]; trivial
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 this
  rw [Ideal.eq_top_iff_one]
  refine Ideal.mem_span_pair.2 ⟨u.map φ, v.map φ, ?_⟩
  rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv, Polynomial.map_one]

private lemma p8_span_pair_eq {A : Type*} [CommRing A] (H f : A[X]) (h : f ∣ H) :
    Ideal.span {H, f} = Ideal.span {f} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact Ideal.mem_span_singleton.2 h
    · exact Ideal.mem_span_singleton_self _
  · exact Ideal.span_mono (by intro x hx; simp at hx ⊢; right; exact hx)

private lemma p8_dvd_of_span {A : Type*} [CommRing A] (H f : A[X]) (h : Ideal.span {H, f} = Ideal.span {f}) :
    f ∣ H := by
  have : H ∈ Ideal.span {H, f} := Ideal.subset_span (by simp)
  rw [h] at this
  exact Ideal.mem_span_singleton.1 this

private lemma p8_map_phi (n m : ℕ) (hm : m ∣ n) (a b : ℤ) :
    ((quadPoly a b).map (Int.castRingHom (ZMod n))).map (ZMod.castHom hm (ZMod m)) =
      (quadPoly a b).map (Int.castRingHom (ZMod m)) := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

private lemma p8_unit_of_cop (m : ℕ) (x : ℤ) (h : IsCoprime (m : ℤ) x) : IsUnit ((x : ℤ) : ZMod m) := by
  obtain ⟨u, v, huv⟩ := h
  have := congrArg (Int.cast : ℤ → ZMod m) huv
  simp at this
  exact isUnit_iff_exists_inv.2 ⟨(v : ZMod m), by rw [mul_comm]; simpa using this⟩

private lemma p8_fwd (n : ℕ) (hn : IsOddComposite n) (a b : ℤ)
    (hJ : jacobiSym (quadPoly a b).discr n = -1)
    (h : WilliamsClasses.FrobeniusPseudoprime (quadPoly a b) n) :
    ∀ p ∈ n.primeFactors, LocalMinusTest n p (n.factorization p) a b := by
  obtain ⟨_, hmon, hodd, hn1, hgcd, F, g, hg0, hF, hg2, hFc, hS⟩ := h
  have hnd := p8_natDeg a b
  have : Fact (1 < n) := ⟨hn1⟩
  rw [hnd] at hg2 hS hF hFc
  obtain ⟨hm1, hid1, hg1⟩ := hF 1 le_rfl (by omega)
  obtain ⟨hm2, hid2, hg2'⟩ := hF 2 (by omega) le_rfl
  have e1 : g 0 = F 1 * g 1 := by simpa using hg1
  have e2 : g 1 = F 2 * g 2 := by simpa using hg2'
  set fm := (quadPoly a b).map (Int.castRingHom (ZMod n)) with hfm
  have hdegm : fm.natDegree = 2 := by rw [hfm, (p8_monic a b).natDegree_map]; exact hnd
  have hprod : fm = F 1 * F 2 := by rw [← hg0, e1, e2, hg2]; ring
  have hd : (F 1).natDegree + (F 2).natDegree = 2 := by
    rw [← hm1.natDegree_mul hm2, ← hprod, hdegm]
  have hset : (Finset.Icc 1 2).filter Even = {2} := by decide
  rw [hset, Finset.sum_singleton, hJ] at hS
  have hodd2 : Odd ((F 2).natDegree / 2) := by
    by_contra hc
    rw [Nat.not_odd_iff_even] at hc
    rw [hc.neg_one_pow] at hS
    norm_num at hS
  have hge : 2 ≤ (F 2).natDegree := by
    obtain ⟨k, hk⟩ := hodd2
    omega
  have hF1 : F 1 = 1 := by
    have h0 : (F 1).natDegree = 0 := by omega
    have h1 : (F 1).coeff 0 = 1 := by simpa [h0] using hm1.coeff_natDegree
    rw [eq_C_of_natDegree_eq_zero h0, h1]; simp
  have hF2 : F 2 = fm := by rw [hprod, hF1, one_mul]
  have hg1' : g 1 = fm := by rw [e2, hg2, mul_one, hF2]
  have hg0' : g 0 = fm := by rw [hg0]
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  set r := n.factorization p with hr
  have hmap := p8_map_phi n (p ^ r) (Nat.ordProj_dvd n p) a b
  have hX : ∀ k : ℕ, ((X : (ZMod n)[X]) ^ k - X).map (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ r))) =
      (X : (ZMod (p ^ r))[X]) ^ k - X := by intro k; simp
  -- coprimality
  have hc0 : (quadPoly a b).coeff 0 = b := by simp [quadPoly]
  have hgcd' : IsCoprime (n : ℤ) (b * (a ^ 2 - 4 * b)) := by
    apply Int.isCoprime_iff_gcd_eq_one.2
    rw [hc0, p8_discr] at hgcd
    exact hgcd
  have hcop : IsCoprime ((p ^ r : ℕ) : ℤ) (b * (a ^ 2 - 4 * b)) :=
    hgcd'.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.2 (Nat.ordProj_dvd n p))
  have hr1 : 1 ≤ r := (Nat.Prime.factorization_pos_of_dvd hpp (by have := hn.2.1; omega) (Nat.dvd_of_mem_primeFactors hp))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [p8_discr]; exact p8_unit_of_cop _ _ hcop.of_mul_right_right
  · intro hdvd
    have h1 : IsCoprime ((p ^ r : ℕ) : ℤ) b := hcop.of_mul_right_left
    have h2 : IsCoprime (p : ℤ) b :=
      h1.of_isCoprime_of_dvd_left (by exact_mod_cast dvd_pow_self p (by omega : r ≠ 0))
    have h3 : IsUnit (p : ℤ) := h2.isUnit_of_dvd' (dvd_refl _) hdvd
    rcases Int.isUnit_iff.1 h3 with h | h
    · have := hpp.two_le; omega
    · omega
  · have hid1' : Ideal.span {(X : (ZMod n)[X]) ^ n - X, fm} = ⊤ := by
      have := hid1
      simp only [pow_one, Nat.sub_self, hg0', hF1, Ideal.span_singleton_one] at this
      exact this
    have := p8_top_map (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ r))) _ _ hid1'
    rw [hX n, hfm, hmap] at this
    exact this
  · have hdv : fm ∣ (X : (ZMod n)[X]) ^ (n ^ 2) - X :=
      p8_dvd_of_span _ _ (by simpa [hg1', hF2] using hid2)
    have := Polynomial.map_dvd (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ r))) hdv
    rw [hX, hfm, hmap] at this
    exact p8_span_pair_eq _ _ this
  · have hdv := hFc 2 (by omega) le_rfl
    rw [hF2] at hdv
    have := Polynomial.map_dvd (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ r))) hdv
    rw [Polynomial.map_comp, hfm, hmap] at this
    simpa using this


private lemma p8_notdvd_of_unit (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (Δ : ℤ)
    (hu : IsUnit ((Δ : ℤ) : ZMod (p ^ r))) : ¬ (p : ℤ) ∣ Δ := by
  intro hd
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 := hu.map (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p))
  rw [map_intCast] at h1
  have h2 : ((Δ : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).2 hd
  rw [h2] at h1
  exact not_isUnit_zero h1

private lemma p8_bwd (n : ℕ) (hn : IsOddComposite n) (a b : ℤ)
    (hJ : jacobiSym (quadPoly a b).discr n = -1)
    (h : ∀ p ∈ n.primeFactors, LocalMinusTest n p (n.factorization p) a b) :
    WilliamsClasses.FrobeniusPseudoprime (quadPoly a b) n := by
  have hn0 : 0 < n := by have := hn.2.1; omega
  have : Fact (1 < n) := ⟨hn.2.1⟩
  have hnd := p8_natDeg a b
  set fm := (quadPoly a b).map (Int.castRingHom (ZMod n)) with hfm
  have hmon : fm.Monic := (p8_monic a b).map _
  have hdegm : fm.natDegree = 2 := by rw [hfm, (p8_monic a b).natDegree_map]; exact hnd
  have hX : ∀ p ∈ n.primeFactors, ∀ k : ℕ,
      ((X : (ZMod n)[X]) ^ k - X).map (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))) =
      (X : (ZMod (p ^ n.factorization p))[X]) ^ k - X := by intro p _ k; simp
  have hmap := fun p => p8_map_phi n (p ^ n.factorization p) (Nat.ordProj_dvd n p) a b
  have hT : Ideal.span {(X : (ZMod n)[X]) ^ n - X, fm} = ⊤ := by
    apply p8_top_of_local n hn0
    intro p hp
    obtain ⟨_, _, h2, _, _⟩ := h p hp
    rw [hX p hp, hfm, hmap]
    exact h2
  have hD3 : fm ∣ (X : (ZMod n)[X]) ^ (n ^ 2) - X := by
    apply p8_dvd_of_local n hn0 _ _ hmon
    intro p hp
    obtain ⟨_, _, _, h3, _⟩ := h p hp
    rw [hX p hp, hfm, hmap]
    exact p8_dvd_of_span _ _ h3
  have hD4 : fm ∣ fm.comp ((X : (ZMod n)[X]) ^ n) := by
    apply p8_dvd_of_local n hn0 _ _ hmon
    intro p hp
    obtain ⟨_, _, _, _, h4⟩ := h p hp
    rw [Polynomial.map_comp, hfm, hmap]
    simpa using h4
  refine ⟨hn.2.2, p8_monic a b, hn.1, hn.2.1, ?_, fun i => if i = 1 then 1 else fm,
    fun i => if i = 2 then 1 else fm, ?_, ?_, ?_, ?_, ?_⟩
  · have hc0 : (quadPoly a b).coeff 0 = b := by simp [quadPoly]
    rw [hc0, p8_discr, Int.gcd_eq_natAbs]
    apply Nat.coprime_of_dvd
    intro k hk hkn hkx
    have hkp : k ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hk, hkn, hn0.ne'⟩
    obtain ⟨hu, hb, _, _, _⟩ := h k hkp
    have hr1 : 1 ≤ n.factorization k := Nat.Prime.factorization_pos_of_dvd hk hn0.ne' hkn
    have hkx' : (k : ℤ) ∣ b * (a ^ 2 - 4 * b) := by
      exact_mod_cast (Int.natCast_dvd.2 (by simpa using hkx))
    rcases (Nat.prime_iff_prime_int.1 hk).dvd_or_dvd hkx' with h1 | h1
    · exact hb h1
    · rw [p8_discr] at hu
      exact p8_notdvd_of_unit k _ hk hr1 _ hu h1
  · simp [hfm]
  · intro i hi1 hi2
    rw [hnd] at hi2
    interval_cases i
    · refine ⟨by simp [Polynomial.monic_one], ?_, by simp⟩
      simp only [pow_one, Nat.sub_self, if_pos rfl]
      simpa using hT
    · refine ⟨by simpa using hmon, ?_, by simp⟩
      simp only [Nat.reduceSub, Nat.reduceEqDiff, if_false]
      exact p8_span_pair_eq _ _ hD3
  · rw [hnd]; simp
  · intro i hi1 hi2
    rw [hnd] at hi2
    have : i = 2 := by omega
    subst this
    simpa using hD4
  · rw [hnd]
    have hset : (Finset.Icc 1 2).filter Even = {2} := by decide
    rw [hset, Finset.sum_singleton]
    simp [hdegm, hJ]

end P8Aux

open P8Aux in
theorem _root_.P2MRelease.sol_L2MinusVanishing_fs_prop_8 (n : ℕ) (hn : IsOddComposite n) (a b : ℤ)
    (hJ : jacobiSym (quadPoly a b).discr n = -1) :
    WilliamsClasses.FrobeniusPseudoprime (quadPoly a b) n ↔
      ∀ p ∈ n.primeFactors, LocalMinusTest n p (n.factorization p) a b :=
  ⟨p8_fwd n hn a b hJ, p8_bwd n hn a b hJ⟩
