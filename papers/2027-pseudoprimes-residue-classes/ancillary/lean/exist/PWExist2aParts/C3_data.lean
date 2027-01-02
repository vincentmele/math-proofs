import Mathlib
import PWExist2aStatement
import PWExistStatement
import B0
import B1
import C1
import C2

namespace PW2a

/-- Steps 2 and 3 of the paper, Theorem 8.2 (the multiplier `P` of Lemma 7.8 and the seed parameters), and the
verification of Step 4 for a seed `N`. -/
lemma core_data (h78 : PW.Lemma78Trivial) (h94 : Res94)
    {a M R G t : ℕ} (ha : 2 ≤ a) (hM : 0 < M) (hG0 : 0 < G) (hGodd : Odd G) (hGM : G ∣ M) (hGR : G ∣ R)
    (ht : t ≡ R / G [MOD M / G]) (htc : Nat.Coprime t (M / G))
    (htl : G * t ≡ 1 [MOD ell a (coprimePart a G)]) (ht12 : t % 12 = 1 ∨ t % 12 = 11)
    (hcg : G / coprimePart a G ∣ a) :
    ∃ (P q0 : ℕ) (a0 : ℤ) (ℓ0 : ℕ), 0 < G * P ∧ Odd (G * P) ∧ 0 < q0 ∧ Even q0 ∧ Int.gcd a0 q0 = 1 ∧
      Int.gcd (a0 - 1) q0 = 2 ∧ 0 < ℓ0 ∧
      ∀ N : ℕ, Squarefree N → Nat.Coprime N (2 * (G * P) * q0) → N.primeFactors.card ≡ 2 [MOD ℓ0] →
        (∀ p ∈ N.primeFactors, (p : ℤ) ≡ a0 [ZMOD q0] ∧ ((p : ℤ) - 1) ∣ ((G * P : ℕ) : ℤ) * N - 1) →
        G * P * N ≡ R [MOD M] ∧ Odd (G * P * N) ∧ IsPseudoprime a (G * P * N) := by
  classical
  set cpG := coprimePart a G with hcpG
  set ℓ := ell a cpG with hℓdef
  have hcpG0 : cpG ≠ 0 := (cp_pos hG0.ne').ne'
  have hcpGcop : Nat.Coprime a cpG := (cp_dvd_self hG0.ne').2.symm
  have hℓ0 : ℓ ≠ 0 := ell_ne_zero hcpG0 hcpGcop
  set A := M / G with hA
  have hMA : G * A = M := Nat.mul_div_cancel' hGM
  have hA0 : A ≠ 0 := by intro h; rw [h] at hMA; omega
  set Q := Nat.lcm (Nat.lcm A ℓ) 4 with hQ
  have hQ0 : Q ≠ 0 := Nat.lcm_ne_zero (Nat.lcm_ne_zero hA0 hℓ0) (by norm_num)
  have h4Q : 4 ∣ Q := Nat.dvd_lcm_right _ _
  have hAQ : A ∣ Q := (Nat.dvd_lcm_left A ℓ).trans (Nat.dvd_lcm_left _ _)
  have hℓQ : ℓ ∣ Q := (Nat.dvd_lcm_right A ℓ).trans (Nat.dvd_lcm_left _ _)
  obtain ⟨hGℓ, htℓ⟩ := coprime_of_mul_modEq_one htl
  have ht2 : Nat.Coprime t 4 := by
    have h1 : t % 2 = 1 := by omega
    have h2 : Nat.Coprime t 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h1)
    simpa using Nat.Coprime.pow_right 2 h2
  have htQ : Nat.Coprime t Q := coprime_lcm (coprime_lcm htc htℓ) ht2
  have hR : PW.RStar Q (t : ℤ) := rstar_of_res94 h94 (Nat.pos_of_ne_zero hQ0) h4Q htQ ht12
  obtain ⟨P, hPsq, hPodd, hPQ, hPcard, hPp, hLodd, hLQ, hLGP, hPinv, hPsquare⟩ :=
    h78 Q (t : ℤ) G (Nat.pos_of_ne_zero hQ0) h4Q (by rw [Int.gcd_natCast_natCast]; exact htQ) hG0 hGodd hR
  set L' := PW.carmichaelLambda P / 2 with hL'
  have hL'0 : L' ≠ 0 := by
    intro h; rw [h] at hLodd; exact absurd hLodd (by decide)
  have hPpos : 0 < P := Nat.pos_of_ne_zero hPsq.ne_zero
  have hP1 : 1 < P := by
    by_contra hcon
    have : P = 1 := by omega
    subst this
    simp at hPcard
  have hPnp : ¬ P.Prime := by
    intro hpr
    rw [hpr.primeFactors] at hPcard
    simp at hPcard
  have hPG : Nat.Coprime P G := Nat.coprime_of_dvd (fun k hk hkP hkG =>
    (hPp k (Nat.mem_primeFactors.mpr ⟨hk, hkP, hPpos.ne'⟩)).2 hkG)
  have hGP : Nat.Coprime G P := hPG.symm
  have hPt : P ≡ t [MOD Q] := by
    have hu : IsUnit ((t : ℤ) : ZMod Q) := by
      rw [Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime _ _).mpr htQ
    have h1 : (P : ZMod Q) = (t : ZMod Q) := by
      have := congrArg (fun z => ((t : ℤ) : ZMod Q) * z) hPinv
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul, mul_one] at this
      simpa using this
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
  -- the square root modulo L'
  haveI : NeZero L' := ⟨hL'0⟩
  obtain ⟨y, hy⟩ := hPsquare
  have hunit : IsUnit (((G * P : ℕ)) : ZMod L') := (ZMod.isUnit_iff_coprime _ _).mpr hLGP.symm
  have hyu : IsUnit y := by
    rw [hy] at hunit
    exact isUnit_of_mul_isUnit_left hunit
  set z : ZMod L' := y⁻¹ with hz
  have hzy : z * y = 1 := ZMod.inv_mul_of_unit y hyu
  have hz2 : z * z * ((G * P : ℕ) : ZMod L') = 1 := by
    rw [hy]
    calc z * z * (y * y) = (z * y) * (z * y) := by ring
      _ = 1 := by rw [hzy]; ring
  set s0 : ℤ := (z.val : ℤ) with hs0
  have hs0cast : ((s0 : ℤ) : ZMod L') = z := by simp [hs0]
  have hs0sq : s0 ^ 2 * ((G * P : ℕ) : ℤ) ≡ 1 [ZMOD L'] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    have hz2' := hz2
    push_cast at hz2'
    rw [hs0cast]
    linear_combination hz2'
  obtain ⟨s, hs2, hsp⟩ := sign_choice L' hLodd s0
  have hsGP : s ^ 2 * ((G * P : ℕ) : ℤ) ≡ 1 [ZMOD L'] := (hs2.mul_right _).trans hs0sq
  set s' : ℕ := (s % (L' : ℤ)).toNat with hs'
  have hs's : (s' : ℤ) ≡ s [ZMOD L'] := by
    have : (s' : ℤ) = s % L' := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hL'0))
    rw [this]
    exact Int.mod_modEq s L'
  have hQL : Nat.Coprime Q L' := hLQ.symm
  obtain ⟨a0n, ha0Q, ha0L⟩ := Nat.chineseRemainder hQL (Q - 1) s'
  set q0 := Q * L' with hq0
  have hq0pos : 0 < q0 := Nat.pos_of_ne_zero (Nat.mul_ne_zero hQ0 hL'0)
  have hQq0 : Q ∣ q0 := Dvd.intro _ rfl
  have hLq0 : L' ∣ q0 := Dvd.intro_left _ rfl
  have ha0Qz : (a0n : ℤ) ≡ -1 [ZMOD Q] := by
    have h1 : (a0n : ℤ) ≡ ((Q - 1 : ℕ) : ℤ) [ZMOD Q] := Int.natCast_modEq_iff.mpr ha0Q
    have h2 : ((Q - 1 : ℕ) : ℤ) = (Q : ℤ) - 1 := by
      have : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ0
      push_cast [Nat.cast_sub this]; ring
    have h3 : (Q : ℤ) - 1 ≡ -1 [ZMOD Q] := by
      have : (Q : ℤ) ≡ 0 [ZMOD Q] := (Int.modEq_zero_iff_dvd).mpr dvd_rfl
      simpa using this.sub_right 1
    rw [h2] at h1
    exact h1.trans h3
  have ha0Lz : (a0n : ℤ) ≡ s [ZMOD L'] := (Int.natCast_modEq_iff.mpr ha0L).trans hs's
  have hcopQ : Nat.Coprime a0n Q := by
    have h : Nat.gcd a0n Q = Nat.gcd (Q - 1) Q := ha0Q.gcd_eq
    have h1 : Nat.Coprime (Q - 1) Q := by
      obtain ⟨c, hc⟩ : ∃ c, Q = c + 1 := ⟨Q - 1, by omega⟩
      rw [hc]; simp
    unfold Nat.Coprime
    rw [h]; exact h1
  have hL2 : (a0n : ZMod L') ^ 2 * ((G : ZMod L') * (P : ZMod L')) = 1 := by
    have h1 : ((a0n : ℤ) ^ 2 * ((G * P : ℕ) : ℤ)) ≡ 1 [ZMOD L'] := ((ha0Lz.pow 2).mul_right _).trans hsGP
    have h2 := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h1
    push_cast at h2
    exact h2
  have hcopL : Nat.Coprime a0n L' := by
    have : IsUnit (a0n : ZMod L') :=
      isUnit_iff_exists_inv.mpr ⟨(a0n : ZMod L') * ((G : ZMod L') * (P : ZMod L')), by linear_combination hL2⟩
    exact (ZMod.isUnit_iff_coprime _ _).mp this
  have hcop : Nat.Coprime a0n q0 := Nat.Coprime.mul_right hcopQ hcopL
  have hg1 : Int.gcd (a0n : ℤ) (q0 : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hcop
  have hg2 : Int.gcd ((a0n : ℤ) - 1) (q0 : ℤ) = 2 := by
    set x : ℤ := (a0n : ℤ) - 1 with hx
    have hd : Int.gcd x (q0 : ℤ) = Nat.gcd x.natAbs q0 := by
      rw [Int.gcd_eq_natAbs]; simp
    have hsplit : Nat.gcd x.natAbs q0 = Nat.gcd x.natAbs Q * Nat.gcd x.natAbs L' :=
      Nat.Coprime.gcd_mul _ hQL
    have hL1 : Nat.gcd x.natAbs L' = 1 := by
      apply Nat.coprime_of_dvd
      intro p hp hpx hpL
      have hpx' : (p : ℤ) ∣ x := Int.natCast_dvd.mpr hpx
      have h1 : (1 : ℤ) ≡ (a0n : ℤ) [ZMOD p] := (Int.modEq_iff_dvd).mpr hpx'
      have h2 : (a0n : ℤ) ≡ s [ZMOD p] := ha0Lz.of_dvd (by exact_mod_cast hpL)
      exact hsp p hp hpL (h2.symm.trans h1.symm)
    have hQ1 : Nat.gcd x.natAbs Q = 2 := by
      apply Nat.dvd_antisymm
      · have h1 : ((Nat.gcd x.natAbs Q : ℕ) : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd x.natAbs Q : ℕ) : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
        have h3 : x ≡ -2 [ZMOD Q] := by
          have := ha0Qz.sub_right 1
          simpa [hx, show (-1 : ℤ) - 1 = -2 by norm_num] using this
        have h4 : (Q : ℤ) ∣ (-2) - x := (Int.modEq_iff_dvd).mp h3
        have h5 : ((Nat.gcd x.natAbs Q : ℕ) : ℤ) ∣ (-2) := by
          have := dvd_add (h2.trans h4) h1
          simpa using this
        have h6 : ((Nat.gcd x.natAbs Q : ℕ) : ℤ) ∣ 2 := by simpa using h5.neg_right
        exact_mod_cast h6
      · apply Nat.dvd_gcd
        · have h4 : (a0n : ℤ) ≡ -1 [ZMOD 4] := ha0Qz.of_dvd (by exact_mod_cast h4Q)
          have h5 : (a0n : ℤ) % 4 = 3 := by
            have := h4
            unfold Int.ModEq at this
            omega
          have h6 : ((2 : ℕ) : ℤ) ∣ x := by
            rw [hx]; push_cast; omega
          exact Int.natCast_dvd.mp h6
        · exact (by norm_num : 2 ∣ 4).trans h4Q
    rw [hd, hsplit, hL1, hQ1]
  have hcopN2 : ∀ N : ℕ, Nat.Coprime N (2 * (G * P) * q0) → Odd N ∧ Nat.Coprime N (G * P) := by
    intro N hN
    refine ⟨Nat.coprime_two_right.mp (hN.coprime_dvd_right ?_), hN.coprime_dvd_right ?_⟩
    · exact ⟨G * P * q0, by ring⟩
    · exact ⟨2 * q0, by ring⟩
  refine ⟨P, q0, (a0n : ℤ), Nat.totient q0, Nat.mul_pos hG0 hPpos, hGodd.mul hPodd, hq0pos, ?_, hg1, hg2,
    Nat.totient_pos.mpr hq0pos, ?_⟩
  · exact even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4).trans (h4Q.trans hQq0))
  intro N hNsq hNcop hω hNp
  have hN0 : 0 < N := Nat.pos_of_ne_zero hNsq.ne_zero
  obtain ⟨hNodd, hNGP⟩ := hcopN2 N hNcop
  have hNa : N ≡ a0n ^ 2 [MOD q0] := by
    have hprod : N = ∏ p ∈ N.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hNsq).symm
    have h1 : N ≡ a0n ^ N.primeFactors.card [MOD q0] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have h2 : ((N : ℕ) : ZMod q0) = ∏ p ∈ N.primeFactors, (p : ZMod q0) := by
        conv_lhs => rw [hprod]
        rw [Nat.cast_prod]
      rw [h2, Nat.cast_pow]
      have h3 : ∀ p ∈ N.primeFactors, (p : ZMod q0) = (a0n : ZMod q0) := by
        intro p hp
        have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hNp p hp).1
        simpa using this
      rw [Finset.prod_congr rfl h3, Finset.prod_const]
    exact h1.trans (pow_modEq_of_modEq_totient hcop hω)
  have hNQ : N ≡ 1 [MOD Q] := by
    have h1 : N ≡ a0n ^ 2 [MOD Q] := hNa.of_dvd hQq0
    have h2 : (a0n : ℤ) ^ 2 ≡ 1 [ZMOD Q] := by
      have := ha0Qz.pow 2
      simpa using this
    have h3 : (N : ℤ) ≡ 1 [ZMOD Q] := by
      have := Int.natCast_modEq_iff.mpr h1
      push_cast at this
      exact this.trans h2
    exact_mod_cast Int.natCast_modEq_iff.mp (by exact_mod_cast h3)
  have hNL : N * (G * P) ≡ 1 [MOD L'] := by
    have h1 : N ≡ a0n ^ 2 [MOD L'] := hNa.of_dvd hLq0
    have h2 : (N : ℤ) * ((G * P : ℕ) : ℤ) ≡ 1 [ZMOD L'] := by
      have := Int.natCast_modEq_iff.mpr h1
      push_cast at this
      have h3 : (N : ℤ) * ((G * P : ℕ) : ℤ) ≡ (a0n : ℤ) ^ 2 * ((G * P : ℕ) : ℤ) [ZMOD L'] := by
        have := this.mul_right (((G * P : ℕ) : ℤ))
        exact this
      exact h3.trans (((ha0Lz.pow 2).mul_right _).trans hsGP)
    exact_mod_cast Int.natCast_modEq_iff.mp (by exact_mod_cast h2)
  have hPN_Q : P * N ≡ t [MOD Q] := by
    calc P * N ≡ t * 1 [MOD Q] := hPt.mul hNQ
      _ = t := mul_one t
  have hn1 : 1 ≤ G * P * N := Nat.mul_pos (Nat.mul_pos hG0 hPpos) hN0
  have hnodd : Odd (G * P * N) := (hGodd.mul hPodd).mul hNodd
  have hnL' : G * P * N ≡ 1 [MOD L'] := by
    have : G * P * N = N * (G * P) := by ring
    rw [this]; exact hNL
  refine ⟨?_, hnodd, ?_⟩
  · have h1 : P * N ≡ t [MOD A] := hPN_Q.of_dvd hAQ
    have h2 : P * N ≡ R / G [MOD A] := h1.trans ht
    have h3 := h2.mul_left' G
    rw [hMA, Nat.mul_div_cancel' hGR] at h3
    calc G * P * N = G * (P * N) := by ring
      _ ≡ R [MOD M] := h3
  · have hnℓ : G * P * N ≡ 1 [MOD ℓ] := by
      calc G * P * N = G * (P * N) := by ring
        _ ≡ G * t [MOD ℓ] := (hPN_Q.of_dvd hℓQ).mul_left G
        _ ≡ 1 [MOD ℓ] := htl
    have hcpG' : a ^ (G * P * N - 1) ≡ 1 [MOD cpG] :=
      ell_dvd_iff.mp ((Nat.modEq_iff_dvd' hn1).mp hnℓ.symm)
    have hev : 2 ∣ G * P * N - 1 := by
      obtain ⟨k, hk⟩ := hnodd
      omega
    apply pseudo_triple ha hG0 hP1 hN0 hPnp hGP hNGP hPsq hNsq hcpG' hcg
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpP := Nat.dvd_of_mem_primeFactors hp
      have hp4 := (hPp p hp).1
      have hdv := carLam_dvd hpp hpP hPpos.ne'
      obtain ⟨u, hu⟩ : ∃ u, p - 1 = 2 * u := ⟨(p - 1) / 2, by omega⟩
      have huodd : Odd u := ⟨(u - 1) / 2, by omega⟩
      have h2cL : 2 ∣ PW.carmichaelLambda P := (Dvd.intro u hu.symm : 2 ∣ p - 1).trans hdv
      have hcL : PW.carmichaelLambda P = 2 * L' := by
        rw [hL']; exact (Nat.mul_div_cancel' h2cL).symm
      have hu1 : u ∣ L' := by
        rw [hu, hcL] at hdv
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdv
      have hu2 : u ∣ G * P * N - 1 := hu1.trans ((Nat.modEq_iff_dvd' hn1).mp hnL'.symm)
      rw [hu]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr huodd) hev hu2
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hdv := (hNp p hp).2
      have : ((p - 1 : ℕ) : ℤ) ∣ ((G * P * N - 1 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hpp.one_le, Nat.cast_sub hn1]
        simpa [mul_assoc] using hdv
      exact_mod_cast this

end PW2a
