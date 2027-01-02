import Mathlib
import PWExistStatement
import PWExist2b78
import PWExist2bProp74
import PWExist2a
import P1_chi
import P2a_adm
import P2b_flip
import P2c_l77

namespace PW2a

/-! ### The core of Theorem 1.8 (the paper, Theorem 9.1, Steps 2 to 4), for an even `G` -/

/-- The local verification that `G P N` is a base-`a` pseudoprime, for an even `n = G P N` (the paper, Theorem 9.1, Step 4):
the conditions at the primes of `P` and of `N` are `a ^ (n - 1) ≡ 1 (mod p)` (for `p ∤ a`). -/
lemma pseudo_triple_even {a G P N : ℕ} (ha : 2 ≤ a) (hG : 0 < G) (hP : 1 < P) (hN : 0 < N)
    (hPnp : ¬ P.Prime) (hGP : Nat.Coprime G P) (hNGP : Nat.Coprime N (G * P))
    (hPsq : Squarefree P) (hNsq : Squarefree N)
    (hcpG : a ^ (G * P * N - 1) ≡ 1 [MOD coprimePart a G]) (hcg : G / coprimePart a G ∣ a)
    (hPd : ∀ p ∈ P.primeFactors, ¬ p ∣ a → a ^ (G * P * N - 1) ≡ 1 [MOD p])
    (hNd : ∀ p ∈ N.primeFactors, ¬ p ∣ a → a ^ (G * P * N - 1) ≡ 1 [MOD p]) :
    IsPseudoprime a (G * P * N) := by
  have ha0 : a ≠ 0 := by omega
  have hPN : P ≤ G * P * N := by
    calc P = 1 * P * 1 := by ring
      _ ≤ G * P * N := Nat.mul_le_mul (Nat.mul_le_mul hG le_rfl) hN
  have hn2 : 2 ≤ G * P * N := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro hpr
    have hPd' : P ∣ G * P * N := ⟨G * N, by ring⟩
    rcases hpr.eq_one_or_self_of_dvd P hPd' with h | h
    · omega
    · exact hPnp (h ▸ hpr)
  · apply pseudo_of_local ha hn2
    intro p hp hpn
    have hfact := fact_mul3 (p := p) (P := P) hG.ne' (by omega) hN.ne'
    have hn1 : 1 ≤ G * P * N := by omega
    have hpa_one : p ∣ a → 1 ≤ a.factorization p := fun h =>
      hp.factorization_pos_of_dvd ha0 h
    rcases (Nat.Prime.dvd_mul hp).mp hpn with hpGP | hpN
    · rcases (Nat.Prime.dvd_mul hp).mp hpGP with hpG | hpP
      · have hpP : ¬ p ∣ P := not_dvd_of_coprime' hGP hp hpG
        have hpN : ¬ p ∣ N := fun h => not_dvd_of_coprime' hNGP hp h (dvd_mul_of_dvd_left hpG P)
        have hv : (G * P * N).factorization p = G.factorization p := by
          rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpP, Nat.factorization_eq_zero_of_not_dvd hpN]
          simp
        rw [hv]
        refine ⟨fun hpa => ?_, fun hpa => ?_⟩
        · have hcp : (coprimePart a G).factorization p = G.factorization p := by
            rw [cp_fact hG.ne' hp, if_neg hpa]
          have hdvd : p ^ G.factorization p ∣ coprimePart a G := by
            rw [← hcp]; exact Nat.ordProj_dvd _ _
          exact hcpG.of_dvd hdvd
        · exact ((condG_iff hG.ne' ha0).mp hcg) p hp hpa
      · have hpG : ¬ p ∣ G := fun h => not_dvd_of_coprime' hGP hp h hpP
        have hpN : ¬ p ∣ N := not_dvd_of_coprime' hNGP.symm hp (dvd_mul_of_dvd_right hpP G)
        have hv : (G * P * N).factorization p = 1 := by
          rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpG, Nat.factorization_eq_zero_of_not_dvd hpN,
            fact_one_of_sqf hPsq hp hpP]
        rw [hv]
        refine ⟨fun hpa => ?_, fun hpa => hpa_one hpa⟩
        have := hPd p (Nat.mem_primeFactors.mpr ⟨hp, hpP, by omega⟩) hpa
        simpa using this
    · have hpGP : ¬ p ∣ G * P := not_dvd_of_coprime' hNGP hp hpN
      have hpG : ¬ p ∣ G := fun h => hpGP (dvd_mul_of_dvd_left h P)
      have hpP : ¬ p ∣ P := fun h => hpGP (dvd_mul_of_dvd_right h G)
      have hv : (G * P * N).factorization p = 1 := by
        rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpG, Nat.factorization_eq_zero_of_not_dvd hpP,
          fact_one_of_sqf hNsq hp hpN]
      rw [hv]
      refine ⟨fun hpa => ?_, fun hpa => hpa_one hpa⟩
      have := hNd p (Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩) hpa
      simpa using this

lemma coprime_four_mul' {b a : ℕ} (h : Nat.Coprime b (2 * a)) : Nat.Coprime b (4 * a) := by
  have h2 : Nat.Coprime b 2 := Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) h
  have ha : Nat.Coprime b a := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) h
  have : Nat.Coprime b (2 ^ 2) := Nat.Coprime.pow_right 2 h2
  have h4 : Nat.Coprime b 4 := by simpa using this
  exact Nat.Coprime.mul_right h4 ha

/-- Steps 2 and 3 of the paper, Theorem 9.1 (the multiplier `P` of Lemma 7.8 with the character `χ_a`, and the seed parameters), and the
verification of Step 4 for a seed `N`, for a class given by `(M, R, G, t, L)`: `G` even, `G ∣ M`, `G ∣ R`, `t ≡ R / G (mod M / G)`,
`G t ≡ 1 (mod L)` with `ℓ_a(G_a) ∣ L`, `t` prime to `2a`, and (R★) for `t` modulo `Q = lcm(M/G, L, 4a)` with `χ_a`
(the hypothesis `hR`, supplied by Lemma 7.7). -/
lemma core_data_even (h78 : PW.Lemma78)
    {a M R G t L : ℕ} (ha : 2 ≤ a) (hM : 0 < M) (hG0 : 0 < G) (hGev : Even G) (hGM : G ∣ M) (hGR : G ∣ R)
    (ht : t ≡ R / G [MOD M / G]) (htc : Nat.Coprime t (M / G)) (hL0 : L ≠ 0)
    (hL : ell a (coprimePart a G) ∣ L) (htl : G * t ≡ 1 [MOD L]) (hta : Nat.Coprime t (2 * a))
    (hcg : G / coprimePart a G ∣ a) {Q : ℕ} (hQdef : Q = Nat.lcm (Nat.lcm (M / G) L) (4 * a))
    (hQ4 : 4 * a ∣ Q) (hQ0 : 0 < Q) (hR : PW.RStarChi Q (chiA a Q hQ4 hQ0) (t : ℤ)) :
    ∃ (P q0 : ℕ) (a0 : ℤ) (ℓ0 : ℕ), 0 < G * P ∧ Even (G * P) ∧ 0 < q0 ∧ Even q0 ∧ Int.gcd a0 q0 = 1 ∧
      Int.gcd (a0 - 1) q0 = 2 ∧ 0 < ℓ0 ∧
      ∀ N : ℕ, Squarefree N → Nat.Coprime N (2 * (G * P) * q0) → N.primeFactors.card ≡ 2 [MOD ℓ0] →
        (∀ p ∈ N.primeFactors, (p : ℤ) ≡ a0 [ZMOD q0] ∧ ((p : ℤ) - 1) / 2 ∣ ((G * P : ℕ) : ℤ) * N - 1) →
        G * P * N ≡ R [MOD M] ∧ IsPseudoprime a (G * P * N) := by
  classical
  set cpG := coprimePart a G with hcpG
  have hcpG0 : cpG ≠ 0 := (cp_pos hG0.ne').ne'
  set A := M / G with hA
  have hMA : G * A = M := Nat.mul_div_cancel' hGM
  have hA0 : A ≠ 0 := by intro h; rw [h] at hMA; omega
  have ha0 : 0 < a := by omega
  have h4Q : 4 ∣ Q := (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans hQ4
  have hAQ : A ∣ Q := by rw [hQdef]; exact (Nat.dvd_lcm_left A L).trans (Nat.dvd_lcm_left _ _)
  have hLQ : L ∣ Q := by rw [hQdef]; exact (Nat.dvd_lcm_right A L).trans (Nat.dvd_lcm_left _ _)
  obtain ⟨hGL, htL⟩ := coprime_of_mul_modEq_one htl
  have hta4 : Nat.Coprime t (4 * a) := coprime_four_mul' hta
  have htQ : Nat.Coprime t Q := by rw [hQdef]; exact coprime_lcm (coprime_lcm htc htL) hta4
  obtain ⟨P, hPsq, hPodd, hPQ, hPcard, hPp, hLodd, hLQ', hLGP, hPinv, hPsquare⟩ :=
    (h78 Q (chiA a Q hQ4 hQ0) (t : ℤ) G hQ0 h4Q (chiA_sq hQ4 hQ0)
      (by rw [Int.gcd_natCast_natCast]; exact htQ) hG0).mp hR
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
    (hPp k (Nat.mem_primeFactors.mpr ⟨hk, hkP, hPpos.ne'⟩)).2.1 hkG)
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
  have hQL : Nat.Coprime Q L' := hLQ'.symm
  obtain ⟨a0n, ha0Q, ha0L⟩ := Nat.chineseRemainder hQL (Q - 1) s'
  set q0 := Q * L' with hq0
  have hQ0' : Q ≠ 0 := hQ0.ne'
  have hq0pos : 0 < q0 := Nat.pos_of_ne_zero (Nat.mul_ne_zero hQ0' hL'0)
  have hQq0 : Q ∣ q0 := Dvd.intro _ rfl
  have hLq0 : L' ∣ q0 := Dvd.intro_left _ rfl
  have ha0Qz : (a0n : ℤ) ≡ -1 [ZMOD Q] := by
    have h1 : (a0n : ℤ) ≡ ((Q - 1 : ℕ) : ℤ) [ZMOD Q] := Int.natCast_modEq_iff.mpr ha0Q
    have h2 : ((Q - 1 : ℕ) : ℤ) = (Q : ℤ) - 1 := by
      have : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ0'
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
  refine ⟨P, q0, (a0n : ℤ), Nat.totient q0, Nat.mul_pos hG0 hPpos, hGev.mul_right P, hq0pos, ?_, hg1, hg2,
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
  have hnL' : G * P * N ≡ 1 [MOD L'] := by
    have : G * P * N = N * (G * P) := by ring
    rw [this]; exact hNL
  refine ⟨?_, ?_⟩
  · have h1 : P * N ≡ t [MOD A] := hPN_Q.of_dvd hAQ
    have h2 : P * N ≡ R / G [MOD A] := h1.trans ht
    have h3 := h2.mul_left' G
    rw [hMA, Nat.mul_div_cancel' hGR] at h3
    calc G * P * N = G * (P * N) := by ring
      _ ≡ R [MOD M] := h3
  · have hnL : G * P * N ≡ 1 [MOD L] := by
      calc G * P * N = G * (P * N) := by ring
        _ ≡ G * t [MOD L] := (hPN_Q.of_dvd hLQ).mul_left G
        _ ≡ 1 [MOD L] := htl
    have hcpG' : a ^ (G * P * N - 1) ≡ 1 [MOD cpG] :=
      ell_dvd_iff.mp (hL.trans ((Nat.modEq_iff_dvd' hn1).mp hnL.symm))
    apply pseudo_triple_even ha hG0 hP1 hN0 hPnp hGP hNGP hPsq hNsq hcpG' hcg
    · intro p hp hpa
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpP := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨hp4, -, hχp⟩ := hPp p hp
      have hpQ : Nat.Coprime p Q := Nat.Coprime.coprime_dvd_left hpP hPQ
      have hJ : jacobiSym (a : ℤ) p = 1 := by
        rw [chiA_apply_nat hQ4 hQ0 hpQ] at hχp
        exact_mod_cast hχp
      have hpow := pow_half_of_jac_one hpp hJ
      have hdv := carLam_dvd hpp hpP hPpos.ne'
      obtain ⟨u, hu⟩ : ∃ u, p - 1 = 2 * u := ⟨(p - 1) / 2, by omega⟩
      have hpu : p / 2 = u := by omega
      have h2cL : 2 ∣ PW.carmichaelLambda P := (Dvd.intro u hu.symm : 2 ∣ p - 1).trans hdv
      have hcL : PW.carmichaelLambda P = 2 * L' := by
        rw [hL']; exact (Nat.mul_div_cancel' h2cL).symm
      have hu1 : u ∣ L' := by
        rw [hu, hcL] at hdv
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdv
      have hu2 : u ∣ G * P * N - 1 := hu1.trans ((Nat.modEq_iff_dvd' hn1).mp hnL'.symm)
      obtain ⟨k, hk⟩ := hu2
      rw [hk, pow_mul, ← hpu]
      simpa using hpow.pow k
    · intro p hp hpa
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpN := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨hp1, hp2⟩ := hNp p hp
      have hpodd : Odd p := hNodd.of_dvd_nat hpN
      have hpQ : (p : ℤ) ≡ -1 [ZMOD Q] := (hp1.of_dvd (by exact_mod_cast hQq0)).trans ha0Qz
      have h4a : 4 * a ∣ p + 1 := by
        have h1 : (Q : ℤ) ∣ (p : ℤ) + 1 := by
          have := (Int.modEq_iff_dvd).mp hpQ.symm
          simpa using this
        have h2 : Q ∣ p + 1 := by exact_mod_cast h1
        exact hQ4.trans h2
      have hJ : jacobiSym (a : ℤ) p = 1 := jac_neg_class ha0 hpodd h4a
      have hpow := pow_half_of_jac_one hpp hJ
      obtain ⟨u, hu⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by obtain ⟨c, hc⟩ := hpodd; omega⟩
      have hpu : p / 2 = u := by omega
      have hu2 : u ∣ G * P * N - 1 := by
        have h1 : ((p : ℤ) - 1) / 2 = (u : ℤ) := by
          rw [hu]; push_cast; omega
        rw [h1] at hp2
        have : (u : ℤ) ∣ ((G * P * N - 1 : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hn1]
          simpa [mul_assoc] using hp2
        exact_mod_cast this
      obtain ⟨k, hk⟩ := hu2
      rw [hk, pow_mul, ← hpu]
      simpa using hpow.pow k

lemma eM_even' {m : ℕ} (hev : Even m) : PW.eM m = 2 := by
  unfold PW.eM
  have : 2 ∣ m := even_iff_two_dvd.mp hev
  exact Nat.gcd_eq_right this

/-- The core of Theorem 1.8 for a class `(M, R, G, t, L)` as in `core_data_even`: more than `x^{1/108-ε}` base-`a`
pseudoprimes `n ≤ x` with `n ≡ R (mod M)`, from Proposition 7.4 for the even modulus `G P` (`h74`) and Lemma 7.8 (`h78`). -/
theorem core_even (h74 : PW.Prop74) (h78 : PW.Lemma78)
    {a M R G t L : ℕ} (ha : 2 ≤ a) (hM : 0 < M) (hG0 : 0 < G) (hGev : Even G) (hGM : G ∣ M) (hGR : G ∣ R)
    (ht : t ≡ R / G [MOD M / G]) (htc : Nat.Coprime t (M / G)) (hL0 : L ≠ 0)
    (hL : ell a (coprimePart a G) ∣ L) (htl : G * t ≡ 1 [MOD L]) (hta : Nat.Coprime t (2 * a))
    (hcg : G / coprimePart a G ∣ a) {Q : ℕ} (hQdef : Q = Nat.lcm (Nat.lcm (M / G) L) (4 * a))
    (hQ4 : 4 * a ∣ Q) (hQ0 : 0 < Q) (hR : PW.RStarChi Q (chiA a Q hQ4 hQ0) (t : ℤ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ R [MOD M] ∧ IsPseudoprime a n}.ncard : ℝ) := by
  obtain ⟨P, q0, a0, ℓ0, hm0, hmev, hq0, hq0e, hg1, hg2, hℓ0, hmain⟩ :=
    core_data_even h78 ha hM hG0 hGev hGM hGR ht htc hL0 hL htl hta hcg hQdef hQ4 hQ0 hR
  set m : ℕ := G * P with hm
  have hm1 : 0 < m := hm0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  set ε₀ : ℝ := min ε (1 / 216) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀le : ε₀ ≤ ε := min_le_left _ _
  have hε₀le' : ε₀ ≤ 1 / 216 := min_le_right _ _
  obtain ⟨X₁, hX₁⟩ := h74 m q0 a0 ℓ0 hm1 hq0 hq0e hg1 hg2 hℓ0 (ε₀ / 2) (by positivity)
  have hc' : 0 < (1 : ℝ) / 108 - ε₀ / 2 := by linarith
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (half_pos hε₀pos)).eventually_ge_atTop
      ((m : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2)))
  refine ⟨max (max ((m : ℝ) * X₁) X₂) 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (m : ℝ) * X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx0 : 0 < x := by linarith
  have hxX₁ : X₁ ≤ x / m := by
    rw [le_div_iff₀ hmR]; linarith
  have hS := hX₁ (x / m) hxX₁
  have hkey : x ^ ((1 : ℝ) / 108 - ε₀) * (m : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2) ≤
      x ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
    have : x ^ ((1 : ℝ) / 108 - ε₀ / 2) =
        x ^ ((1 : ℝ) / 108 - ε₀) * x ^ (ε₀ / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hX₂ x hx2) (Real.rpow_nonneg hx0.le _)
  have hpowS : x ^ ((1 : ℝ) / 108 - ε) ≤ (x / m) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
    calc x ^ ((1 : ℝ) / 108 - ε) ≤ x ^ ((1 : ℝ) / 108 - ε₀) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ x ^ ((1 : ℝ) / 108 - ε₀ / 2) / (m : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hmR _)]; exact hkey
      _ = (x / m) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
          rw [Real.div_rpow hx0.le hmR.le]
  refine lt_of_le_of_lt hpowS (lt_of_lt_of_le hS ?_)
  set T : Set ℕ := {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ R [MOD M] ∧ IsPseudoprime a n} with hT
  have hfin : T.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
  have := Set.ncard_le_ncard_of_injOn (fun N : ℕ => m * N) (t := T)
    (s := PW.Seeds74 m q0 a0 ℓ0 (x / m)) ?_ ?_ hfin
  · exact_mod_cast this
  · rintro N ⟨hNsq, hNx, hNc, hNω, hNp⟩
    have hNp' : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a0 [ZMOD q0] ∧ ((p : ℤ) - 1) / 2 ∣ (m : ℤ) * N - 1 := by
      intro p hp
      obtain ⟨h1, h2⟩ := hNp p hp
      refine ⟨h1, ?_⟩
      rw [eM_even' hmev] at h2
      simpa using h2
    obtain ⟨h1, h2⟩ := hmain N hNsq hNc hNω hNp'
    refine ⟨?_, h1, h2⟩
    have : (m : ℝ) * N ≤ x := by
      have := (le_div_iff₀ hmR).mp hNx
      linarith
    push_cast
    exact this
  · intro N₁ _ N₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hm1 h

end PW2a
