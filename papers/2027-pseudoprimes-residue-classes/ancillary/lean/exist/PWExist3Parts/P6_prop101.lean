import Mathlib
import PWExistStatement
import PWExist2b78
import PWExist2bProp74
import PWExist2a
import PWBases
import P1_chi
import P3_core
import P5a_thm18

namespace PW2a

/-! ### Proposition 10.1 of the paper ("one pseudoprime gives many"), for every base and every pseudoprime `n₁` -/

/-- The local verification that `G N` is a base-`a` pseudoprime (the paper, Proposition 10.1). -/
lemma pseudo_two {a G N : ℕ} (ha : 2 ≤ a) (hG : 1 < G) (hGnp : ¬ G.Prime) (hN : 0 < N)
    (hNG : Nat.Coprime N G) (hNsq : Squarefree N)
    (hcpG : a ^ (G * N - 1) ≡ 1 [MOD coprimePart a G]) (hcg : G / coprimePart a G ∣ a)
    (hNd : ∀ p ∈ N.primeFactors, ¬ p ∣ a → a ^ (G * N - 1) ≡ 1 [MOD p]) :
    IsPseudoprime a (G * N) := by
  have ha0 : a ≠ 0 := by omega
  have hG0 : 0 < G := by omega
  have hGN : G ≤ G * N := Nat.le_mul_of_pos_right G hN
  have hn2 : 2 ≤ G * N := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro hpr
    have hd : G ∣ G * N := dvd_mul_right _ _
    rcases hpr.eq_one_or_self_of_dvd G hd with h | h
    · omega
    · exact hGnp (h ▸ hpr)
  · apply pseudo_of_local ha hn2
    intro p hp hpn
    have hfact : (G * N).factorization p = G.factorization p + N.factorization p := by
      rw [Nat.factorization_mul hG0.ne' hN.ne']
      simp [Finsupp.add_apply]
    have hn1 : 1 ≤ G * N := by omega
    have hpa_one : p ∣ a → 1 ≤ a.factorization p := fun h => hp.factorization_pos_of_dvd ha0 h
    rcases (Nat.Prime.dvd_mul hp).mp hpn with hpG | hpN
    · have hpN : ¬ p ∣ N := fun h => not_dvd_of_coprime' hNG hp h hpG
      have hv : (G * N).factorization p = G.factorization p := by
        rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpN]; simp
      rw [hv]
      refine ⟨fun hpa => ?_, fun hpa => ?_⟩
      · have hcp : (coprimePart a G).factorization p = G.factorization p := by
          rw [cp_fact hG0.ne' hp, if_neg hpa]
        have hdvd : p ^ G.factorization p ∣ coprimePart a G := by
          rw [← hcp]; exact Nat.ordProj_dvd _ _
        exact hcpG.of_dvd hdvd
      · exact ((condG_iff hG0.ne' ha0).mp hcg) p hp hpa
    · have hpG : ¬ p ∣ G := fun h => not_dvd_of_coprime' hNG hp hpN h
      have hv : (G * N).factorization p = 1 := by
        rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpG, fact_one_of_sqf hNsq hp hpN]
      rw [hv]
      refine ⟨fun hpa => ?_, fun hpa => hpa_one hpa⟩
      have := hNd p (Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩) hpa
      simpa using this

/-- **Proposition 10.1 of the paper** (`prop:onemany`), for every base `a ≥ 2` and every base-`a` pseudoprime `n₁`, from Proposition 7.4
for every modulus (`h74`). -/
theorem prop101 (h74 : PW.Prop74) {a m r n₁ : ℕ} (ha : 2 ≤ a) (hm : 0 < m) (hn₁r : n₁ ≡ r [MOD m])
    (hn₁ : IsPseudoprime a n₁) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) <
      ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ n₁ ∣ n ∧ IsPseudoprime a n}.ncard : ℝ) := by
  classical
  obtain ⟨hn1, hn1np, hpow⟩ := hn₁
  have hn1' : 1 ≤ n₁ := hn1.le
  have ha0 : 0 < a := by omega
  have hn₁0 : 0 < n₁ := by omega
  set cp := coprimePart a n₁ with hcp
  have hcpd : cp ∣ n₁ := (cp_dvd_self hn₁0.ne').1
  have hcpc : Nat.Coprime a cp := (cp_dvd_self hn₁0.ne').2.symm
  set ℓ₁ := ell a cp with hℓ₁
  have hℓ₁n : ℓ₁ ∣ n₁ - 1 := PW.ell_dvd_pred hpow hcpd hcpc hn1'
  set q₀ := Nat.lcm (Nat.lcm (4 * a) m) ℓ₁ with hq₀
  have hℓ₁0 : ℓ₁ ≠ 0 := ell_ne_zero (cp_pos hn₁0.ne').ne' hcpc
  have hq₀pos : 0 < q₀ := Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (Nat.lcm_ne_zero (by omega) hm.ne') hℓ₁0)
  have h4aq₀ : 4 * a ∣ q₀ := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have hmq₀ : m ∣ q₀ := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have hℓq₀ : ℓ₁ ∣ q₀ := Nat.dvd_lcm_right _ _
  have h4q₀ : 4 ∣ q₀ := (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans h4aq₀
  have hq₀e : Even q₀ := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4).trans h4q₀)
  have hg1 : Int.gcd (-1 : ℤ) q₀ = 1 := by simp
  have hg2 : Int.gcd ((-1 : ℤ) - 1) q₀ = 2 := by
    have h2q : 2 ∣ q₀ := (by norm_num : 2 ∣ 4).trans h4q₀
    rw [Int.gcd_eq_natAbs]
    simpa using Nat.gcd_eq_left h2q
  set ε₀ : ℝ := min ε (1 / 216) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀le : ε₀ ≤ ε := min_le_left _ _
  have hε₀le' : ε₀ ≤ 1 / 216 := min_le_right _ _
  obtain ⟨X₁, hX₁⟩ := h74 n₁ q₀ (-1) 2 hn₁0 hq₀pos hq₀e hg1 hg2 (by norm_num) (ε₀ / 2) (by positivity)
  have hmR : (0 : ℝ) < n₁ := by exact_mod_cast hn₁0
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (half_pos hε₀pos)).eventually_ge_atTop
      ((n₁ : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2)))
  refine ⟨max (max ((n₁ : ℝ) * X₁) X₂) 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (n₁ : ℝ) * X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx0 : 0 < x := by linarith
  have hxX₁ : X₁ ≤ x / n₁ := by
    rw [le_div_iff₀ hmR]; linarith
  have hS := hX₁ (x / n₁) hxX₁
  have hkey : x ^ ((1 : ℝ) / 108 - ε₀) * (n₁ : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2) ≤
      x ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
    have : x ^ ((1 : ℝ) / 108 - ε₀ / 2) = x ^ ((1 : ℝ) / 108 - ε₀) * x ^ (ε₀ / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hX₂ x hx2) (Real.rpow_nonneg hx0.le _)
  have hpowS : x ^ ((1 : ℝ) / 108 - ε) ≤ (x / n₁) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
    calc x ^ ((1 : ℝ) / 108 - ε) ≤ x ^ ((1 : ℝ) / 108 - ε₀) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ x ^ ((1 : ℝ) / 108 - ε₀ / 2) / (n₁ : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hmR _)]; exact hkey
      _ = (x / n₁) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
          rw [Real.div_rpow hx0.le hmR.le]
  refine lt_of_le_of_lt hpowS (lt_of_lt_of_le hS ?_)
  set T : Set ℕ := {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ n₁ ∣ n ∧ IsPseudoprime a n} with hT
  have hfin : T.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
  have := Set.ncard_le_ncard_of_injOn (fun N : ℕ => n₁ * N) (t := T)
    (s := PW.Seeds74 n₁ q₀ (-1) 2 (x / n₁)) ?_ ?_ hfin
  · exact_mod_cast this
  · rintro N ⟨hNsq, hNx, hNc, hNω, hNp⟩
    have hN0 : 0 < N := Nat.pos_of_ne_zero hNsq.ne_zero
    have hNcop : Nat.Coprime N n₁ := hNc.coprime_dvd_right ⟨2 * q₀, by ring⟩
    have hNodd : Odd N := Nat.coprime_two_right.mp (hNc.coprime_dvd_right ⟨n₁ * q₀, by ring⟩)
    have hNq₀ : Nat.Coprime N q₀ := hNc.coprime_dvd_right ⟨2 * n₁, by ring⟩
    -- `N ≡ 1 (mod q₀)`
    have hNeven : Even N.primeFactors.card := by
      have : N.primeFactors.card % 2 = 2 % 2 := hNω
      rw [Nat.even_iff]; omega
    have hN1 : N ≡ 1 [MOD q₀] := by
      have hprod : N = ∏ p ∈ N.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hNsq).symm
      rw [← ZMod.natCast_eq_natCast_iff]
      have h2 : ((N : ℕ) : ZMod q₀) = ∏ p ∈ N.primeFactors, (p : ZMod q₀) := by
        conv_lhs => rw [hprod]
        rw [Nat.cast_prod]
      have h3 : ∀ p ∈ N.primeFactors, (p : ZMod q₀) = -1 := by
        intro p hp
        have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hNp p hp).1
        simpa using this
      rw [h2, Finset.prod_congr rfl h3, Finset.prod_const, hNeven.neg_one_pow]
      simp
    have hnn₁ : n₁ * N ≡ n₁ [MOD q₀] := by
      calc n₁ * N ≡ n₁ * 1 [MOD q₀] := hN1.mul_left n₁
        _ = n₁ := mul_one n₁
    have hn1ℓ : n₁ ≡ 1 [MOD ℓ₁] := ((Nat.modEq_iff_dvd' hn1').mpr hℓ₁n).symm
    have hnℓ : n₁ * N ≡ 1 [MOD ℓ₁] := (hnn₁.of_dvd hℓq₀).trans hn1ℓ
    have hnN1 : 1 ≤ n₁ * N := Nat.mul_pos hn₁0 hN0
    have hcpG : a ^ (n₁ * N - 1) ≡ 1 [MOD cp] :=
      ell_dvd_iff.mp ((Nat.modEq_iff_dvd' hnN1).mp hnℓ.symm)
    have hcg : n₁ / cp ∣ a := (condG_iff hn₁0.ne' ha0.ne').mpr
      (fun p hp hpa => PW.val_le hp hpa ha0.ne' hpow (by omega))
    have hps : IsPseudoprime a (n₁ * N) := by
      apply pseudo_two ha hn1 hn1np hN0 hNcop hNsq hcpG hcg
      intro p hp hpa
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpN := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨hp1, hp2⟩ := hNp p hp
      have hpodd : Odd p := hNodd.of_dvd_nat hpN
      have hpq : (p : ℤ) ≡ -1 [ZMOD q₀] := hp1
      have h4a : 4 * a ∣ p + 1 := by
        have h1 : (q₀ : ℤ) ∣ (p : ℤ) + 1 := by
          have := (Int.modEq_iff_dvd).mp hpq.symm
          simpa using this
        have h2 : q₀ ∣ p + 1 := by exact_mod_cast h1
        exact h4aq₀.trans h2
      have hJ : jacobiSym (a : ℤ) p = 1 := jac_neg_class ha0 hpodd h4a
      have hpow' := pow_half_of_jac_one hpp hJ
      obtain ⟨u, hu⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by obtain ⟨c, hc⟩ := hpodd; omega⟩
      have hpu : p / 2 = u := by omega
      have hu2 : u ∣ n₁ * N - 1 := by
        have he : PW.eM n₁ = 1 ∨ PW.eM n₁ = 2 := by
          unfold PW.eM
          have hd : Nat.gcd n₁ 2 ∣ 2 := Nat.gcd_dvd_right _ _
          have : Nat.gcd n₁ 2 ∈ Nat.divisors 2 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
          have hd2 : Nat.divisors 2 = {1, 2} := by decide
          rw [hd2] at this
          simpa using this
        have hZ : (u : ℤ) ∣ ((n₁ * N - 1 : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hnN1]
          rcases he with he | he
          · rw [he] at hp2
            have h1 : ((p : ℤ) - 1) / ((1 : ℕ) : ℤ) = 2 * (u : ℤ) := by rw [hu]; push_cast; omega
            rw [h1] at hp2
            exact (dvd_mul_left (u : ℤ) 2).trans hp2
          · rw [he] at hp2
            have h1 : ((p : ℤ) - 1) / ((2 : ℕ) : ℤ) = (u : ℤ) := by rw [hu]; push_cast; omega
            rw [h1] at hp2
            exact hp2
        exact_mod_cast hZ
      obtain ⟨k, hk⟩ := hu2
      rw [hk, pow_mul, ← hpu]
      simpa using hpow'.pow k
    refine ⟨?_, ?_, dvd_mul_right _ _, hps⟩
    · have : (n₁ : ℝ) * N ≤ x := by
        have := (le_div_iff₀ hmR).mp hNx
        linarith
      push_cast
      exact this
    · exact ((hnn₁.of_dvd hmq₀).trans hn₁r)
  · intro N₁ _ N₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hn₁0 h

end PW2a
