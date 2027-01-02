/-
  Stage 2b of the existence chain (1 Jan 2027): variants of paper 242's accepted `p246y_primes`, `p246y_class`, `p246y_verify`
  (Prove2Me theorems of mission `LarsenShiftedCarmichael`, by vincentmele, Apache-2.0), the helpers of
  `lemma_9_6_square_multiplier`, for Lemma 7.8 of the paper (a real character `χ`, `G` any positive integer, (R★)).
  Edits, made by `gen_2b_78aux.py`:
   * `primes`: `Odd g` -> `0 < g`; new conclusion: every prime `p` of `S` is `≡ as i (mod q)` for some `i < n`
     (the individual congruences that `χ(p) = 1` needs; the proof already built each prime in its class);
   * `class78`: `Odd g` -> `0 < g` (so `v = g ∏ S` may be even, with `g` squarefree); the modulus `lcm(q, 8)` of the class of
     `c` becomes `lcm(q, 16)`, so that `n = (c-1)/2` is determined modulo 8; new reciprocity step `flip'` for even `v'`
     (`J(v' | n)` depends on `n` modulo `4 v'`, Mathlib's `jacobiSym.mod_right'`); the set `B₀` of primes at which `c` is
     prescribed also contains the primes `T` of `G` (so `rad G ∣ W`), new conclusion `∀ ℓ ∈ T, ℓ ∣ W`;
   * `verify78`: `Odd g` -> `0 < g`; new conclusion `P.primeFactors = insert pk S`.
  States no theorem of the paper; helper for `PWExist2b78.lean`.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246y_sqmod



namespace PW2bY2


private lemma crt_system (Q : ℕ) (hQ : 0 < Q) (a : ℕ) (B : Finset ℕ) (hB : ∀ ℓ ∈ B, ℓ.Prime ∧ ¬ ℓ ∣ Q)
    (r : ℕ → ℕ) : ∃ c : ℕ, c ≡ a [MOD Q] ∧ ∀ ℓ ∈ B, c ≡ r ℓ [MOD ℓ] := by
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset r id B (fun ℓ hℓ => (hB ℓ hℓ).1.ne_zero)
    (by
      intro x hx y hy hxy
      exact (Nat.coprime_primes (hB x hx).1 (hB y hy).1).2 hxy)
  have hcop : Nat.Coprime Q (∏ ℓ ∈ B, ℓ) := by
    apply Nat.Coprime.prod_right
    intro ℓ hℓ
    exact ((Nat.Prime.coprime_iff_not_dvd (hB ℓ hℓ).1).2 (hB ℓ hℓ).2).symm
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop a k
  refine ⟨x, hx1, fun ℓ hℓ => ?_⟩
  have h1 : x ≡ k [MOD ℓ] := Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem _ hℓ) hx2
  exact h1.trans (hk ℓ hℓ)

private lemma dir_system (Q : ℕ) (hQ : 0 < Q) (a : ℕ) (hQa : Nat.Coprime a Q) (B : Finset ℕ)
    (hB : ∀ ℓ ∈ B, ℓ.Prime ∧ ¬ ℓ ∣ Q) (r : ℕ → ℕ) (hr : ∀ ℓ ∈ B, Nat.Coprime (r ℓ) ℓ) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ a [MOD Q] ∧ ∀ ℓ ∈ B, p ≡ r ℓ [MOD ℓ] := by
  obtain ⟨c, hc1, hc2⟩ := crt_system Q hQ a B hB r
  have hcQ : Nat.Coprime c Q := by
    have := Nat.ModEq.gcd_eq hc1
    unfold Nat.Coprime at hQa ⊢
    rw [this]; exact hQa
  have hcB : Nat.Coprime c (∏ ℓ ∈ B, ℓ) := by
    apply Nat.Coprime.prod_right
    intro ℓ hℓ
    have := Nat.ModEq.gcd_eq (hc2 ℓ hℓ)
    unfold Nat.Coprime at hr ⊢
    rw [this]; exact hr ℓ hℓ
  have hcop : Nat.Coprime c (Q * ∏ ℓ ∈ B, ℓ) := Nat.Coprime.mul_right hcQ hcB
  haveI : NeZero (Q * ∏ ℓ ∈ B, ℓ) :=
    ⟨(Nat.mul_pos hQ (Finset.prod_pos (fun ℓ hℓ => (hB ℓ hℓ).1.pos))).ne'⟩
  have hunit : IsUnit ((c : ℕ) : ZMod (Q * ∏ ℓ ∈ B, ℓ)) := (ZMod.isUnit_iff_coprime _ _).2 hcop
  obtain ⟨p, hpN, hp, hpc⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit N
  have hmod : p ≡ c [MOD Q * ∏ ℓ ∈ B, ℓ] := (ZMod.natCast_eq_natCast_iff _ _ _).1 hpc
  refine ⟨p, hp, hpN, ?_, fun ℓ hℓ => ?_⟩
  · exact (Nat.ModEq.of_dvd (dvd_mul_right _ _) hmod).trans hc1
  · exact (Nat.ModEq.of_dvd ((Finset.dvd_prod_of_mem _ hℓ).trans (dvd_mul_left _ _)) hmod).trans (hc2 ℓ hℓ)

private theorem nextprime (q g : ℕ) (hq : 0 < q) (hg0 : 0 < g) (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p)
    (a : ℤ) (ha : Int.gcd a (Nat.lcm q 4) = 1) (ha4 : a ≡ 3 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a - 1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ (p : ℤ) ≡ a [ZMOD q] ∧ p % 4 = 3 ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 3 * q * g * ∏ p' ∈ S, p' → ¬ ℓ ∣ (p - 1) / 2 := by
  set Q := Nat.lcm q 8 with hQ
  have hQpos : 0 < Q := Nat.lcm_pos hq (by norm_num)
  have h8Q : 8 ∣ Q := Nat.dvd_lcm_right _ _
  have hqQ : q ∣ Q := Nat.dvd_lcm_left _ _
  have ha_odd : ¬ (2 : ℤ) ∣ a := by
    intro h
    have h1 : (4 : ℤ) ∣ a - 3 := (Int.ModEq.dvd ha4.symm)
    have h2 : (2 : ℤ) ∣ a - 3 := dvd_trans (by norm_num) h1
    have h3 : (2 : ℤ) ∣ 3 := by
      have := dvd_sub h h2
      simpa using this
    omega
  have haQ : Nat.Coprime a.natAbs Q := by
    have hq' : Nat.Coprime a.natAbs q := by
      have h1 : Nat.Coprime a.natAbs (Nat.lcm q 4) := ha
      exact Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_left _ _) h1
    have h2 : Nat.Coprime a.natAbs 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h; apply ha_odd; exact Int.natCast_dvd.2 h
    have h8 : Nat.Coprime a.natAbs 8 := by
      have : Nat.Coprime a.natAbs (2 ^ 3) := Nat.Coprime.pow_right 3 h2
      simpa using this
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul q 8) (Nat.Coprime.mul_right hq' h8)
  -- a natural representative
  set a' : ℕ := (a % (Q : ℤ)).toNat with ha'
  have ha'eq : (a' : ℤ) = a % (Q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hQpos.ne'))
  have ha'mod : (a' : ℤ) ≡ a [ZMOD Q] := by rw [ha'eq]; exact Int.mod_modEq a Q
  have ha'cop : Nat.Coprime a' Q := by
    have h1 : Int.gcd (a' : ℤ) (Q : ℤ) = 1 := by
      rw [ha'eq, Int.gcd_emod]; exact haQ
    simpa [Int.gcd_natCast_natCast] using h1
  set B : Finset ℕ := (Nat.primeFactors (3 * q * g * ∏ p' ∈ S, p')).filter (fun ℓ => ¬ ℓ ∣ Q) with hB
  have hBp : ∀ ℓ ∈ B, ℓ.Prime ∧ ¬ ℓ ∣ Q := by
    intro ℓ hℓ
    rw [hB, Finset.mem_filter, Nat.mem_primeFactors] at hℓ
    exact ⟨hℓ.1.1, hℓ.2⟩
  have hr : ∀ ℓ ∈ B, Nat.Coprime 2 ℓ := by
    intro ℓ hℓ
    have hne : ℓ ≠ 2 := by
      rintro rfl
      exact (hBp 2 hℓ).2 (dvd_trans (by norm_num) h8Q)
    exact (Nat.coprime_primes Nat.prime_two (hBp ℓ hℓ).1).2 (Ne.symm hne)
  obtain ⟨p, hp, hpN, hpQ, hpB⟩ := dir_system Q hQpos a' ha'cop B hBp (fun _ => 2) hr N
  have hpa : (p : ℤ) ≡ a [ZMOD Q] := ((Int.natCast_modEq_iff).2 hpQ).trans ha'mod
  have hp4 : p % 4 = 3 := by
    have h4 : (p : ℤ) ≡ a [ZMOD 4] := Int.ModEq.of_dvd (by exact_mod_cast dvd_trans (by norm_num) h8Q) hpa
    have := h4.trans ha4
    unfold Int.ModEq at this
    omega
  refine ⟨p, hp, hpN, Int.ModEq.of_dvd (by exact_mod_cast hqQ) hpa, hp4, ?_⟩
  intro ℓ hℓ hℓd hdiv
  have hp1' : 1 ≤ p := hp.one_lt.le
  have hp1 : ℓ ∣ p - 1 := dvd_trans hdiv (Nat.div_dvd_of_dvd (by omega))
  have hpm1 : 1 ≡ p [MOD ℓ] := (Nat.modEq_iff_dvd' hp1').2 hp1
  by_cases hℓQ : ℓ ∣ Q
  · have hℓ2 : ℓ ∣ q * 8 := hℓQ.trans (Nat.lcm_dvd_mul q 8)
    rcases (Nat.Prime.dvd_mul hℓ).1 hℓ2 with hq1 | h8
    · by_cases hℓ2' : ℓ = 2
      · subst hℓ2'; omega
      · apply ha1 ℓ (Nat.mem_primeFactors.2 ⟨hℓ, hq1, hq.ne'⟩) hℓ2'
        have h1 : (p : ℤ) ≡ a [ZMOD ℓ] := Int.ModEq.of_dvd (by exact_mod_cast hq1.trans hqQ) hpa
        have h2 : (1 : ℤ) ≡ (p : ℤ) [ZMOD ℓ] := by exact_mod_cast (Int.natCast_modEq_iff (a := 1) (b := p) (n := ℓ)).2 hpm1
        exact (Int.modEq_iff_dvd.1 (h2.trans h1))
    · have : ℓ = 2 := by
        have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 (hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 3 by simpa using h8))
        exact this
      subst this; omega
  · have hne : 3 * q * g * ∏ p' ∈ S, p' ≠ 0 := by
      have hS0 : 0 < ∏ p' ∈ S, p' := Finset.prod_pos hS
      positivity
    have hℓB : ℓ ∈ B := by
      rw [hB, Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hℓ, hℓd, hne⟩, hℓQ⟩
    have h2 := hpB ℓ hℓB
    have h3 : 1 ≡ 2 [MOD ℓ] := hpm1.trans h2
    have h4 : ℓ ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by norm_num)).1 h3
    have : ℓ ∣ 1 := by simpa using h4
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 this)


private lemma cop_small (m p : ℕ) (hp : p.Prime) (h0 : 0 < m) (hlt : m < p) : Nat.Coprime m p := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

private theorem primes (q g : ℕ) (hq : 0 < q) (hg0 : 0 < g) (n : ℕ) (as : ℕ → ℤ)
    (has : ∀ i < n, Int.gcd (as i) (Nat.lcm q 4) = 1 ∧ as i ≡ 3 [ZMOD 4] ∧
      ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as i - 1) :
    ∃ S : Finset ℕ, S.card = n ∧
      (∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ max 3 (max q g) < p ∧
        Nat.Coprime ((p - 1) / 2) (3 * q * g * ∏ p' ∈ S, p')) ∧
      ((∏ p ∈ S, p : ℕ) : ℤ) ≡ ∏ i ∈ Finset.range n, as i [ZMOD q] ∧
      (∀ p ∈ S, ∃ i < n, (p : ℤ) ≡ as i [ZMOD q]) := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨S, hcard, hS, hmod, hind⟩ := ih (fun i hi => has i (by omega))
    obtain ⟨ha, ha4, ha1⟩ := has n (by omega)
    have hSpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
    obtain ⟨p, hp, hpN, hpa, hp4, hpc⟩ := nextprime q g hq hg0 S hSpos (as n) ha ha4 ha1
      (max (max 3 (max q g)) (S.sup id))
    have hpN1 : max 3 (max q g) < p := lt_of_le_of_lt (le_max_left _ _) hpN
    have hpS : ∀ p' ∈ S, p' < p := by
      intro p' hp'
      have h1 : p' ≤ S.sup id := Finset.le_sup (f := id) hp'
      exact lt_of_le_of_lt (h1.trans (le_max_right _ _)) hpN
    have hpnot : p ∉ S := fun h => by have := hpS p h; omega
    have hp3 : 3 < p := lt_of_le_of_lt (le_max_left _ _) hpN1
    refine ⟨insert p S, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hpnot, hcard]
    · have hprod : ∏ p' ∈ insert p S, p' = p * ∏ p' ∈ S, p' := Finset.prod_insert hpnot
      intro x hx
      rw [hprod]
      rcases Finset.mem_insert.1 hx with rfl | hxS
      · refine ⟨hp, hp4, hpN1, ?_⟩
        have hM0 : 0 < (x - 1) / 2 := by omega
        have hM1 : Nat.Coprime ((x - 1) / 2) (3 * q * g * ∏ p' ∈ S, p') := by
          apply Nat.Coprime.symm
          apply Nat.coprime_of_dvd
          intro k hk hkd hkM
          exact hpc k hk hkd hkM
        have hM2 : Nat.Coprime ((x - 1) / 2) x := cop_small _ _ hp hM0 (by omega)
        have : 3 * q * g * (x * ∏ p' ∈ S, p') = (3 * q * g * ∏ p' ∈ S, p') * x := by ring
        rw [this]
        exact Nat.Coprime.mul_right hM1 hM2
      · refine ⟨(hS x hxS).1, (hS x hxS).2.1, (hS x hxS).2.2.1, ?_⟩
        have hM0 : 0 < (x - 1) / 2 := by
          have := (hS x hxS).1.two_le; have := (hS x hxS).2.1; omega
        have hM2 : Nat.Coprime ((x - 1) / 2) p := cop_small _ _ hp hM0 (by
          have := hpS x hxS; omega)
        have : 3 * q * g * (p * ∏ p' ∈ S, p') = (3 * q * g * ∏ p' ∈ S, p') * p := by ring
        rw [this]
        exact Nat.Coprime.mul_right (hS x hxS).2.2.2 hM2
    · have hprod : ((∏ p' ∈ insert p S, p' : ℕ) : ℤ) = (p : ℤ) * ((∏ p' ∈ S, p' : ℕ) : ℤ) := by
        rw [Finset.prod_insert hpnot]; push_cast; ring
      rw [hprod, Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range n, as i) (as n)]
      exact Int.ModEq.mul hpa hmod
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hxS
      · exact ⟨n, by omega, hpa⟩
      · obtain ⟨i, hi, h⟩ := hind x hxS
        exact ⟨i, by omega, h⟩

end PW2bY2

theorem _root_.PW.Two.primes (q g : ℕ) (hq : 0 < q) (hg0 : 0 < g) (n : ℕ) (as : ℕ → ℤ)
    (has : ∀ i < n, Int.gcd (as i) (Nat.lcm q 4) = 1 ∧ as i ≡ 3 [ZMOD 4] ∧
      ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as i - 1) :
    ∃ S : Finset ℕ, S.card = n ∧
      (∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ max 3 (max q g) < p ∧
        Nat.Coprime ((p - 1) / 2) (3 * q * g * ∏ p' ∈ S, p')) ∧
      ((∏ p ∈ S, p : ℕ) : ℤ) ≡ ∏ i ∈ Finset.range n, as i [ZMOD q] ∧
      (∀ p ∈ S, ∃ i < n, (p : ℤ) ≡ as i [ZMOD q]) :=
  PW2bY2.primes q g hq hg0 n as has




namespace PW2bY5

/-- `8 v ∣ W` for squarefree `v ∣ W` and `16 ∣ W` (for even `v = 2w`, `w` odd: `8 v = 16 w`). -/
lemma eight_mul_dvd (v W : ℕ) (hsq : Squarefree v) (h16 : 16 ∣ W) (hv : v ∣ W) : 8 * v ∣ W := by
  rcases Nat.even_or_odd v with ⟨w, hw⟩ | hodd
  · have hw2 : v = 2 * w := by omega
    have hwodd : Odd w := by
      rcases Nat.even_or_odd w with ⟨u, hu⟩ | ho
      · exfalso
        have h4 : 2 * 2 ∣ v := ⟨u, by omega⟩
        have := hsq 2 h4
        exact absurd (Nat.isUnit_iff.1 this) (by norm_num)
      · exact ho
    have hcop : Nat.Coprime 16 w := by
      have : Nat.Coprime 2 w := Nat.coprime_two_left.2 hwodd
      simpa using Nat.Coprime.pow_left 4 this
    have hwW : w ∣ W := (Dvd.intro_left 2 hw2.symm).trans hv
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h16 hwW
    have e : 8 * v = 16 * w := by omega
    rw [e]; exact this
  · have hcop8 : Nat.Coprime 8 v := by
      have : Nat.Coprime 2 v := Nat.coprime_two_left.2 hodd
      simpa using Nat.Coprime.pow_left 3 this
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop8 (dvd_trans (by norm_num) h16) hv

lemma eight_mul_dvd_int (v : ℕ) (hsq : Squarefree v) (X : ℤ) (h16 : (16 : ℤ) ∣ X) (hv : (v : ℤ) ∣ X) :
    ((8 * v : ℕ) : ℤ) ∣ X := by
  have h16' : ((16 : ℕ) : ℤ) ∣ X := by exact_mod_cast h16
  exact Int.natCast_dvd.2 (eight_mul_dvd v X.natAbs hsq (Int.natCast_dvd.1 h16') (Int.natCast_dvd.1 hv))

/-- The reciprocity step of `p246y_class`, for a possibly even `v'`: changing `n` modulo `4 v'` and modulo the prime `p`
changes `J(p v' | n)` by `J(n | p) / J(n' | p)`. -/
lemma flip' (p v' n n' : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hv'0 : v' ≠ 0) (hn : Odd n) (hn' : Odd n')
    (h4 : (n : ℤ) ≡ (n' : ℤ) [ZMOD ((4 * v' : ℕ) : ℤ)]) (h1 : jacobiSym (n' : ℤ) p = 1) :
    jacobiSym ((p * v' : ℕ) : ℤ) n = jacobiSym (n : ℤ) p * jacobiSym ((p * v' : ℕ) : ℤ) n' := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have h4' : n ≡ n' [MOD 4 * v'] := (Int.natCast_modEq_iff).1 h4
  have h44 : n ≡ n' [MOD 4] := Nat.ModEq.of_dvd (dvd_mul_right 4 v') h4'
  have hmul : ∀ m : ℕ, jacobiSym ((p * v' : ℕ) : ℤ) m = jacobiSym (p : ℤ) m * jacobiSym (v' : ℤ) m := by
    intro m; push_cast; exact jacobiSym.mul_left _ _ _
  have hv : jacobiSym (v' : ℤ) n = jacobiSym (v' : ℤ) n' := by
    rw [jacobiSym.mod_right' v' hn, jacobiSym.mod_right' v' hn']
    congr 1
  have hsign : ((-1 : ℤ)) ^ (p / 2 * (n / 2)) = (-1) ^ (p / 2 * (n' / 2)) := by
    rw [neg_one_pow_eq_pow_mod_two (R := ℤ) (n := p / 2 * (n / 2)),
      neg_one_pow_eq_pow_mod_two (R := ℤ) (n := p / 2 * (n' / 2))]
    congr 1
    rw [Nat.mul_mod, Nat.mul_mod (p / 2)]
    congr 2
    unfold Nat.ModEq at h44
    omega
  rw [hmul n, hmul n', hv, jacobiSym.quadratic_reciprocity hpodd hn, jacobiSym.quadratic_reciprocity hpodd hn', hsign, h1]
  ring


private lemma flip (p v' n n' : ℕ) (hp0 : p ≠ 0) (hv'0 : v' ≠ 0) (hv : Odd (p * v')) (hn : Odd n)
    (hn' : Odd n') (h4 : n % 4 = n' % 4) (hmod : (n : ℤ) ≡ (n' : ℤ) [ZMOD v'])
    (h1 : jacobiSym (n' : ℤ) p = 1) :
    jacobiSym ((p * v' : ℕ) : ℤ) n = jacobiSym (n : ℤ) p * jacobiSym ((p * v' : ℕ) : ℤ) n' := by
  rw [jacobiSym.quadratic_reciprocity hv hn, jacobiSym.quadratic_reciprocity hv hn']
  have hsign : ((-1 : ℤ)) ^ (p * v' / 2 * (n / 2)) = (-1) ^ (p * v' / 2 * (n' / 2)) := by
    rw [neg_one_pow_eq_pow_mod_two (R := ℤ) (n := p * v' / 2 * (n / 2)),
      neg_one_pow_eq_pow_mod_two (R := ℤ) (n := p * v' / 2 * (n' / 2))]
    congr 1
    rw [Nat.mul_mod, Nat.mul_mod (p * v' / 2)]
    congr 2
    omega
  have hJ : ∀ m : ℕ, jacobiSym (m : ℤ) (p * v') = jacobiSym (m : ℤ) p * jacobiSym (m : ℤ) v' :=
    fun m => jacobiSym.mul_right' _ hp0 hv'0
  have hJ' : jacobiSym (n : ℤ) v' = jacobiSym (n' : ℤ) v' := jacobiSym.mod_left' hmod
  rw [hsign, hJ n, hJ n', hJ', h1]
  ring




private lemma exists_x (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ x : ℕ, ¬ p ∣ x ∧ ¬ p ∣ 2 * x + 1 ∧ jacobiSym (x : ℤ) p = ε := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  rcases hε with rfl | rfl
  · refine ⟨1, ?_, ?_, by simp⟩
    · intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    · intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  · have key : ∀ b' : ZMod p, ¬ IsSquare b' → 2 * b' + 1 ≠ 0 →
        ∃ x : ℕ, ¬ p ∣ x ∧ ¬ p ∣ 2 * x + 1 ∧ jacobiSym (x : ℤ) p = -1 := by
      intro b' hb' h2b
      refine ⟨b'.val, ?_, ?_, ?_⟩
      · intro h
        apply hb'
        have : (b'.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
        rw [ZMod.natCast_zmod_val] at this
        rw [this]; exact ⟨0, by simp⟩
      · intro h
        apply h2b
        have := (ZMod.natCast_eq_zero_iff _ _).2 h
        push_cast at this
        rwa [ZMod.natCast_zmod_val] at this
      · rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
        simpa using hb'
    obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
      rw [ZMod.ringChar_zmod_n]; omega)
    by_cases h2b : 2 * b + 1 = 0
    · have hb4 : ¬ IsSquare (4 * b) := by
        intro hsq
        apply hb
        have := hsq.mul (⟨(2 : ZMod p)⁻¹, rfl⟩ : IsSquare ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹))
        have e : (4 * b) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) = b := by
          calc (4 * b) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹)
              = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) * b := by ring
            _ = b := by rw [mul_inv_cancel₀ h2]; ring
        rwa [e] at this
      refine key (4 * b) hb4 ?_
      intro h
      apply h3
      have : (2 : ZMod p) * b = -1 := by linear_combination h2b
      linear_combination (-1 : ZMod p) * h + 4 * h2b
    · exact key b hb h2b




private lemma cop_c (Q : ℕ) (hQ : 0 < Q) (B : Finset ℕ) (a : ℤ) (c : ℕ) (r : ℕ → ℕ)
    (hB : ∀ ℓ ∈ B, ℓ.Prime ∧ ¬ ℓ ∣ Q) (hrv : ∀ ℓ ∈ B, ¬ r ℓ ≡ 0 [MOD ℓ])
    (hacop : Int.gcd a Q = 1) (hc : (c : ℤ) ≡ a [ZMOD Q]) (hcB : ∀ ℓ ∈ B, c ≡ r ℓ [MOD ℓ]) :
    Nat.Coprime c (Q * ∏ ℓ ∈ B, ℓ) := by
  have hcQ : Nat.Coprime c Q := by
    have h1 : Int.gcd (c : ℤ) (Q : ℤ) = 1 := by
      rw [← Int.gcd_emod, hc, Int.gcd_emod]; exact hacop
    simpa [Int.gcd_natCast_natCast] using h1
  have hcB' : Nat.Coprime c (∏ ℓ ∈ B, ℓ) := by
    apply Nat.Coprime.prod_right
    intro ℓ hℓ
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd (hB ℓ hℓ).1]
    intro hd
    apply hrv ℓ hℓ
    have h0 : c ≡ 0 [MOD ℓ] := (Nat.modEq_zero_iff_dvd).2 hd
    exact (hcB ℓ hℓ).symm.trans h0
  exact Nat.Coprime.mul_right hcQ hcB'

private lemma mod4_c (Q : ℕ) (h4 : 4 ∣ Q) (a : ℤ) (ha4 : a ≡ 3 [ZMOD 4]) (c : ℕ) (hc : (c : ℤ) ≡ a [ZMOD Q]) :
    c % 4 = 3 := by
  have h := (Int.ModEq.of_dvd (by exact_mod_cast h4) hc).trans ha4
  unfold Int.ModEq at h
  omega

private lemma half_cop (q : ℕ) (Q : ℕ) (hQ : Q = Nat.lcm q 16) (hq : 0 < q) (B : Finset ℕ) (a : ℤ) (c : ℕ) (r : ℕ → ℕ)
    (hB : ∀ ℓ ∈ B, ℓ.Prime ∧ ¬ ℓ ∣ Q) (hrv : ∀ ℓ ∈ B, ¬ r ℓ ≡ 1 [MOD ℓ])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a - 1)
    (hc : (c : ℤ) ≡ a [ZMOD Q]) (hcB : ∀ ℓ ∈ B, c ≡ r ℓ [MOD ℓ]) (hc4 : c % 4 = 3) :
    Nat.Coprime ((c - 1) / 2) ((Q * ∏ ℓ ∈ B, ℓ) / 2) := by
  have h8Q : 16 ∣ Q := by rw [hQ]; exact Nat.dvd_lcm_right _ _
  have hqQ : q ∣ Q := by rw [hQ]; exact Nat.dvd_lcm_left _ _
  apply Nat.coprime_of_dvd
  intro k hk hkn hkW
  have hkW' : k ∣ Q * ∏ ℓ ∈ B, ℓ := hkW.trans (Nat.div_dvd_of_dvd (dvd_mul_of_dvd_left (dvd_trans (by norm_num) h8Q) _))
  have hc1 : 1 ≤ c := by omega
  have hkc : k ∣ c - 1 := hkn.trans (Nat.div_dvd_of_dvd (by omega))
  have hc1k : 1 ≡ c [MOD k] := (Nat.modEq_iff_dvd' hc1).2 hkc
  rcases (Nat.Prime.dvd_mul hk).1 hkW' with hkQ | hkB
  · have hkQ' : k ∣ q * 16 := hkQ.trans (by rw [hQ]; exact Nat.lcm_dvd_mul q 16)
    rcases (Nat.Prime.dvd_mul hk).1 hkQ' with hkq | hk8
    · by_cases hk2 : k = 2
      · subst hk2; omega
      · apply ha1 k (Nat.mem_primeFactors.2 ⟨hk, hkq, hq.ne'⟩) hk2
        have h1 : (c : ℤ) ≡ a [ZMOD k] := Int.ModEq.of_dvd (by exact_mod_cast hkq.trans hqQ) hc
        have h2 : (1 : ℤ) ≡ (c : ℤ) [ZMOD k] := by
          exact_mod_cast (Int.natCast_modEq_iff (a := 1) (b := c) (n := k)).2 hc1k
        exact Int.modEq_iff_dvd.1 (h2.trans h1)
    · have : k = 2 := (Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).1
        (hk.dvd_of_dvd_pow (show k ∣ 2 ^ 4 by simpa using hk8))
      subst this; omega
  · obtain ⟨ℓ, hℓ, hkℓ⟩ := (Prime.dvd_finset_prod_iff hk.prime _).1 hkB
    have hkℓ' : k = ℓ := (Nat.prime_dvd_prime_iff_eq hk (hB ℓ hℓ).1).1 hkℓ
    subst hkℓ'
    apply hrv k hℓ
    exact (hcB k hℓ).symm.trans hc1k.symm




private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro x hx y hy hxy
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hs x hx) (hs y hy)).2 hxy)
  · intro p hp
    exact (hs p hp).prime.irreducible.squarefree

private lemma rep (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a (Nat.lcm q 4) = 1) (ha4 : a ≡ 3 [ZMOD 4]) :
    ∃ a' : ℕ, (a' : ℤ) ≡ a [ZMOD (Nat.lcm q 16 : ℕ)] ∧ Int.gcd a (Nat.lcm q 16 : ℕ) = 1 ∧
      Nat.Coprime a' (Nat.lcm q 16) := by
  set Q := Nat.lcm q 16 with hQ
  have hQpos : 0 < Q := Nat.lcm_pos hq (by norm_num)
  have ha_odd : ¬ (2 : ℤ) ∣ a := by
    intro h
    have h1 : (4 : ℤ) ∣ a - 3 := (Int.ModEq.dvd ha4.symm)
    have h2 : (2 : ℤ) ∣ a - 3 := dvd_trans (by norm_num) h1
    have h3 : (2 : ℤ) ∣ 3 := by
      have := dvd_sub h h2
      simpa using this
    omega
  have haQ : Nat.Coprime a.natAbs Q := by
    have hq' : Nat.Coprime a.natAbs q := by
      have h1 : Nat.Coprime a.natAbs (Nat.lcm q 4) := ha
      exact Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_left _ _) h1
    have h2 : Nat.Coprime a.natAbs 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h; apply ha_odd; exact Int.natCast_dvd.2 h
    have h8 : Nat.Coprime a.natAbs 16 := by
      have : Nat.Coprime a.natAbs (2 ^ 4) := Nat.Coprime.pow_right 4 h2
      simpa using this
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul q 16) (Nat.Coprime.mul_right hq' h8)
  have haQ' : Int.gcd a (Q : ℤ) = 1 := haQ
  set a' : ℕ := (a % (Q : ℤ)).toNat with ha'
  have ha'eq : (a' : ℤ) = a % (Q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hQpos.ne'))
  refine ⟨a', by rw [ha'eq]; exact Int.mod_modEq a Q, haQ', ?_⟩
  have h1 : Int.gcd (a' : ℤ) (Q : ℤ) = 1 := by
    rw [ha'eq, Int.gcd_emod]; exact haQ'
  simpa [Int.gcd_natCast_natCast] using h1

private lemma half_mod (c x p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hc : c % 2 = 1)
    (h : c ≡ 2 * x + 1 [MOD p]) : (c - 1) / 2 ≡ x [MOD p] := by
  have h1 : 2 * ((c - 1) / 2) + 1 = c := by omega
  have h2 : 2 * ((c - 1) / 2) + 1 ≡ 2 * x + 1 [MOD p] := by rw [h1]; exact h
  have h3 : 2 * ((c - 1) / 2) ≡ 2 * x [MOD p] := Nat.ModEq.add_right_cancel' 1 h2
  have hcop : Nat.gcd p 2 = 1 := by
    have := (Nat.coprime_primes hp Nat.prime_two).2 hp2
    exact this
  exact Nat.ModEq.cancel_left_of_coprime hcop h3

private lemma exists_r (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hex : ∀ (ε : ℤ), (ε = 1 ∨ ε = -1) → ∃ x : ℕ, ¬ ℓ ∣ x ∧ ¬ ℓ ∣ 2 * x + 1 ∧ jacobiSym (x : ℤ) ℓ = ε) :
    ∃ r : ℕ, ¬ r ≡ 0 [MOD ℓ] ∧ ¬ r ≡ 1 [MOD ℓ] ∧ jacobiSym (r : ℤ) ℓ = ε := by
  have hodd : Odd ℓ := hℓ.odd_of_ne_two (by omega)
  rcases hε with rfl | rfl
  · refine ⟨4, ?_, ?_, ?_⟩
    · intro h
      have := (Nat.modEq_zero_iff_dvd).1 h
      have := Nat.le_of_dvd (by norm_num) this; omega
    · intro h
      have := (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 4)).1 h.symm
      have := Nat.le_of_dvd (by norm_num) this; omega
    · have := jacobiSym.at_four hodd
      exact_mod_cast this
  · obtain ⟨x, hx0, -, hx⟩ := hex (-1) (Or.inr rfl)
    refine ⟨x, fun h => hx0 ((Nat.modEq_zero_iff_dvd).1 h), fun h => ?_, hx⟩
    have h' : (x : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD ℓ] := (Int.natCast_modEq_iff).2 h
    have := jacobiSym.mod_left' (b := ℓ) h'
    rw [hx] at this
    simp at this




private lemma crt_system (Q : ℕ) (hQ : 0 < Q) (a : ℕ) (B : Finset ℕ) (hB : ∀ ℓ ∈ B, ℓ.Prime ∧ ¬ ℓ ∣ Q)
    (r : ℕ → ℕ) : ∃ c : ℕ, c ≡ a [MOD Q] ∧ ∀ ℓ ∈ B, c ≡ r ℓ [MOD ℓ] := by
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset r id B (fun ℓ hℓ => (hB ℓ hℓ).1.ne_zero)
    (by
      intro x hx y hy hxy
      exact (Nat.coprime_primes (hB x hx).1 (hB y hy).1).2 hxy)
  have hcop : Nat.Coprime Q (∏ ℓ ∈ B, ℓ) := by
    apply Nat.Coprime.prod_right
    intro ℓ hℓ
    exact ((Nat.Prime.coprime_iff_not_dvd (hB ℓ hℓ).1).2 (hB ℓ hℓ).2).symm
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop a k
  refine ⟨x, hx1, fun ℓ hℓ => ?_⟩
  have h1 : x ≡ k [MOD ℓ] := Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem _ hℓ) hx2
  exact h1.trans (hk ℓ hℓ)

/-- A natural number congruent modulo every prime of a squarefree `m` is congruent modulo `m`. -/
private lemma modEq_of_primes (m : ℕ) (hm : Squarefree m) (c c' : ℕ)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → c ≡ c' [MOD ℓ]) : (c : ℤ) ≡ (c' : ℤ) [ZMOD m] := by
  have hd : (m : ℤ) ∣ (c' : ℤ) - c := by
    have h1 : m ∣ ((c' : ℤ) - c).natAbs := by
      rw [← Nat.prod_primeFactors_of_squarefree hm]
      apply Finset.prod_primes_dvd
      · intro ℓ hℓ; exact (Nat.prime_of_mem_primeFactors hℓ).prime
      · intro ℓ hℓ
        have hℓp := Nat.prime_of_mem_primeFactors hℓ
        have hℓm := Nat.dvd_of_mem_primeFactors hℓ
        have := (Int.natCast_modEq_iff (a := c) (b := c') (n := ℓ)).2 (h ℓ hℓp hℓm)
        exact Int.natCast_dvd.1 (by simpa using (Int.modEq_iff_dvd.1 this))
    exact Int.natCast_dvd.2 h1
  exact Int.modEq_iff_dvd.2 hd




private theorem classlemma (q g : ℕ) (hq : 0 < q) (hg : 0 < g) (hgsq : Squarefree g)
    (S : Finset ℕ) (hSne : S.Nonempty) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ q ∧ ¬ p ∣ g)
    (L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ q ∧ ¬ ℓ ∣ g ∧ ∀ p ∈ S, ℓ ≠ p)
    (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime ∧ ∀ p ∈ S, ℓ ≠ p)
    (a : ℤ) (ha : Int.gcd a (Nat.lcm q 4) = 1) (ha4 : a ≡ 3 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a - 1) :
    ∃ W c : ℕ, 0 < W ∧ (8 * ((g * ∏ p ∈ S, p : ℕ) : ℤ) ∣ (W : ℤ)) ∧ q ∣ W ∧ Nat.Coprime c W ∧
      c % 4 = 3 ∧ Nat.Coprime ((c - 1) / 2) (W / 2) ∧
      jacobiSym ((g * ∏ p ∈ S, p : ℕ) : ℤ) ((c - 1) / 2) = 1 ∧ (c : ℤ) ≡ a [ZMOD q] ∧
      (∀ ℓ ∈ L, ℓ ∣ W ∧ jacobiSym (c : ℤ) ℓ = jacobiSym ((g * ∏ p ∈ S, p : ℕ) : ℤ) ℓ) ∧
      (∀ ℓ ∈ T, ℓ ∣ W) := by
  obtain ⟨p₁, hp₁⟩ := hSne
  have hS1 := hS p₁ hp₁
  set S' := S.erase p₁ with hS'
  set v' : ℕ := g * ∏ p ∈ S', p with hv'
  set v : ℕ := g * ∏ p ∈ S, p with hvdef
  have hv : v = p₁ * v' := by
    rw [hvdef, hv', ← Finset.mul_prod_erase S (fun p => p) hp₁]; ring
  have hg0 : 0 < g := hg
  have hS'p : ∀ p ∈ S', p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ q ∧ ¬ p ∣ g :=
    fun p hp => hS p (Finset.mem_of_mem_erase hp)
  have hprodS' : 0 < ∏ p ∈ S', p := Finset.prod_pos (fun p hp => (hS'p p hp).1.pos)
  have hv'pos : 0 < v' := Nat.mul_pos hg0 hprodS'
  have hodd5 : ∀ p : ℕ, p.Prime → 5 ≤ p → Odd p := fun p hp h5 => hp.odd_of_ne_two (by omega)
  have hprodSodd : Odd (∏ p ∈ S', p) :=
    Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun p hp => hodd5 p (hS'p p hp).1 (hS'p p hp).2.1)
  have hp₁odd : Odd p₁ := hodd5 p₁ hS1.1 hS1.2.1
  have hv'sq : Squarefree v' := by
    rw [hv', Nat.squarefree_mul_iff]
    refine ⟨?_, hgsq, squarefree_prod_primes S' (fun p hp => (hS'p p hp).1)⟩
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((hS'p p hp).1.coprime_iff_not_dvd.2 (hS'p p hp).2.2.2).symm
  set Q := Nat.lcm q 16 with hQ
  have hQpos : 0 < Q := Nat.lcm_pos hq (by norm_num)
  have h8Q : 16 ∣ Q := Nat.dvd_lcm_right _ _
  have hqQ : q ∣ Q := Nat.dvd_lcm_left _ _
  have hQprime : ∀ k : ℕ, k.Prime → k ∣ Q → k = 2 ∨ k ∣ q := by
    intro k hk hkQ
    have hk' : k ∣ q * 16 := hkQ.trans (Nat.lcm_dvd_mul q 16)
    rcases (Nat.Prime.dvd_mul hk).1 hk' with h | h
    · exact Or.inr h
    · left
      exact (Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).1
        (hk.dvd_of_dvd_pow (show k ∣ 2 ^ 4 by simpa using h))
  obtain ⟨a', ha'mod, haQ, ha'cop⟩ := rep q hq a ha ha4
  set B₀ : Finset ℕ := ((v'.primeFactors ∪ L) ∪ T).filter (fun ℓ => ¬ ℓ ∣ Q) with hB₀
  have hv'pf : ∀ ℓ ∈ v'.primeFactors, ℓ.Prime ∧ ℓ ≠ p₁ := by
    intro ℓ hℓ
    have hp := Nat.prime_of_mem_primeFactors hℓ
    refine ⟨hp, ?_⟩
    rintro rfl
    have hd := Nat.dvd_of_mem_primeFactors hℓ
    rcases (Nat.Prime.dvd_mul hp).1 hd with hg | hprod
    · exact hS1.2.2.2 hg
    · obtain ⟨p, hpS', hdp⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 hprod
      have := (Nat.prime_dvd_prime_iff_eq hp (hS'p p hpS').1).1 hdp
      subst this
      exact (Finset.notMem_erase _ _) hpS'
  have hB₀p : ∀ ℓ ∈ B₀, ℓ.Prime ∧ ¬ ℓ ∣ Q ∧ ℓ ≠ p₁ := by
    intro ℓ hℓ
    rw [hB₀, Finset.mem_filter] at hℓ
    obtain ⟨hmem, hQℓ⟩ := hℓ
    simp only [Finset.mem_union] at hmem
    rcases hmem with (h | h) | h
    · exact ⟨(hv'pf ℓ h).1, hQℓ, (hv'pf ℓ h).2⟩
    · exact ⟨(hL ℓ h).1, hQℓ, fun e => (hL ℓ h).2.2.2.2 p₁ hp₁ e⟩
    · exact ⟨(hT ℓ h).1, hQℓ, fun e => (hT ℓ h).2 p₁ hp₁ e⟩
  have hp₁Q : ¬ p₁ ∣ Q := by
    intro h
    rcases hQprime p₁ hS1.1 h with h2 | h2
    · have := hS1.2.1; omega
    · exact hS1.2.2.1 h2
  have hp₁B₀ : p₁ ∉ B₀ := fun h => (hB₀p p₁ h).2.2 rfl
  set B : Finset ℕ := insert p₁ B₀ with hB
  have hBp : ∀ ℓ ∈ B, ℓ.Prime ∧ ¬ ℓ ∣ Q := by
    intro ℓ hℓ
    rcases Finset.mem_insert.1 hℓ with rfl | h
    · exact ⟨hS1.1, hp₁Q⟩
    · exact ⟨(hB₀p ℓ h).1, (hB₀p ℓ h).2.1⟩
  have hvL : ∀ ℓ ∈ L, ¬ ℓ ∣ v := by
    intro ℓ hℓ hd
    obtain ⟨hℓp, hℓ5, hℓq, hℓg, hℓS⟩ := hL ℓ hℓ
    rw [hvdef] at hd
    rcases (Nat.Prime.dvd_mul hℓp).1 hd with h | h
    · exact hℓg h
    · obtain ⟨p, hpS, hdp⟩ := (Prime.dvd_finset_prod_iff hℓp.prime _).1 h
      exact hℓS p hpS ((Nat.prime_dvd_prime_iff_eq hℓp (hS p hpS).1).1 hdp)
  have hJv : ∀ ℓ ∈ L, jacobiSym (v : ℤ) ℓ = 1 ∨ jacobiSym (v : ℤ) ℓ = -1 := by
    intro ℓ hℓ
    apply jacobiSym.eq_one_or_neg_one
    have : Nat.Coprime v ℓ := ((Nat.Prime.coprime_iff_not_dvd (hL ℓ hℓ).1).2 (hvL ℓ hℓ)).symm
    simpa [Int.gcd_natCast_natCast] using this
  have hexr : ∀ ℓ ∈ L, ∃ r : ℕ, ¬ r ≡ 0 [MOD ℓ] ∧ ¬ r ≡ 1 [MOD ℓ] ∧
      jacobiSym (r : ℤ) ℓ = jacobiSym (v : ℤ) ℓ := by
    intro ℓ hℓ
    exact exists_r ℓ (hL ℓ hℓ).1 (hL ℓ hℓ).2.1 _ (hJv ℓ hℓ)
      (fun ε hε => exists_x ℓ (hL ℓ hℓ).1 (hL ℓ hℓ).2.1 ε hε)
  choose! rL hrL using hexr
  set r₀ : ℕ → ℕ := fun ℓ => if ℓ ∈ L then rL ℓ else 2 with hr₀
  have hr₀v : ∀ ℓ ∈ B₀, ¬ r₀ ℓ ≡ 0 [MOD ℓ] ∧ ¬ r₀ ℓ ≡ 1 [MOD ℓ] := by
    intro ℓ hℓ
    by_cases hℓL : ℓ ∈ L
    · simp only [hr₀, if_pos hℓL]; exact ⟨(hrL ℓ hℓL).1, (hrL ℓ hℓL).2.1⟩
    · simp only [hr₀, if_neg hℓL]
      have hp := (hB₀p ℓ hℓ).1
      have hne2 : ℓ ≠ 2 := by
        rintro rfl; exact (hB₀p 2 hℓ).2.1 (dvd_trans (by norm_num) h8Q)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := (Nat.modEq_zero_iff_dvd).1 h
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h1
        exact hne2 this
      · have h1 := (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 2)).1 h.symm
        have : ℓ ∣ 1 := by simpa using h1
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  set W : ℕ := Q * ∏ ℓ ∈ B, ℓ with hW
  have hWpos : 0 < W := Nat.mul_pos hQpos (Finset.prod_pos (fun ℓ hℓ => (hBp ℓ hℓ).1.pos))
  have hQW : Q ∣ W := by rw [hW]; exact dvd_mul_right _ _
  have hBW : ∀ ℓ ∈ B, ℓ ∣ W := fun ℓ hℓ => by
    rw [hW]; exact (Finset.dvd_prod_of_mem (fun x : ℕ => x) hℓ).trans (dvd_mul_left _ _)
  have hp₁v' : ¬ p₁ ∣ v' := fun h => (hv'pf p₁ (Nat.mem_primeFactors.2 ⟨hS1.1, h, hv'pos.ne'⟩)).2 rfl
  have hvsq : Squarefree v := by
    rw [hv, Nat.squarefree_mul_iff]
    exact ⟨(Nat.Prime.coprime_iff_not_dvd hS1.1).2 hp₁v', hS1.1.squarefree, hv'sq⟩
  have hvW : v ∣ W := by
    rw [← Nat.prod_primeFactors_of_squarefree hvsq]
    apply Finset.prod_primes_dvd
    · intro ℓ hℓ; exact (Nat.prime_of_mem_primeFactors hℓ).prime
    · intro ℓ hℓ
      have hℓp := Nat.prime_of_mem_primeFactors hℓ
      have hd : ℓ ∣ p₁ * v' := hv ▸ Nat.dvd_of_mem_primeFactors hℓ
      rcases (Nat.Prime.dvd_mul hℓp).1 hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hℓp hS1.1).1 h1
        subst this
        exact hBW _ (Finset.mem_insert_self _ _)
      · by_cases hℓQ : ℓ ∣ Q
        · exact hℓQ.trans hQW
        · apply hBW
          apply Finset.mem_insert_of_mem
          rw [hB₀, Finset.mem_filter]
          exact ⟨by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Nat.mem_primeFactors.2 ⟨hℓp, h2, hv'pos.ne'⟩)), hℓQ⟩
  have h8vW : 8 * v ∣ W := PW2bY5.eight_mul_dvd v W hvsq (h8Q.trans hQW) hvW
  -- the properties of a class c with the prescribed residues
  have hgood : ∀ x₁ : ℕ, ¬ x₁ ≡ 0 [MOD p₁] → ¬ x₁ ≡ 1 [MOD p₁] → ∀ c : ℕ,
      c ≡ a' [MOD Q] → c ≡ x₁ [MOD p₁] → (∀ ℓ ∈ B₀, c ≡ r₀ ℓ [MOD ℓ]) →
      c % 4 = 3 ∧ (c : ℤ) ≡ a [ZMOD Q] ∧ Nat.Coprime c W ∧ Nat.Coprime ((c - 1) / 2) (W / 2) := by
    intro x₁ hx0 hx1 c hc1 hc2 hc3
    have hcaQ : (c : ℤ) ≡ a [ZMOD Q] := ((Int.natCast_modEq_iff).2 hc1).trans ha'mod
    have hc4 : c % 4 = 3 := mod4_c Q (dvd_trans (by norm_num) h8Q) a ha4 c hcaQ
    set r : ℕ → ℕ := fun ℓ => if ℓ = p₁ then x₁ else r₀ ℓ with hr
    have hcB : ∀ ℓ ∈ B, c ≡ r ℓ [MOD ℓ] := by
      intro ℓ hℓ
      rcases Finset.mem_insert.1 hℓ with rfl | h
      · simpa [hr] using hc2
      · have hne : ℓ ≠ p₁ := (hB₀p ℓ h).2.2
        simpa [hr, hne] using hc3 ℓ h
    have hr0 : ∀ ℓ ∈ B, ¬ r ℓ ≡ 0 [MOD ℓ] := by
      intro ℓ hℓ
      rcases Finset.mem_insert.1 hℓ with rfl | h
      · simpa [hr] using hx0
      · have hne : ℓ ≠ p₁ := (hB₀p ℓ h).2.2
        simpa [hr, hne] using (hr₀v ℓ h).1
    have hr1 : ∀ ℓ ∈ B, ¬ r ℓ ≡ 1 [MOD ℓ] := by
      intro ℓ hℓ
      rcases Finset.mem_insert.1 hℓ with rfl | h
      · simpa [hr] using hx1
      · have hne : ℓ ≠ p₁ := (hB₀p ℓ h).2.2
        simpa [hr, hne] using (hr₀v ℓ h).2
    exact ⟨hc4, hcaQ, cop_c Q hQpos B a c r hBp hr0 haQ hcaQ hcB,
      half_cop q Q hQ hq B a c r hBp hr1 ha1 hcaQ hcB hc4⟩
  have hexc : ∀ x₁ : ℕ, ∃ c : ℕ, c ≡ a' [MOD Q] ∧ c ≡ x₁ [MOD p₁] ∧ ∀ ℓ ∈ B₀, c ≡ r₀ ℓ [MOD ℓ] := by
    intro x₁
    obtain ⟨c, hc1, hc2⟩ := crt_system Q hQpos a' B hBp (fun ℓ => if ℓ = p₁ then x₁ else r₀ ℓ)
    refine ⟨c, hc1, ?_, fun ℓ hℓ => ?_⟩
    · have := hc2 p₁ (Finset.mem_insert_self _ _); simpa using this
    · have := hc2 ℓ (Finset.mem_insert_of_mem hℓ)
      have hne : ℓ ≠ p₁ := (hB₀p ℓ hℓ).2.2
      simpa [hne] using this
  have hp₁2 : p₁ ≠ 2 := by have := hS1.2.1; omega
  have hvW2 : v ∣ W / 2 := by
    have h2 : 2 * (4 * v) ∣ W := by
      have : 2 * (4 * v) = 8 * v := by ring
      rw [this]; exact h8vW
    exact (dvd_mul_left v 4).trans (Nat.dvd_div_of_mul_dvd h2)
  -- the auxiliary class c₀ (residue 3 at p₁)
  have h3a : ¬ (3 : ℕ) ≡ 0 [MOD p₁] := by
    intro h
    have h1 := Nat.le_of_dvd (by norm_num) ((Nat.modEq_zero_iff_dvd).1 h)
    have := hS1.2.1; omega
  have h3b : ¬ (3 : ℕ) ≡ 1 [MOD p₁] := by
    intro h
    have h1 := (Nat.modEq_iff_dvd' (by norm_num : 1 ≤ 3)).1 h.symm
    have h2 := Nat.le_of_dvd (by norm_num) h1
    have := hS1.2.1; omega
  obtain ⟨c₀, hc₀1, hc₀2, hc₀3⟩ := hexc 3
  obtain ⟨hc₀4, hc₀a, hc₀cop, hc₀half⟩ := hgood 3 h3a h3b c₀ hc₀1 hc₀2 hc₀3
  set n₀ : ℕ := (c₀ - 1) / 2 with hn₀
  have hn₀odd : Odd n₀ := Nat.odd_iff.2 (by omega)
  have hn₀p₁ : n₀ ≡ 1 [MOD p₁] := half_mod c₀ 1 p₁ hS1.1 hp₁2 (by omega) (by simpa using hc₀2)
  have hJn₀ : jacobiSym (n₀ : ℤ) p₁ = 1 := by
    have h' : (n₀ : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD p₁] := (Int.natCast_modEq_iff).2 hn₀p₁
    have := jacobiSym.mod_left' (b := p₁) h'
    rw [this]; simp
  have hcopvn₀ : Nat.Coprime v n₀ :=
    (Nat.Coprime.coprime_dvd_right hvW2 hc₀half).symm
  have hεcases : jacobiSym (v : ℤ) n₀ = 1 ∨ jacobiSym (v : ℤ) n₀ = -1 := by
    apply jacobiSym.eq_one_or_neg_one
    simpa [Int.gcd_natCast_natCast] using hcopvn₀
  obtain ⟨x, hx0, hx1, hxJ⟩ := exists_x p₁ hS1.1 hS1.2.1 _ hεcases
  have hc1a : ¬ (2 * x + 1) ≡ 0 [MOD p₁] := fun h => hx1 ((Nat.modEq_zero_iff_dvd).1 h)
  have hc1b : ¬ (2 * x + 1) ≡ 1 [MOD p₁] := by
    intro h
    have h1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2 * x + 1)).1 h.symm
    have h2 : p₁ ∣ 2 * x := by simpa using h1
    rcases (Nat.Prime.dvd_mul hS1.1).1 h2 with h3 | h3
    · exact hp₁2 ((Nat.prime_dvd_prime_iff_eq hS1.1 Nat.prime_two).1 h3)
    · exact hx0 h3
  obtain ⟨c, hc1, hc2, hc3⟩ := hexc (2 * x + 1)
  obtain ⟨hc4, hca, hccop, hchalf⟩ := hgood (2 * x + 1) hc1a hc1b c hc1 hc2 hc3
  set n : ℕ := (c - 1) / 2 with hn
  have hnodd : Odd n := Nat.odd_iff.2 (by omega)
  have hnx : n ≡ x [MOD p₁] := half_mod c x p₁ hS1.1 hp₁2 (by omega) hc2
  have hcc₀ : (c : ℤ) ≡ (c₀ : ℤ) [ZMOD v'] := by
    apply modEq_of_primes v' hv'sq c c₀
    intro ℓ hℓ hℓd
    by_cases hℓQ : ℓ ∣ Q
    · have h : c ≡ c₀ [MOD Q] := hc1.trans hc₀1.symm
      exact Nat.ModEq.of_dvd hℓQ h
    · have hℓB₀ : ℓ ∈ B₀ := by
        rw [hB₀, Finset.mem_filter]
        exact ⟨by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Nat.mem_primeFactors.2 ⟨hℓ, hℓd, hv'pos.ne'⟩)), hℓQ⟩
      exact (hc3 ℓ hℓB₀).trans (hc₀3 ℓ hℓB₀).symm
  have hcQ₀ : c ≡ c₀ [MOD Q] := hc1.trans hc₀1.symm
  have h16c : (16 : ℤ) ∣ (c₀ : ℤ) - c := by
    have h1 : c ≡ c₀ [MOD 16] := Nat.ModEq.of_dvd h8Q hcQ₀
    have h2 := Int.modEq_iff_dvd.1 ((Int.natCast_modEq_iff).2 h1)
    simpa using h2
  have hv'c : (v' : ℤ) ∣ (c₀ : ℤ) - c := Int.modEq_iff_dvd.1 hcc₀
  have h8v'c : ((8 * v' : ℕ) : ℤ) ∣ (c₀ : ℤ) - c := PW2bY5.eight_mul_dvd_int v' hv'sq _ h16c hv'c
  have hnn₀ : (n : ℤ) ≡ (n₀ : ℤ) [ZMOD ((4 * v' : ℕ) : ℤ)] := by
    have h2 : (c₀ : ℤ) - c = ((n₀ : ℤ) - n) * 2 := by
      have e1 : (2 * n + 1 : ℕ) = c := by omega
      have e2 : (2 * n₀ + 1 : ℕ) = c₀ := by omega
      have e1' : (c : ℤ) = 2 * n + 1 := by exact_mod_cast e1.symm
      have e2' : (c₀ : ℤ) = 2 * n₀ + 1 := by exact_mod_cast e2.symm
      rw [e1', e2']; ring
    rw [h2] at h8v'c
    have e8 : ((8 * v' : ℕ) : ℤ) = ((4 * v' : ℕ) : ℤ) * 2 := by push_cast; ring
    rw [e8] at h8v'c
    exact Int.modEq_iff_dvd.2 ((mul_dvd_mul_iff_right (by norm_num : (2 : ℤ) ≠ 0)).1 h8v'c)
  have hflip := flip' p₁ v' n n₀ hS1.1 hp₁2 hv'pos.ne' hnodd hn₀odd hnn₀ hJn₀
  rw [← hv] at hflip
  have hJnx : jacobiSym (n : ℤ) p₁ = jacobiSym (v : ℤ) n₀ := by
    rw [← hxJ]
    exact jacobiSym.mod_left' ((Int.natCast_modEq_iff).2 hnx)
  have hJvn : jacobiSym (v : ℤ) n = 1 := by
    rw [hflip, hJnx]
    rcases hεcases with h | h <;> rw [h] <;> norm_num
  have hTW : ∀ ℓ ∈ T, ℓ ∣ W := by
    intro ℓ hℓ
    by_cases hℓQ : ℓ ∣ Q
    · exact hℓQ.trans hQW
    · refine hBW ℓ (Finset.mem_insert_of_mem ?_)
      rw [hB₀, Finset.mem_filter]
      exact ⟨by simp only [Finset.mem_union]; exact Or.inr hℓ, hℓQ⟩
  refine ⟨W, c, hWpos, by exact_mod_cast h8vW, hqQ.trans hQW, hccop, hc4, hchalf, hJvn,
    Int.ModEq.of_dvd (by exact_mod_cast hqQ) hca, fun ℓ hℓ => ?_, hTW⟩
  have hℓp := hL ℓ hℓ
  have hℓQ : ¬ ℓ ∣ Q := by
    intro h
    rcases hQprime ℓ hℓp.1 h with h2 | h2
    · have := hℓp.2.1; omega
    · exact hℓp.2.2.1 h2
  have hℓB₀ : ℓ ∈ B₀ := by
    rw [hB₀, Finset.mem_filter]
    exact ⟨by simp only [Finset.mem_union]; exact Or.inl (Or.inr hℓ), hℓQ⟩
  refine ⟨hBW ℓ (Finset.mem_insert_of_mem hℓB₀), ?_⟩
  have h1 : c ≡ rL ℓ [MOD ℓ] := by
    have := hc3 ℓ hℓB₀
    simpa [hr₀, hℓ] using this
  have h2 := jacobiSym.mod_left' (b := ℓ) ((Int.natCast_modEq_iff).2 h1)
  rw [h2]
  exact (hrL ℓ hℓ).2.2


end PW2bY5

theorem _root_.PW.Two.class78 (q g : ℕ) (hq : 0 < q) (hg : 0 < g) (hgsq : Squarefree g)
    (S : Finset ℕ) (hSne : S.Nonempty) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ q ∧ ¬ p ∣ g)
    (L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ q ∧ ¬ ℓ ∣ g ∧ ∀ p ∈ S, ℓ ≠ p)
    (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime ∧ ∀ p ∈ S, ℓ ≠ p)
    (a : ℤ) (ha : Int.gcd a (Nat.lcm q 4) = 1) (ha4 : a ≡ 3 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a - 1) :
    ∃ W c : ℕ, 0 < W ∧ (8 * ((g * ∏ p ∈ S, p : ℕ) : ℤ) ∣ (W : ℤ)) ∧ q ∣ W ∧ Nat.Coprime c W ∧
      c % 4 = 3 ∧ Nat.Coprime ((c - 1) / 2) (W / 2) ∧
      jacobiSym ((g * ∏ p ∈ S, p : ℕ) : ℤ) ((c - 1) / 2) = 1 ∧ (c : ℤ) ≡ a [ZMOD q] ∧
      (∀ ℓ ∈ L, ℓ ∣ W ∧ jacobiSym (c : ℤ) ℓ = jacobiSym ((g * ∏ p ∈ S, p : ℕ) : ℤ) ℓ) ∧
      (∀ ℓ ∈ T, ℓ ∣ W) :=
  PW2bY5.classlemma q g hq hg hgsq S hSne hS L hL T hT a ha ha4 ha1




namespace PW2bY6


private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro x hx y hy hxy
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hs x hx) (hs y hy)).2 hxy)
  · intro p hp
    exact (hs p hp).prime.irreducible.squarefree

private lemma carm_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ArithmeticFunction.carmichael p = p - 1 := by
  have := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp hp2
  simpa [Nat.totient_prime hp] using this

open LarsenShiftedCarmichael in
private lemma carLam_eq (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) :
    carLam (∏ p ∈ T, p) = T.lcm (fun p => p - 1) := by
  have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hT p hp).1.pos)
  haveI : NeZero (∏ p ∈ T, p) := ⟨hpos.ne'⟩
  unfold carLam
  rw [← ArithmeticFunction.carmichael_eq_exponent' (∏ p ∈ T, p)]
  rw [ArithmeticFunction.carmichael_finsetProd (s := T) (f := fun p => p)]
  · apply Finset.lcm_congr rfl
    intro p hp
    exact carm_prime p (hT p hp).1 (hT p hp).2
  · intro x hx y hy hxy
    exact (Nat.coprime_primes (hT x hx).1 (hT y hy).1).2 hxy



open LarsenShiftedCarmichael in
private theorem verify (q g : ℕ) (hq : 0 < q) (hg0 : 0 < g) (a : ℤ) (ha : Int.gcd a q = 1)
    (S : Finset ℕ) (hSne : S.Nonempty) (pk : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ g < p ∧ p < pk)
    (hpk : pk.Prime ∧ pk % 4 = 3 ∧ g < pk)
    (hcopS : ∀ p ∈ S, Nat.Coprime ((p - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hcopk : Nat.Coprime ((pk - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hmod : ((pk * ∏ p ∈ S, p : ℕ) : ℤ) ≡ a [ZMOD q])
    (hsq : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ ∏ p ∈ insert pk S, (p - 1) / 2 →
      jacobiSym ((g * (pk * ∏ p ∈ S, p) : ℕ) : ℤ) ℓ = 1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
      Odd (carLam P / 2) ∧ Nat.Coprime (carLam P / 2) q ∧ Nat.Coprime (carLam P / 2) (g * P) ∧
      (a : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((g * P : ℕ) : ZMod (carLam P / 2))) ∧
      P.primeFactors = insert pk S := by
  have hpkS : pk ∉ S := fun h => by have := (hS pk h).2.2.2; omega
  set T := insert pk S with hT
  have hTp : ∀ p ∈ T, p.Prime ∧ p % 4 = 3 ∧ g < p := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | h
    · exact hpk
    · exact ⟨(hS p h).1, (hS p h).2.1, (hS p h).2.2.1⟩
  have hT2 : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hTp p hp).1, by have := (hTp p hp).2.1; omega⟩
  set P : ℕ := pk * ∏ p ∈ S, p with hP
  have hPT : P = ∏ p ∈ T, p := by rw [hT, Finset.prod_insert hpkS]
  have hPpf : P.primeFactors = T := by
    rw [hPT]; exact Nat.primeFactors_prod (fun p hp => (hTp p hp).1)
  have hPpos : 0 < P := by
    rw [hPT]; exact Finset.prod_pos (fun p hp => (hTp p hp).1.pos)
  have hPodd : Odd P := by
    rw [hPT]
    exact Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun p hp => Nat.odd_iff.2 (by have := (hTp p hp).2.1; omega))
  have hcardT : 2 ≤ T.card := by
    rw [hT, Finset.card_insert_of_notMem hpkS]
    have := hSne.card_pos; omega
  -- the Carmichael function
  have hlam : carLam P = T.lcm (fun p => p - 1) := by rw [hPT]; exact carLam_eq T hT2
  set ML : ℕ := ∏ p ∈ T, (p - 1) / 2 with hML
  have hMLodd : Odd ML :=
    Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun p hp => Nat.odd_iff.2 (by have := (hTp p hp).2.1; omega))
  have hlamdvd : carLam P ∣ 2 * ML := by
    rw [hlam]
    apply Finset.lcm_dvd
    intro p hp
    have h2 : p - 1 = 2 * ((p - 1) / 2) := by have := (hTp p hp).2.1; omega
    rw [h2]
    exact Nat.mul_dvd_mul_left 2 (Finset.dvd_prod_of_mem (fun p => (p - 1) / 2) hp)
  have hlameven : 2 ∣ carLam P := by
    obtain ⟨p, hp⟩ : T.Nonempty := ⟨pk, Finset.mem_insert_self _ _⟩
    rw [hlam]
    have h2 : 2 ∣ p - 1 := by have := (hTp p hp).2.1; omega
    exact h2.trans (Finset.dvd_lcm (f := fun p => p - 1) hp)
  obtain ⟨L', hL'⟩ := hlameven
  have hL'dvd : L' ∣ ML := by
    rw [hL'] at hlamdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hlamdvd
  have hdiv2 : carLam P / 2 = L' := by rw [hL']; omega
  have hL'odd : Odd L' := Odd.of_dvd_nat hMLodd hL'dvd
  -- coprimality of the M_p
  have hcopT : ∀ p ∈ T, Nat.Coprime ((p - 1) / 2) q ∧ Nat.Coprime ((p - 1) / 2) (g * P) := by
    intro p hp
    have hc : Nat.Coprime ((p - 1) / 2) (q * g * ∏ p' ∈ S, p') := by
      rcases Finset.mem_insert.1 hp with rfl | h
      · exact hcopk
      · exact hcopS p h
    have hcq : Nat.Coprime ((p - 1) / 2) q :=
      Nat.Coprime.coprime_dvd_right (by
        exact (dvd_mul_right q g).trans (dvd_mul_right _ _)) hc
    have hcg : Nat.Coprime ((p - 1) / 2) g :=
      Nat.Coprime.coprime_dvd_right (by
        exact (dvd_mul_left g q).trans (dvd_mul_right _ _)) hc
    have hcS : Nat.Coprime ((p - 1) / 2) (∏ p' ∈ S, p') :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hc
    have hcpk : Nat.Coprime ((p - 1) / 2) pk := by
      have hlt : (p - 1) / 2 < pk := by
        have hpp : p ≤ pk := by
          rcases Finset.mem_insert.1 hp with rfl | h
          · exact le_rfl
          · exact (hS p h).2.2.2.le
        omega
      have hpos : 0 < (p - 1) / 2 := by have := (hTp p hp).1.two_le; have := (hTp p hp).2.1; omega
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpk.1]
      intro hd
      have := Nat.le_of_dvd hpos hd
      omega
    refine ⟨hcq, ?_⟩
    rw [hP]
    exact Nat.Coprime.mul_right hcg (Nat.Coprime.mul_right hcpk hcS)
  have hMLq : Nat.Coprime ML q := Nat.Coprime.prod_left (fun p hp => (hcopT p hp).1)
  have hMLgP : Nat.Coprime ML (g * P) := Nat.Coprime.prod_left (fun p hp => (hcopT p hp).2)
  refine ⟨P, ?_, hPodd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPT]; exact squarefree_prod_primes T (fun p hp => (hTp p hp).1)
  · rw [hPpf]; exact hcardT
  · intro p hp
    rw [hPpf] at hp
    refine ⟨(hTp p hp).2.1, fun hd => ?_⟩
    have := Nat.le_of_dvd hg0 hd
    have := (hTp p hp).2.2
    omega
  · rw [hdiv2]; exact hL'odd
  · rw [hdiv2]; exact Nat.Coprime.coprime_dvd_left hL'dvd hMLq
  · rw [hdiv2]; exact Nat.Coprime.coprime_dvd_left hL'dvd hMLgP
  · -- a⁻¹ P = 1
    have hPa : (P : ZMod q) = (a : ZMod q) := by
      have := (ZMod.intCast_eq_intCast_iff _ _ _).2 hmod
      simpa using this
    rw [hPa]
    have hunit : IsUnit (a : ZMod q) := by
      have hc : IsCoprime a (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 ha
      obtain ⟨u, w, huw⟩ := hc
      refine isUnit_iff_exists_inv.2 ⟨(u : ZMod q), ?_⟩
      have h1 : ((u * a + w * q : ℤ) : ZMod q) = 1 := by rw [huw]; simp
      push_cast at h1
      rw [ZMod.natCast_self, mul_zero, add_zero] at h1
      rw [mul_comm]; exact h1
    exact ZMod.inv_mul_of_unit _ hunit
  · rw [hdiv2]
    have hu : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ L' → jacobiSym ((g * P : ℕ) : ℤ) ℓ = 1 := by
      intro ℓ hℓ hd
      exact hsq ℓ hℓ (hd.trans hL'dvd)
    have := LarsenShiftedCarmichael.p246y_sqmod L' hL'odd ((g * P : ℕ) : ℤ) hu
    simpa using this
  · exact hPpf


end PW2bY6

open LarsenShiftedCarmichael in
theorem _root_.PW.Two.verify78 (q g : ℕ) (hq : 0 < q) (hg0 : 0 < g) (a : ℤ) (ha : Int.gcd a q = 1)
    (S : Finset ℕ) (hSne : S.Nonempty) (pk : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ g < p ∧ p < pk)
    (hpk : pk.Prime ∧ pk % 4 = 3 ∧ g < pk)
    (hcopS : ∀ p ∈ S, Nat.Coprime ((p - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hcopk : Nat.Coprime ((pk - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hmod : ((pk * ∏ p ∈ S, p : ℕ) : ℤ) ≡ a [ZMOD q])
    (hsq : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ ∏ p ∈ insert pk S, (p - 1) / 2 →
      jacobiSym ((g * (pk * ∏ p ∈ S, p) : ℕ) : ℤ) ℓ = 1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
      Odd (carLam P / 2) ∧ Nat.Coprime (carLam P / 2) q ∧ Nat.Coprime (carLam P / 2) (g * P) ∧
      (a : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((g * P : ℕ) : ZMod (carLam P / 2))) ∧
      P.primeFactors = insert pk S :=
  PW2bY6.verify q g hq hg0 a ha S hSne pk hS hpk hcopS hcopk hmod hsq
