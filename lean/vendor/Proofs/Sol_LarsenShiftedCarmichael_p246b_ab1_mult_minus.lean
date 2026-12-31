/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246b_ab1_mult_minus`, Prove2Me theorem 7e25c9be-c2a7-550d-91e6-554d69bc563b
  https://prove2.me/theorems/7e25c9be-c2a7-550d-91e6-554d69bc563b
Submission ca796900-1f23-4d40-8762-c83664127f64 by vincentmele,
  submitted 2026-12-31 02:53 UTC, accepted 2026-12-31 02:54 UTC.
Statement by vincentmele, published 2026-12-31 02:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 02:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_mult_minus`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Theorems.Thm_LarsenShiftedCarmichael_lemma_lc_residues
import Theorems.Thm_LarsenShiftedCarmichael_p246a_lc_prime
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_cls_minus
import Theorems.Thm_LarsenShiftedCarmichael_p246j_lastprime_minus
import Theorems.Thm_LarsenShiftedCarmichael_p246y_sqmod

namespace P262AB1M
open LarsenShiftedCarmichael

private lemma lam_dvd_iff (M L : ℕ) :
    lambdaA (-1) M ∣ L ↔ (M = 1 → 2 ∣ L) ∧ ∀ p ∈ M.primeFactors, p + 1 ∣ L := by
  unfold lambdaA
  by_cases hM : M = 1
  · subst hM; simp
  · simp only [if_neg hM, Finset.lcm_dvd_iff]
    constructor
    · intro h
      refine ⟨fun h1 => absurd h1 hM, fun p hp => ?_⟩
      have := h p hp
      have e : (((p : ℤ) - (-1)).natAbs) = p + 1 := by omega
      rwa [e] at this
    · rintro ⟨-, h⟩ p hp
      have e : (((p : ℤ) - (-1)).natAbs) = p + 1 := by omega
      rw [e]; exact h p hp

private lemma lam_even {n : ℕ} (hn : Odd n) : 2 ∣ lambdaA (-1) n := by
  by_cases h1 : n = 1
  · subst h1; simp [lambdaA]
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, by rintro rfl; simp at hn⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : Even n := even_iff_two_dvd.2 hpn
      exact (Nat.not_even_iff_odd.2 hn) this
    have h2 : 2 ∣ p + 1 := by obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2; exact ⟨j + 1, by omega⟩
    exact h2.trans (((lam_dvd_iff n _).1 dvd_rfl).2 p hpf)

private lemma lam_mul {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    lambdaA (-1) (a * b) = Nat.lcm (lambdaA (-1) a) (lambdaA (-1) b) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hab : Odd (a * b) := ha.mul hb
  apply Nat.dvd_antisymm
  · refine (lam_dvd_iff _ _).2 ⟨fun h => ?_, fun p hp => ?_⟩
    · have : a = 1 := Nat.eq_one_of_mul_eq_one_right h
      subst this
      exact (lam_even ha).trans (Nat.dvd_lcm_left _ _)
    · rw [Nat.primeFactors_mul ha0 hb0, Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact (((lam_dvd_iff a _).1 dvd_rfl).2 p hp).trans (Nat.dvd_lcm_left _ _)
      · exact (((lam_dvd_iff b _).1 dvd_rfl).2 p hp).trans (Nat.dvd_lcm_right _ _)
  · apply Nat.lcm_dvd
    · refine (lam_dvd_iff _ _).2 ⟨fun _ => lam_even hab, fun p hp => ?_⟩
      exact ((lam_dvd_iff _ _).1 dvd_rfl).2 p (by
        rw [Nat.primeFactors_mul ha0 hb0]; exact Finset.mem_union_left _ hp)
    · refine (lam_dvd_iff _ _).2 ⟨fun _ => lam_even hab, fun p hp => ?_⟩
      exact ((lam_dvd_iff _ _).1 dvd_rfl).2 p (by
        rw [Nat.primeFactors_mul ha0 hb0]; exact Finset.mem_union_right _ hp)



private lemma lam_prime {p : ℕ} (hp : p.Prime) : lambdaA (-1) p = p + 1 := by
  unfold lambdaA
  rw [if_neg hp.ne_one, Nat.Prime.primeFactors hp, Finset.lcm_singleton]
  simp only [normalize_eq]
  omega


private lemma prime_dvd_q' (q ℓ : ℕ) (hℓ : ℓ.Prime) (hℓQ : ℓ ∣ Nat.lcm q 4) (h2 : ℓ ≠ 2) : ℓ ∣ q := by
  have hpq : ℓ ∣ q * 4 := dvd_trans hℓQ (Nat.lcm_dvd_mul q 4)
  rcases hℓ.dvd_mul.1 hpq with h | h
  · exact h
  · exfalso
    have hp4' : ℓ ∣ 2 ^ 2 := by simpa using h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 (hℓ.dvd_of_dvd_pow hp4'))

/-- Congruent integers have the same gcd with the modulus. -/
private theorem gcd_congr_mod (x y : ℤ) (n : ℕ) (h : x ≡ y [ZMOD n]) : Int.gcd x n = Int.gcd y n := by
  have key : ∀ x y : ℤ, (n : ℤ) ∣ y - x → Int.gcd y n ∣ Int.gcd x n := by
    intro x y hxy
    have hy : ((Int.gcd y n : ℕ) : ℤ) ∣ y := Int.gcd_dvd_left y n
    have hn : ((Int.gcd y n : ℕ) : ℤ) ∣ (n : ℤ) := Int.gcd_dvd_right y n
    have h2 : ((Int.gcd y n : ℕ) : ℤ) ∣ x := by
      have : x = y - (y - x) := by ring
      rw [this]; exact dvd_sub hy (dvd_trans hn hxy)
    have h3 := Int.dvd_coe_gcd h2 hn
    exact_mod_cast h3
  have h1 : (n : ℤ) ∣ y - x := Int.modEq_iff_dvd.1 h
  have h1' : (n : ℤ) ∣ x - y := by
    have := dvd_neg.2 h1
    rwa [neg_sub] at this
  exact Nat.dvd_antisymm (key y x h1') (key x y h1)

private lemma gcd_eps (ε x : ℤ) (n : ℕ) (hε : ε = 1 ∨ ε = -1) : Int.gcd (ε * x) n = Int.gcd x n := by
  rcases hε with rfl | rfl <;> simp

private lemma natAbs_eps (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (v : ℕ) : (ε * (v : ℤ)).natAbs = v := by
  rcases hε with rfl | rfl <;> simp

private lemma coprime_of_dvd_one {a b ℓ : ℕ} (h : Nat.Coprime a b) (ha : ℓ ∣ a) (hb : ℓ ∣ b) : ℓ = 1 := by
  have := Nat.dvd_gcd ha hb
  rw [Nat.Coprime.gcd_eq_one h] at this
  exact Nat.dvd_one.1 this

end P262AB1M

namespace P262AB1M
open LarsenShiftedCarmichael

private theorem main (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a q = 1)
    (h12 : ∃ n : ℤ, n ≡ a [ZMOD q] ∧ n ≡ 1 [ZMOD 12]) (g : ℕ) (hg : 0 < g) (hgodd : Odd g)
    (hgsq : Squarefree g) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 1 ∧ ¬ p ∣ g) ∧
      Odd (lambdaA (-1) P / 2) ∧ Nat.Coprime (lambdaA (-1) P / 2) q ∧
      Nat.Coprime (lambdaA (-1) P / 2) (g * P) ∧
      (a : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧
      IsSquare (((ε * ((g * P : ℕ) : ℤ) : ℤ)) : ZMod (lambdaA (-1) P / 2)) := by
  have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨a₁, a₂, hg1, hg2, ha14, ha24, hno, hprod⟩ := lemma_lc_residues q hq a ha h12
  set Q := Nat.lcm q 4 with hQ
  have hQpos : 0 < Q := Nat.lcm_pos hq (by norm_num)
  have h4Q : 4 ∣ Q := Nat.dvd_lcm_right _ _
  have hqQ : q ∣ Q := Nat.dvd_lcm_left _ _
  obtain ⟨p₁, hp₁, hp₁N, hp₁a, hp₁4, hp₁cop⟩ :=
    p246a_lc_prime q g hq hgodd a₁ hg1 ha14 (fun ℓ hℓ hne => (hno ℓ hℓ hne).1) (q + g + 4)
  have hp₁5 : 5 ≤ p₁ := by omega
  have hp₁q : ¬ p₁ ∣ q := fun h => by have := Nat.le_of_dvd hq h; omega
  have hp₁g : ¬ p₁ ∣ g := fun h => by have := Nat.le_of_dvd hg h; omega
  have hp₁odd : p₁ % 2 = 1 := by omega
  set M₁ := (p₁ + 1) / 2 with hM₁
  have hM₁odd : M₁ % 2 = 1 := by omega
  have hM₁2 : 2 * M₁ = p₁ + 1 := by omega
  have hM₁3 : Nat.Coprime M₁ 3 :=
    Nat.Coprime.coprime_dvd_right (Dvd.intro (q * g * p₁) (by ring)) hp₁cop
  have hM₁q : Nat.Coprime M₁ q :=
    Nat.Coprime.coprime_dvd_right (⟨3 * g * p₁, by ring⟩ : q ∣ 3 * q * g * p₁) hp₁cop
  have hM₁g : Nat.Coprime M₁ g :=
    Nat.Coprime.coprime_dvd_right ⟨3 * q * p₁, by ring⟩ hp₁cop
  have hM₁p : Nat.Coprime M₁ p₁ :=
    Nat.Coprime.coprime_dvd_right ⟨3 * q * g, by ring⟩ hp₁cop
  have hp₁Q : ¬ p₁ ∣ Q := by
    intro h
    have hc : Nat.Coprime p₁ Q := by
      have h1 : Int.gcd (p₁ : ℤ) Q = Int.gcd a₁ Q := gcd_congr_mod _ _ _ hp₁a
      rw [hg1] at h1
      simpa [Int.gcd_natCast_natCast] using h1
    exact hp₁.one_lt.ne' (coprime_of_dvd_one hc dvd_rfl h)
  -- the set of primes of M₁
  have hL : ∀ ℓ ∈ M₁.primeFactors, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ Q ∧ ¬ ℓ ∣ g ∧ ℓ ≠ p₁ := by
    intro ℓ hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓM := Nat.dvd_of_mem_primeFactors hℓ
    have h2 : ℓ ≠ 2 := by rintro rfl; omega
    have h3 : ℓ ≠ 3 := by
      rintro rfl; exact absurd (coprime_of_dvd_one hM₁3 hℓM dvd_rfl) (by norm_num)
    have h4 : ℓ ≠ 4 := by rintro rfl; norm_num at hℓp
    have h2le := hℓp.two_le
    refine ⟨hℓp, by omega, fun hQℓ => ?_, fun hgℓ => ?_, fun hp => ?_⟩
    · exact hℓp.one_lt.ne' (coprime_of_dvd_one hM₁q hℓM (prime_dvd_q' q ℓ hℓp hQℓ h2))
    · exact hℓp.one_lt.ne' (coprime_of_dvd_one hM₁g hℓM hgℓ)
    · subst hp; exact hℓp.one_lt.ne' (coprime_of_dvd_one hM₁p hℓM dvd_rfl)
  have ha2' : Int.gcd a₂ (Nat.lcm Q 4) = 1 := by
    rw [hQ, Nat.lcm_assoc, Nat.lcm_self]; exact hg2
  have ha1' : ∀ ℓ ∈ Q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a₂ + 1 := by
    intro ℓ hℓ hne
    exact (hno ℓ (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hℓ,
      prime_dvd_q' q ℓ (Nat.prime_of_mem_primeFactors hℓ) (Nat.dvd_of_mem_primeFactors hℓ) hne,
      hq.ne'⟩) hne).2
  obtain ⟨W, c, hW, h8v, hqW, hcW, hc4, hcc, hj, hca, hLc⟩ :=
    p246b_ab1_cls_minus Q g p₁ hQpos hgodd hgsq hp₁ hp₁5 hp₁Q hp₁g M₁.primeFactors hL a₂ ha2' ha24 ha1'
      (-ε) hε'
  have hgp : Nat.Coprime g p₁ := ((Nat.Prime.coprime_iff_not_dvd hp₁).2 hp₁g).symm
  have hvsq0 : Squarefree (g * p₁) := (Nat.squarefree_mul hgp).2 ⟨hgsq, hp₁.squarefree⟩
  have hvsq : Squarefree (-ε * ((g * p₁ : ℕ) : ℤ)) := by
    rw [← Int.squarefree_natAbs, natAbs_eps (-ε) hε' (g * p₁)]; exact hvsq0
  have hv1 : -ε * ((g * p₁ : ℕ) : ℤ) ≠ 1 := by
    have hgp1 : 1 < g * p₁ := by nlinarith
    have hgp1' : (1 : ℤ) < ((g * p₁ : ℕ) : ℤ) := by exact_mod_cast hgp1
    rcases hε' with h | h <;> rw [h] <;> intro h' <;> linarith
  have h8v' : 8 * (-ε * ((g * p₁ : ℕ) : ℤ)) ∣ (W : ℤ) := by
    rcases hε' with h | h <;> rw [h]
    · simpa using h8v
    · have : 8 * (-1 * ((g * p₁ : ℕ) : ℤ)) = -(8 * ((g * p₁ : ℕ) : ℤ)) := by ring
      rw [this, neg_dvd]; exact h8v
  have h8W : (8 : ℤ) ∣ (W : ℤ) := (dvd_mul_right (8 : ℤ) _).trans h8v
  have hvW : (g * p₁ : ℕ) ∣ W := by
    have : ((g * p₁ : ℕ) : ℤ) ∣ (W : ℤ) := (dvd_mul_left _ _).trans h8v
    exact_mod_cast this
  have h4W : 4 ∣ W := by
    have : (4 : ℤ) ∣ (W : ℤ) := (by norm_num : (4 : ℤ) ∣ 8).trans h8W
    exact_mod_cast this
  have hgW : g ∣ W := (Dvd.intro _ rfl).trans hvW
  have hp₁W : p₁ ∣ W := (Dvd.intro_left _ rfl).trans hvW
  have hWge : g ≤ W := Nat.le_of_dvd hW hgW
  have hp₁le : p₁ ≤ W := Nat.le_of_dvd hW hp₁W
  have hqW' : q ∣ W := (hqQ.trans hqW)
  obtain ⟨p₂, hp₂, hp₂N, hp₂c, hp₂J⟩ :=
    p246j_lastprime_minus (-ε * ((g * p₁ : ℕ) : ℤ)) hvsq hv1 W hW h8v' c hcW hc4 hcc hj
      (W + p₁ + q + g + 4)
  have hp₂odd : p₂ % 2 = 1 := by
    have := hp₂.eq_two_or_odd
    omega
  have hp₂4 : p₂ % 4 = 1 := by
    have h := Nat.ModEq.of_dvd h4W hp₂c
    have h' : p₂ % 4 = c % 4 := h
    omega
  set M₂ := (p₂ + 1) / 2 with hM₂
  have hM₂odd : M₂ % 2 = 1 := by omega
  have hM₂2 : 2 * M₂ = p₂ + 1 := by omega
  -- M₂ is prime to W
  have hM₂W : Nat.Coprime M₂ W := by
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓM hℓW
    have h2 : ℓ ≠ 2 := by rintro rfl; omega
    have hℓodd : Nat.Coprime ℓ 2 := by
      rcases hℓ.eq_two_or_odd with h | h
      · exact absurd h h2
      · exact Nat.coprime_two_right.2 (Nat.odd_iff.2 h)
    have hp₂ℓ : p₂ ≡ c [MOD ℓ] := Nat.ModEq.of_dvd hℓW hp₂c
    have hℓp : ℓ ∣ p₂ + 1 := by rw [← hM₂2]; exact Dvd.dvd.mul_left hℓM 2
    have hℓc : ℓ ∣ c + 1 := by
      have h1 : p₂ + 1 ≡ c + 1 [MOD ℓ] := Nat.ModEq.add_right 1 hp₂ℓ
      exact (Nat.modEq_zero_iff_dvd).1 (h1.symm.trans ((Nat.modEq_zero_iff_dvd).2 hℓp))
    have h2c : 2 * ((c + 1) / 2) = c + 1 := by omega
    have hℓn : ℓ ∣ (c + 1) / 2 := by
      rw [← h2c] at hℓc
      exact hℓodd.dvd_of_dvd_mul_left hℓc
    have h2W : 2 * (W / 2) = W := by
      have : 2 ∣ W := dvd_trans (by norm_num) h4W
      omega
    have hℓW2 : ℓ ∣ W / 2 := by
      rw [← h2W] at hℓW
      exact hℓodd.dvd_of_dvd_mul_left hℓW
    exact hℓ.one_lt.ne' (coprime_of_dvd_one hcc hℓn hℓW2)
  have hM₂q : Nat.Coprime M₂ q := Nat.Coprime.coprime_dvd_right hqW' hM₂W
  have hM₂g : Nat.Coprime M₂ g := Nat.Coprime.coprime_dvd_right hgW hM₂W
  have hM₂p₁ : Nat.Coprime M₂ p₁ := Nat.Coprime.coprime_dvd_right hp₁W hM₂W
  have hp₂gt : p₁ < p₂ := by omega
  have hM₂p₂ : Nat.Coprime M₂ p₂ := by
    refine (Nat.Prime.coprime_iff_not_dvd hp₂).2 ?_ |>.symm
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hM₁p₂ : Nat.Coprime M₁ p₂ := by
    refine (Nat.Prime.coprime_iff_not_dvd hp₂).2 ?_ |>.symm
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  -- the multiplier
  have hP0 : p₁ ≠ 0 := hp₁.ne_zero
  have hP0' : p₂ ≠ 0 := hp₂.ne_zero
  have hcop12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).2 (by omega)
  have hlam : lambdaA (-1) (p₁ * p₂) / 2 = Nat.lcm M₁ M₂ := by
    rw [lam_mul (Nat.odd_iff.2 hp₁odd) (Nat.odd_iff.2 hp₂odd), lam_prime hp₁, lam_prime hp₂,
      ← hM₁2, ← hM₂2, Nat.lcm_mul_left]
    omega
  have hlamodd : Odd (Nat.lcm M₁ M₂) :=
    Odd.of_dvd_nat (Nat.odd_iff.2 (by
      have : (M₁ * M₂) % 2 = 1 := by rw [Nat.mul_mod]; simp [hM₁odd, hM₂odd]
      exact this)) (Nat.lcm_dvd_mul M₁ M₂)
  have hPq : (((p₁ * p₂ : ℕ) : ℤ)) ≡ a [ZMOD q] := by
    have h1 : (p₁ : ℤ) ≡ a₁ [ZMOD q] := Int.ModEq.of_dvd (by exact_mod_cast hqQ) hp₁a
    have h2 : (p₂ : ℤ) ≡ c [ZMOD q] := (Int.natCast_modEq_iff).2 (Nat.ModEq.of_dvd hqW' hp₂c)
    have h3 : (c : ℤ) ≡ a₂ [ZMOD q] := Int.ModEq.of_dvd (by exact_mod_cast hqQ) hca
    push_cast
    exact (h1.mul (h2.trans h3)).trans hprod
  refine ⟨p₁ * p₂, (Nat.squarefree_mul hcop12).2 ⟨hp₁.squarefree, hp₂.squarefree⟩,
    (Nat.odd_iff.2 hp₁odd).mul (Nat.odd_iff.2 hp₂odd), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.primeFactors_mul hP0 hP0', hp₁.primeFactors, hp₂.primeFactors]
    rw [Finset.card_union_of_disjoint (by simpa using (by omega : p₁ ≠ p₂))]
    simp
  · intro p hp
    rw [Nat.primeFactors_mul hP0 hP0', hp₁.primeFactors, hp₂.primeFactors] at hp
    rcases Finset.mem_union.1 hp with h | h
    · rw [Finset.mem_singleton] at h; subst h; exact ⟨hp₁4, hp₁g⟩
    · rw [Finset.mem_singleton] at h; subst h
      exact ⟨hp₂4, fun h => by have := Nat.le_of_dvd hg h; omega⟩
  · rw [hlam]; exact hlamodd
  · rw [hlam]
    exact Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul M₁ M₂) (Nat.Coprime.mul_left hM₁q hM₂q)
  · rw [hlam]
    refine Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul M₁ M₂) (Nat.Coprime.mul_left ?_ ?_)
    · exact Nat.Coprime.mul_right hM₁g (Nat.Coprime.mul_right hM₁p hM₁p₂)
    · exact Nat.Coprime.mul_right hM₂g (Nat.Coprime.mul_right hM₂p₁ hM₂p₂)
  · have hPeq : ((p₁ * p₂ : ℕ) : ZMod q) = (a : ZMod q) := by
      have := (ZMod.intCast_eq_intCast_iff _ _ _).2 hPq
      simpa using this
    have hau : IsUnit (a : ZMod q) := by
      obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 ha
      refine isUnit_iff_exists_inv.2 ⟨(u : ZMod q), ?_⟩
      have := congrArg (fun z : ℤ => (z : ZMod q)) huv
      simp at this
      simpa [mul_comm] using this
    rw [hPeq]; exact ZMod.inv_mul_of_unit (a : ZMod q) hau
  · rw [hlam]
    have := p246y_sqmod (Nat.lcm M₁ M₂) hlamodd (ε * ((g * (p₁ * p₂) : ℕ) : ℤ)) ?_
    · exact this
    · intro ℓ hℓ hℓd
      have hℓ' : ℓ ∣ M₁ * M₂ := hℓd.trans (Nat.lcm_dvd_mul M₁ M₂)
      rcases (Nat.Prime.dvd_mul hℓ).1 hℓ' with h1 | h2
      · -- ℓ ∣ M₁
        have hℓL : ℓ ∈ M₁.primeFactors := Nat.mem_primeFactors.2 ⟨hℓ, h1, by omega⟩
        obtain ⟨hℓW, hJc⟩ := hLc ℓ hℓL
        have hp1ℓ : (p₁ : ℤ) ≡ -1 [ZMOD ℓ] := by
          have hℓp1 : ℓ ∣ p₁ + 1 := by rw [← hM₁2]; exact Dvd.dvd.mul_left h1 2
          have h5 : (ℓ : ℤ) ∣ (p₁ : ℤ) + 1 := by exact_mod_cast hℓp1
          refine Int.modEq_iff_dvd.2 ?_
          have e : (-1 : ℤ) - (p₁ : ℤ) = -((p₁ : ℤ) + 1) := by ring
          rw [e]; exact dvd_neg.2 h5
        have hp₂ℓ : (p₂ : ℤ) ≡ c [ZMOD ℓ] :=
          (Int.natCast_modEq_iff).2 (Nat.ModEq.of_dvd hℓW hp₂c)
        have hmod : ε * ((g * (p₁ * p₂) : ℕ) : ℤ) ≡ (-ε * (g : ℤ)) * c [ZMOD ℓ] := by
          push_cast
          have := (Int.ModEq.refl (ε * (g : ℤ))).mul (hp1ℓ.mul hp₂ℓ)
          calc ε * ((g : ℤ) * ((p₁ : ℤ) * p₂)) = (ε * (g : ℤ)) * ((p₁ : ℤ) * p₂) := by ring
            _ ≡ (ε * (g : ℤ)) * (-1 * (c : ℤ)) [ZMOD ℓ] := this
            _ = (-ε * (g : ℤ)) * c := by ring
        rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, hJc, ← sq]
        apply jacobiSym.sq_one
        have hcg : Nat.Coprime g ℓ :=
          ((Nat.Prime.coprime_iff_not_dvd hℓ).2 (hL ℓ hℓL).2.2.2.1).symm
        rw [gcd_eps (-ε) _ _ hε']
        simpa [Int.gcd_natCast_natCast] using hcg
      · -- ℓ ∣ M₂
        have hp2ℓ : (p₂ : ℤ) ≡ -1 [ZMOD ℓ] := by
          have hℓp2 : ℓ ∣ p₂ + 1 := by rw [← hM₂2]; exact Dvd.dvd.mul_left h2 2
          have h5 : (ℓ : ℤ) ∣ (p₂ : ℤ) + 1 := by exact_mod_cast hℓp2
          refine Int.modEq_iff_dvd.2 ?_
          have e : (-1 : ℤ) - (p₂ : ℤ) = -((p₂ : ℤ) + 1) := by ring
          rw [e]; exact dvd_neg.2 h5
        have hmod : ε * ((g * (p₁ * p₂) : ℕ) : ℤ) ≡ -ε * ((g * p₁ : ℕ) : ℤ) [ZMOD ℓ] := by
          push_cast
          have := (Int.ModEq.refl (ε * ((g : ℤ) * p₁))).mul hp2ℓ
          calc ε * ((g : ℤ) * ((p₁ : ℤ) * p₂)) = (ε * ((g : ℤ) * p₁)) * (p₂ : ℤ) := by ring
            _ ≡ (ε * ((g : ℤ) * p₁)) * (-1) [ZMOD ℓ] := this
            _ = -ε * ((g : ℤ) * p₁) := by ring
        rw [jacobiSym.mod_left' hmod]
        exact hp₂J ℓ hℓ h2

end P262AB1M

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_mult_minus (q : ℕ) (hq : 0 < q) (A : ℤ) (hA : Int.gcd A q = 1)
    (h12 : ∃ n : ℤ, n ≡ A [ZMOD q] ∧ n ≡ 1 [ZMOD 12]) (g : ℕ) (hg : 0 < g) (hgodd : Odd g)
    (hgsq : Squarefree g) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 1 ∧ ¬ p ∣ g) ∧
      Odd (lambdaA (-1) P / 2) ∧ Nat.Coprime (lambdaA (-1) P / 2) q ∧
      Nat.Coprime (lambdaA (-1) P / 2) (g * P) ∧
      (A : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧
      IsSquare (((ε * ((g * P : ℕ) : ℤ) : ℤ)) : ZMod (lambdaA (-1) P / 2)) :=
  P262AB1M.main q hq A hA h12 g hg hgodd hgsq ε hε
