import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWChebMain
import PWRes3
import PWAux1

/-!
# Stage 5d (2): the auxiliary primes of Step 1 for classes with `g` odd, for every base

`PW2a.aux_primes` (stage 2a) is proved for the bases with a root `b ≢ 0 (mod 12)` from Lemma 7.9' (Zsigmondy-type primes).  Here the same
statement, `aux_primes_gen`, for every base `a ≥ 2`, from the Chebotarev route: a prime `p₀ ≡ c^j (mod 36 W)` with `c ≡ 7 (mod 36)` and
`c ≡ -1` modulo the part of `W` prime to 6, for which `a` is a cube; then `p₀ ≡ 7 (mod 12)`, `v₃(p₀ - 1) = 1`, `p₀ ≢ 1` modulo every prime of
`W`, and `L₀ = (p₀ - 1)/6` is odd, prime to `W`, with `a^(2 L₀) ≡ 1 (mod p₀)`.  (The proof of `aux_primes` is repeated with `L₀` in place of
the prime `k` of Lemma 7.9'.)
-/

namespace PW5

/-- `PW2a.coprime_of_le`. -/
lemma coprime_of_le {x k : ℕ} (hk : k.Prime) (hx : 0 < x) (hxk : x < k) : Nat.Coprime x k :=
  PW2a.coprime_of_le hk hx hxk

/-- The prime `p₀` and the modulus `L₀` for the odd classes (Step 1 of the paper, Theorem 8.2, with Lemma 7.9 for `ℓ = 3`). -/
theorem aux_p0_odd {a W : ℕ} (ha : 2 ≤ a) (hW : 0 < W) :
    ∃ p0 L0 : ℕ, p0.Prime ∧ W + a + 12 < p0 ∧ p0 % 12 = 7 ∧ ¬ p0 ∣ a ∧ 0 < L0 ∧ L0 < p0 ∧ Odd L0 ∧
      (∀ x, x ∣ W → Nat.Coprime x L0) ∧
      (∀ Z : ℕ, 1 ≤ Z → Odd Z → L0 ∣ Z - 1 → a ^ (Z - 1) ≡ 1 [MOD p0]) := by
  obtain ⟨e2, W', hW2, hWe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hW.ne' 2 (by norm_num)
  have hW'0 : W' ≠ 0 := by rintro rfl; simp at hWe; omega
  obtain ⟨e3, W1, hW3, hW'e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hW'0 3 (by norm_num)
  have hW1dvd : W1 ∣ W' := ⟨3 ^ e3, by rw [hW'e]; ring⟩
  have hW10 : 0 < W1 := by
    rcases Nat.eq_zero_or_pos W1 with h | h
    · rw [h] at hW'e; simp at hW'e; exact absurd hW'e hW'0
    · exact h
  have hW12 : ¬ 2 ∣ W1 := fun h => hW2 (h.trans hW1dvd)
  have hc2 : Nat.Coprime 2 W1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hW12
  have hc3 : Nat.Coprime 3 W1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hW3
  have hc36 : Nat.Coprime 36 W1 := by
    have : Nat.Coprime (2 ^ 2 * 3 ^ 2) W1 :=
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 hc2) (Nat.Coprime.pow_left 2 hc3)
    simpa using this
  obtain ⟨c, hc1, hc2'⟩ := crt_pair hc36 7 (W1 - 1)
  have hc36' : c % 36 = 7 := by unfold Nat.ModEq at hc1; omega
  have hcW1 : Nat.Coprime c W1 := by
    unfold Nat.Coprime; rw [hc2'.gcd_eq]
    obtain ⟨d, hd⟩ : ∃ d, W1 = d + 1 := ⟨W1 - 1, by omega⟩
    rw [hd]; simp
  have hcW : Nat.Coprime c (36 * W) := by
    have h2 : Nat.Coprime c 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
    have h3 : Nat.Coprime c 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
    have h36 : Nat.Coprime c 36 := by
      have : Nat.Coprime c (2 ^ 2 * 3 ^ 2) :=
        Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 h2) (Nat.Coprime.pow_right 2 h3)
      simpa using this
    refine Nat.Coprime.mul_right h36 ?_
    rw [hWe, hW'e]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right e2 h2)
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right e3 h3) hcW1)
  have hc31 : c ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
  obtain ⟨p, hp, hNp, ⟨j, hpj⟩, hF, hx⟩ :=
    aux_prime (a := a) (ℓ := 3) (W := 36 * W) (c := c) ha Nat.prime_three (by norm_num) (by positivity)
      (Dvd.dvd.mul_right (by norm_num) _) hcW hc31 (W + a + 12)
  have hp2 : p ≠ 2 := by omega
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hF4 : ¬ p ≡ 1 [MOD 4] := by
    intro h
    have := (hF 4 (Dvd.dvd.mul_right (by norm_num) _)).mp h
    unfold Nat.ModEq at this; omega
  have hF3 : p ≡ 1 [MOD 3] := (hF 3 (Dvd.dvd.mul_right (by norm_num) _)).mpr hc31
  have hF9 : ¬ p ≡ 1 [MOD 9] := by
    intro h
    have := (hF 9 (Dvd.dvd.mul_right (by norm_num) _)).mp h
    unfold Nat.ModEq at this; omega
  unfold Nat.ModEq at hF4 hF3 hF9
  have hp12 : p % 12 = 7 := by omega
  obtain ⟨L0, hL0⟩ : ∃ L0, p - 1 = 6 * L0 := ⟨(p - 1) / 6, by omega⟩
  have hL0odd : Odd L0 := by rw [Nat.odd_iff]; omega
  have hL0pos : 0 < L0 := by omega
  have hL0lt : L0 < p := by omega
  have hL03 : ¬ 3 ∣ L0 := by
    rintro ⟨t, ht⟩
    omega
  have hpa : ¬ p ∣ a := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  refine ⟨p, L0, hp, hNp, hp12, hpa, hL0pos, hL0lt, hL0odd, ?_, ?_⟩
  · intro x hx'
    apply Nat.coprime_of_dvd
    intro q hq hqx hqL
    have hqW : q ∣ W := hqx.trans hx'
    by_cases hq2 : q = 2
    · subst hq2; exact (Nat.not_even_iff_odd.mpr hL0odd) (even_iff_two_dvd.mpr hqL)
    by_cases hq3 : q = 3
    · subst hq3; exact hL03 hqL
    have hqW1 : q ∣ W1 := by
      rw [hWe, hW'e] at hqW
      rcases (Nat.Prime.dvd_mul hq).mp hqW with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)) hq2
      · rcases (Nat.Prime.dvd_mul hq).mp h with h' | h'
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h')) hq3
        · exact h'
    have hcq : ¬ c ≡ 1 [MOD q] := by
      intro h
      have h1 : c ≡ W1 - 1 [MOD q] := hc2'.of_dvd hqW1
      have h2 : W1 - 1 ≡ 1 [MOD q] := h1.symm.trans h
      have h3 : (W1 - 1) + 1 ≡ 1 + 1 [MOD q] := h2.add_right 1
      have h5 : W1 - 1 + 1 = W1 := by omega
      rw [h5] at h3
      have h6 : 2 ≡ 0 [MOD q] := h3.symm.trans ((Nat.modEq_zero_iff_dvd).mpr hqW1)
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((Nat.modEq_zero_iff_dvd).mp h6))
    have hqW36 : q ∣ 36 * W := hqW.mul_left 36
    have hnp : ¬ p ≡ 1 [MOD q] := (hF q hqW36).not.mpr hcq
    apply hnp
    have hqp : q ∣ p - 1 := by rw [hL0]; exact hqL.mul_left 6
    exact ((Nat.modEq_iff_dvd' (show 1 ≤ p from hp.one_lt.le)).mpr hqp).symm
  · intro Z hZ hodd hLZ
    have h3p : 3 ∣ p - 1 := ⟨2 * L0, by omega⟩
    have h1 := pow_of_lth_power hp hpa h3p hx
    have e : (p - 1) / 3 = 2 * L0 := by omega
    rw [e] at h1
    have h2Z : 2 ∣ Z - 1 := by obtain ⟨j, hj⟩ := hodd; omega
    have hcop2 : Nat.Coprime 2 L0 := Nat.coprime_two_left.mpr hL0odd
    obtain ⟨t, ht⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 h2Z hLZ
    rw [ht, pow_mul]
    simpa using h1.pow t

theorem aux_primes_gen {a W α12 : ℕ} (ha : 2 ≤ a) (hW : 0 < W) (hα : α12 = 5 ∨ α12 = 7) :
    ∃ D L : ℕ, 0 < D ∧ Odd D ∧ D % 12 = α12 ∧ Nat.Coprime D a ∧ (∀ x, x ∣ W → Nat.Coprime x D) ∧
      0 < L ∧ Odd L ∧ (∀ x, x ∣ W → Nat.Coprime x L) ∧ Nat.Coprime D L ∧
      (∀ Z : ℕ, 1 ≤ Z → Odd Z → L ∣ Z - 1 → a ^ (Z - 1) ≡ 1 [MOD D]) := by
  obtain ⟨p0, L0, hp0, hp0gt, hp0_12', hpa, hL0pos, hL0lt, hL0odd, hcopL0', hordmod⟩ := aux_p0_odd ha hW
  have hp0_12 : p0 % 12 = 5 ∨ p0 % 12 = 7 := Or.inr hp0_12'
  have ha0 : 0 < a := by omega
  have hxpos : ∀ x, x ∣ W → 0 < x := fun x hx => Nat.pos_of_dvd_of_pos hx hW
  have hcopL0 : ∀ x, x ∣ W → Nat.Coprime x L0 := hcopL0'
  have hcopp0 : ∀ x, x ∣ W → Nat.Coprime x p0 := fun x hx =>
    coprime_of_le hp0 (hxpos x hx) (lt_of_le_of_lt (Nat.le_of_dvd hW hx) (by omega))
  have hp0odd : Odd p0 := Nat.odd_iff.mpr (by omega)
  have hp0a' : Nat.Coprime p0 a := (Nat.Prime.coprime_iff_not_dvd hp0).mpr hpa
  have hL0p0 : Nat.Coprime p0 L0 := (coprime_of_le hp0 hL0pos hL0lt).symm
  by_cases hcase : p0 % 12 = α12
  · refine ⟨p0, L0, hp0.pos, hp0odd, hcase, hp0a', hcopp0, hL0pos, hL0odd, hcopL0, hL0p0, ?_⟩
    intro Z hZ hodd hL0Z
    exact hordmod Z hZ hodd hL0Z
  · -- D = p0 * p1
    set M' : ℕ := 12 * W * p0 with hM'
    have hM'0 : M' ≠ 0 := (Nat.mul_pos (Nat.mul_pos (by norm_num) hW) hp0.pos).ne'
    have hM'cop : Nat.Coprime (M' - 1) M' := by
      obtain ⟨c, hc⟩ : ∃ c, M' = c + 1 := ⟨M' - 1, by omega⟩
      rw [hc]; simp
    obtain ⟨p1, hp1gt, hp1, hp1mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (p0 + a + W) hM'0 hM'cop
    have hM'dvd : M' ∣ p1 + 1 := by
      have h1 : p1 + 1 ≡ M' - 1 + 1 [MOD M'] := hp1mod.add_right 1
      have h2 : M' - 1 + 1 = M' := by
        have : 1 ≤ M' := Nat.one_le_iff_ne_zero.mpr hM'0
        omega
      rw [h2] at h1
      exact (Nat.modEq_zero_iff_dvd).mp (h1.trans ((Nat.modEq_zero_iff_dvd).mpr dvd_rfl))
    have h12M' : 12 ∣ M' := ⟨W * p0, by rw [hM']; ring⟩
    have hWM' : W ∣ M' := ⟨12 * p0, by rw [hM']; ring⟩
    have hp0M' : p0 ∣ M' := ⟨12 * W, by rw [hM']; ring⟩
    have hp1_12 : p1 % 12 = 11 := by
      have : 12 ∣ p1 + 1 := h12M'.trans hM'dvd
      omega
    have hp1p0 : p0 < p1 := by omega
    have hp1odd : Odd p1 := Nat.odd_iff.mpr (by omega)
    set E : ℕ := (p1 - 1) / 2 with hE
    have hE2 : p1 - 1 = 2 * E := by omega
    have hEodd : Odd E := Nat.odd_iff.mpr (by omega)
    have hE0 : 0 < E := by omega
    have hEM : ∀ q : ℕ, q.Prime → q ∣ E → q ∣ M' → False := by
      intro q hq hqE hqM
      have h1 : q ∣ p1 - 1 := hE2 ▸ dvd_mul_of_dvd_right hqE 2
      have h2 : q ∣ p1 + 1 := hqM.trans hM'dvd
      have h3 : q ∣ (p1 + 1) - (p1 - 1) := Nat.dvd_sub h2 h1
      have h4 : (p1 + 1) - (p1 - 1) = 2 := by omega
      rw [h4] at h3
      have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h3
      subst this
      have := Nat.odd_iff.mp hEodd
      omega
    have hcopE : ∀ x, x ∣ M' → Nat.Coprime x E := fun x hx =>
      Nat.coprime_of_dvd (fun q hq hqx hqE => hEM q hq hqE (hqx.trans hx))
    have hp1a : Nat.Coprime p1 a := (coprime_of_le hp1 ha0 (by omega)).symm
    have hp1a' : ¬ p1 ∣ a := fun h => by
      have := Nat.le_of_dvd ha0 h
      omega
    have hcopp1 : ∀ x, x ∣ W → Nat.Coprime x p1 := fun x hx =>
      coprime_of_le hp1 (hxpos x hx) (lt_of_le_of_lt (Nat.le_of_dvd hW hx) (by omega))
    have hco01 : Nat.Coprime p0 p1 := (Nat.coprime_primes hp0 hp1).mpr (by omega)
    have hp1k : Nat.Coprime p1 L0 := (coprime_of_le hp1 hL0pos (by omega)).symm
    have hEp1 : E < p1 := by omega
    have hp1E : Nat.Coprime p1 E := (coprime_of_le hp1 hE0 hEp1).symm
    refine ⟨p0 * p1, L0 * E, Nat.mul_pos hp0.pos hp1.pos, hp0odd.mul hp1odd, ?_,
      Nat.Coprime.mul_left hp0a' hp1a, fun x hx => Nat.Coprime.mul_right (hcopp0 x hx) (hcopp1 x hx),
      Nat.mul_pos hL0pos hE0, hL0odd.mul hEodd,
      fun x hx => Nat.Coprime.mul_right (hcopL0 x hx) (hcopE x (hx.trans hWM')),
      Nat.Coprime.mul_left (Nat.Coprime.mul_right hL0p0 (hcopE p0 hp0M'))
        (Nat.Coprime.mul_right hp1k hp1E), ?_⟩
    · have hmul : (p0 * p1) % 12 = ((p0 % 12) * (p1 % 12)) % 12 := Nat.mul_mod _ _ _
      rw [hmul, hp1_12]
      omega
    · intro Z hZ hodd hLZ
      have hL0Z : L0 ∣ Z - 1 := (Dvd.intro _ rfl : L0 ∣ L0 * E).trans hLZ
      have hEZ : E ∣ Z - 1 := (Dvd.intro_left _ rfl : E ∣ L0 * E).trans hLZ
      have h0 := hordmod Z hZ hodd hL0Z
      have h2 : 2 ∣ Z - 1 := by
        obtain ⟨j, hj⟩ := hodd
        omega
      have h1 : a ^ (Z - 1) ≡ 1 [MOD p1] := by
        have := PW2a.fermat_pow (a := a) hp1 hp1a' hZ (by
          rw [hE2]
          exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr hEodd) h2 hEZ)
        simpa using this
      exact (Nat.modEq_and_modEq_iff_modEq_mul hco01).mp ⟨h0, h1⟩


end PW5
