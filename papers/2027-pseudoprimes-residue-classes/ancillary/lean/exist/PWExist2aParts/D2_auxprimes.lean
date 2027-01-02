import Mathlib
import PWExist2aStatement
import PWExistStatement
import B0
import B1
import A
import D1
import C1

namespace PW2a

/-- The order of `a` modulo the prime `p₀` divides `Z - 1` when `k ∣ Z - 1`, `Z` odd and `ℓ_a(p₀) ∈ {k, 2k}`. -/
lemma pow_modEq_of_ord {a k p Z : ℕ} (hp : p.Prime) (hk : k.Prime) (hk5 : 5 ≤ k) (hZ : 1 ≤ Z)
    (hodd : Odd Z) (hkZ : k ∣ Z - 1)
    (hord : orderOf (a : ZMod p) = k ∨ orderOf (a : ZMod p) = 2 * k) : a ^ (Z - 1) ≡ 1 [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : 2 ∣ Z - 1 := by
    obtain ⟨j, hj⟩ := hodd
    omega
  have hd : orderOf (a : ZMod p) ∣ Z - 1 := by
    rcases hord with h | h
    · rw [h]; exact hkZ
    · rw [h]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hk).mpr (by omega)) h2 hkZ
  have h1 : (a : ZMod p) ^ (Z - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
  have : ((a ^ (Z - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h1
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp this

lemma coprime_of_le {x k : ℕ} (hk : k.Prime) (hx : 0 < x) (hxk : x < k) : Nat.Coprime x k :=
  ((Nat.Prime.coprime_iff_not_dvd hk).mpr (fun h => absurd (Nat.le_of_dvd hx h) (by omega))).symm

/-- The auxiliary primes of Step 1 (the paper, Theorems 8.1 and 8.2), from Lemma 7.9' (the notes on existence) in place of
Chebotarev's theorem: `D ≡ α₁₂ (mod 12)`, a product of one or two primes, and a modulus `L`, such that
`a ^ (Z - 1) ≡ 1 (mod D)` whenever `Z` is odd and `L ∣ Z - 1`. -/
lemma aux_primes {b e a W α12 : ℕ} (hb : 2 ≤ b) (he : 0 < e) (ha : a = b ^ e) (hb12 : b % 12 ≠ 0)
    (hW : 0 < W) (hα : α12 = 5 ∨ α12 = 7) :
    ∃ D L : ℕ, 0 < D ∧ Odd D ∧ D % 12 = α12 ∧ Nat.Coprime D a ∧ (∀ x, x ∣ W → Nat.Coprime x D) ∧
      0 < L ∧ Odd L ∧ (∀ x, x ∣ W → Nat.Coprime x L) ∧ Nat.Coprime D L ∧
      (∀ Z : ℕ, 1 ≤ Z → Odd Z → L ∣ Z - 1 → a ^ (Z - 1) ≡ 1 [MOD D]) := by
  obtain ⟨k, p0, hk, hp0, hkN, hk5, hp0_12, hp0k, hp0a, hord, -⟩ :=
    lemma79Prime b e a (W + a + 12) hb he ha hb12
  have hkW : W < k := by omega
  have hka : a < k := by omega
  have hp0k' : k < p0 := lt_of_mod_eq_one hp0.two_le hp0k
  have ha0 : 0 < a := by rw [ha]; positivity
  have hkodd : Odd k := hk.odd_of_ne_two (by omega)
  have hxpos : ∀ x, x ∣ W → 0 < x := fun x hx => Nat.pos_of_dvd_of_pos hx hW
  have hcopk : ∀ x, x ∣ W → Nat.Coprime x k := fun x hx =>
    coprime_of_le hk (hxpos x hx) (lt_of_le_of_lt (Nat.le_of_dvd hW hx) hkW)
  have hcopp0 : ∀ x, x ∣ W → Nat.Coprime x p0 := fun x hx =>
    coprime_of_le hp0 (hxpos x hx) (lt_of_le_of_lt (Nat.le_of_dvd hW hx) (by omega))
  have hp0odd : Odd p0 := Nat.odd_iff.mpr (by omega)
  have hp0a' : Nat.Coprime p0 a :=
    (Nat.Prime.coprime_iff_not_dvd hp0).mpr (fun h => hp0a (dvd_mul_of_dvd_right h 6))
  have hkp0 : Nat.Coprime p0 k := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec, hp0k]
    simp
  have hordmod : ∀ Z : ℕ, 1 ≤ Z → Odd Z → k ∣ Z - 1 → a ^ (Z - 1) ≡ 1 [MOD p0] :=
    fun Z hZ hodd hkZ => pow_modEq_of_ord hp0 hk hk5 hZ hodd hkZ hord
  by_cases hcase : p0 % 12 = α12
  · refine ⟨p0, k, hp0.pos, hp0odd, hcase, hp0a', hcopp0, hk.pos, hkodd, hcopk, hkp0, ?_⟩
    intro Z hZ hodd hkZ
    exact hordmod Z hZ hodd hkZ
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
    have hp1k : Nat.Coprime p1 k := (Nat.coprime_primes hp1 hk).mpr (by omega)
    have hEp1 : E < p1 := by omega
    have hp1E : Nat.Coprime p1 E := (coprime_of_le hp1 hE0 hEp1).symm
    refine ⟨p0 * p1, k * E, Nat.mul_pos hp0.pos hp1.pos, hp0odd.mul hp1odd, ?_,
      Nat.Coprime.mul_left hp0a' hp1a, fun x hx => Nat.Coprime.mul_right (hcopp0 x hx) (hcopp1 x hx),
      Nat.mul_pos hk.pos hE0, hkodd.mul hEodd,
      fun x hx => Nat.Coprime.mul_right (hcopk x hx) (hcopE x (hx.trans hWM')),
      Nat.Coprime.mul_left (Nat.Coprime.mul_right hkp0 (hcopE p0 hp0M'))
        (Nat.Coprime.mul_right hp1k hp1E), ?_⟩
    · have hmul : (p0 * p1) % 12 = ((p0 % 12) * (p1 % 12)) % 12 := Nat.mul_mod _ _ _
      rw [hmul, hp1_12]
      omega
    · intro Z hZ hodd hLZ
      have hkZ : k ∣ Z - 1 := (Dvd.intro _ rfl : k ∣ k * E).trans hLZ
      have hEZ : E ∣ Z - 1 := (Dvd.intro_left _ rfl : E ∣ k * E).trans hLZ
      have h0 := hordmod Z hZ hodd hkZ
      have h2 : 2 ∣ Z - 1 := by
        obtain ⟨j, hj⟩ := hodd
        omega
      have h1 : a ^ (Z - 1) ≡ 1 [MOD p1] := by
        have := fermat_pow (a := a) hp1 hp1a' hZ (by
          rw [hE2]
          exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr hEodd) h2 hEZ)
        simpa using this
      exact (Nat.modEq_and_modEq_iff_modEq_mul hco01).mp ⟨h0, h1⟩

end PW2a
