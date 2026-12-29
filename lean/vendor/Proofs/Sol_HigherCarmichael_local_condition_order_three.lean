/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.local_condition_order_three`, Prove2Me theorem f37512a9-ee3f-57fc-a48c-b04c9cdf454c
  https://prove2.me/theorems/f37512a9-ee3f-57fc-a48c-b04c9cdf454c
Submission 9ac3a69b-ede4-456f-a723-395497c33f64 by vincentmele,
  submitted 2026-12-24 16:58 UTC, accepted 2026-12-24 16:59 UTC.
Statement by vincentmele, published 2026-12-24 16:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 16:59 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_local_condition_order_three`;
  19 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
open Real Filter
open scoped Topology

namespace P210aLoc

open HigherCarmichael

private lemma sq_eq (p : ℕ) (hp : 2 ≤ p) : p ^ 2 - 1 = (p - 1) * (p + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have : (q + 1) ^ 2 = q * (q + 1 + 1) + 1 := by ring
  rw [this]; simp

private lemma cube_eq (p : ℕ) (hp : 2 ≤ p) : p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have : (q + 1) ^ 3 = q * ((q + 1) ^ 2 + (q + 1) + 1) + 1 := by ring
  rw [this]; simp

private lemma coprime_aux (p : ℕ) : Nat.Coprime (p + 1) (p ^ 2 + p + 1) := by
  have : p ^ 2 + p + 1 = 1 + (p + 1) * p := by ring
  rw [this]; simp [Nat.Coprime]

private lemma lcm23 (p : ℕ) (hp : 2 ≤ p) : Nat.lcm (p ^ 2 - 1) (p ^ 3 - 1) = (p + 1) * (p ^ 3 - 1) := by
  rw [sq_eq p hp, cube_eq p hp, Nat.lcm_mul_left, (coprime_aux p).lcm_eq_mul]
  ring

private lemma gcd23 (p : ℕ) (hp : 2 ≤ p) : Nat.gcd (p ^ 2 - 1) (p ^ 3 - 1) = p - 1 := by
  rw [sq_eq p hp, cube_eq p hp, Nat.gcd_mul_left, (coprime_aux p).gcd_eq_one, mul_one]

private lemma lcm_clause (p : ℕ) (hp : 2 ≤ p) :
    Nat.lcm (p - 1) (Nat.lcm (p ^ 2 - 1) (p ^ 3 - 1)) = (p + 1) * (p ^ 3 - 1) := by
  rw [lcm23 p hp]
  exact Nat.lcm_eq_right_iff_dvd.mpr (by
    rw [cube_eq p hp]; exact ⟨(p + 1) * (p ^ 2 + p + 1), by ring⟩)

private lemma howe_clause (p : ℕ) (hp : 2 ≤ p) : howeModulus 3 p = (p + 1) * (p ^ 3 - 1) := by
  unfold howeModulus
  have h : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [h, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_singleton]
  simp only [normalize_eq, pow_one]
  exact lcm_clause p hp

private lemma pow_mod_period (p k i : ℕ) (hp : 0 < p) : p ^ i ≡ p ^ (i % k) [MOD p ^ k - 1] := by
  have hk : p ^ k ≡ 1 [MOD p ^ k - 1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp)).mpr dvd_rfl).symm
  calc p ^ i = p ^ (k * (i / k) + i % k) := by rw [Nat.div_add_mod]
    _ = (p ^ k) ^ (i / k) * p ^ (i % k) := by rw [pow_add, pow_mul]
    _ ≡ 1 ^ (i / k) * p ^ (i % k) [MOD p ^ k - 1] := (hk.pow _).mul_right _
    _ = p ^ (i % k) := by simp

private lemma pow_modeq_one (p a : ℕ) (hp : 1 ≤ p) : p ^ a ≡ 1 [MOD p - 1] := by
  have : p ≡ 1 [MOD p - 1] := ((Nat.modEq_iff_dvd' hp).mpr dvd_rfl).symm
  simpa using this.pow a

private lemma local_iff (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    HoweLocal 3 p n ↔
      ∃ a : ℕ, a < 2 ∧ ∃ b : ℕ, b < 3 ∧ n ≡ p ^ a [MOD p ^ 2 - 1] ∧ n ≡ p ^ b [MOD p ^ 3 - 1] := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h 2 (by norm_num) (by norm_num)
    obtain ⟨j, hj⟩ := h 3 (by norm_num) (by norm_num)
    exact ⟨i % 2, Nat.mod_lt _ (by norm_num), j % 3, Nat.mod_lt _ (by norm_num),
      hi.trans (pow_mod_period p 2 i (by omega)), hj.trans (pow_mod_period p 3 j (by omega))⟩
  · rintro ⟨a, ha, b, hb, h2, h3⟩ r hr1 hr3
    interval_cases r
    · refine ⟨0, ?_⟩
      have hd : p ^ 1 - 1 ∣ p ^ 2 - 1 := by rw [pow_one, sq_eq p hp]; exact Dvd.intro _ rfl
      have h2' := Nat.ModEq.of_dvd hd h2
      rw [pow_one] at h2'
      have := h2'.trans (pow_modeq_one p a (by omega))
      simpa using this
    · exact ⟨a, h2⟩
    · exact ⟨b, h3⟩


private lemma cast2 (p : ℕ) (hp : 2 ≤ p) : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
  have := Nat.one_le_pow 2 p (by omega)
  push_cast [Nat.cast_sub this]; ring

private lemma cast3 (p : ℕ) (hp : 2 ≤ p) : ((p ^ 3 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 3 - 1 := by
  have := Nat.one_le_pow 3 p (by omega)
  push_cast [Nat.cast_sub this]; ring

private lemma key2 (p t : ℕ) (hp : 2 ≤ p)
    (h1 : ∃ a : ℕ, a < 2 ∧ 1 + t ≡ p ^ a [MOD p ^ 2 - 1])
    (h2 : ∃ a : ℕ, a < 2 ∧ p + t ≡ p ^ a [MOD p ^ 2 - 1]) : p ^ 2 - 1 ∣ t := by
  obtain ⟨a, ha, h1⟩ := h1
  obtain ⟨a', ha', h2⟩ := h2
  have hd := cast2 p hp
  have d1 := Nat.modEq_iff_dvd.mp h1
  have d2 := Nat.modEq_iff_dvd.mp h2
  rw [hd] at d1 d2
  push_cast at d1 d2
  have hP : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have hk := dvd_sub d1 d2
  have hz : ∀ k : ℤ, ((p : ℤ) ^ 2 - 1) ∣ k → |k| < (p : ℤ) ^ 2 - 1 → k = 0 :=
    fun k h1 h2 => Int.eq_zero_of_abs_lt_dvd h1 h2
  interval_cases a <;> interval_cases a'
  · exfalso
    have := hz _ hk (by rw [abs_lt]; constructor <;> nlinarith)
    nlinarith
  · rw [← Int.natCast_dvd_natCast, hd]
    have h3 := (dvd_neg).mpr d1
    have e : -((p : ℤ) ^ 0 - (1 + t)) = t := by ring
    rw [e] at h3; exact h3
  · exfalso
    have := hz _ hk (by rw [abs_lt]; constructor <;> nlinarith)
    nlinarith
  · exfalso
    have := hz _ hk (by rw [abs_lt]; constructor <;> nlinarith)
    nlinarith

private lemma key3 (p t : ℕ) (hp : 2 ≤ p)
    (h1 : ∃ b : ℕ, b < 3 ∧ 1 + t ≡ p ^ b [MOD p ^ 3 - 1])
    (h2 : ∃ b : ℕ, b < 3 ∧ p ^ 2 + t ≡ p ^ b [MOD p ^ 3 - 1]) : p ^ 3 - 1 ∣ t := by
  obtain ⟨a, ha, h1⟩ := h1
  obtain ⟨a', ha', h2⟩ := h2
  have hd := cast3 p hp
  have d1 := Nat.modEq_iff_dvd.mp h1
  have d2 := Nat.modEq_iff_dvd.mp h2
  rw [hd] at d1 d2
  push_cast at d1 d2
  have hP : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have hk := dvd_sub d1 d2
  have hz : ∀ k : ℤ, ((p : ℤ) ^ 3 - 1) ∣ k → |k| < (p : ℤ) ^ 3 - 1 → k = 0 :=
    fun k h1 h2 => Int.eq_zero_of_abs_lt_dvd h1 h2
  have hA : 0 ≤ (p : ℤ) ^ 2 * ((p : ℤ) - 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have hB : 0 ≤ (p : ℤ) * ((p : ℤ) - 2) := mul_nonneg (by linarith) (by linarith)
  have hC : 0 < (p : ℤ) ^ 2 := by positivity
  interval_cases a <;> interval_cases a'
  all_goals first
    | (rw [← Int.natCast_dvd_natCast, hd]
       have h3 := (dvd_neg).mpr d1
       have e : -((p : ℤ) ^ 0 - (1 + t)) = t := by ring
       rw [e] at h3; exact h3)
    | (exfalso
       have := hz _ hk (by rw [abs_lt]; constructor <;> nlinarith)
       nlinarith)

private lemma period_iff (p : ℕ) (hp : 2 ≤ p) (t : ℕ) :
    (∀ x : ℕ, HoweLocal 3 p (x + t) ↔ HoweLocal 3 p x) ↔ (p + 1) * (p ^ 3 - 1) ∣ t := by
  have hd2 : p ^ 2 - 1 ∣ (p + 1) * (p ^ 3 - 1) := by
    rw [← lcm23 p hp]; exact Nat.dvd_lcm_left _ _
  have hd3 : p ^ 3 - 1 ∣ (p + 1) * (p ^ 3 - 1) := by
    rw [← lcm23 p hp]; exact Nat.dvd_lcm_right _ _
  constructor
  · intro h
    have hHL1 : HoweLocal 3 p 1 :=
      (local_iff p hp 1).mpr ⟨0, by norm_num, 0, by norm_num, by rw [pow_zero], by rw [pow_zero]⟩
    have hHLp : HoweLocal 3 p p :=
      (local_iff p hp p).mpr ⟨1, by norm_num, 1, by norm_num, by rw [pow_one], by rw [pow_one]⟩
    have hHLp2 : HoweLocal 3 p (p ^ 2) := by
      refine (local_iff p hp _).mpr ⟨0, by norm_num, 2, by norm_num, ?_, Nat.ModEq.refl _⟩
      have : p ^ 2 ≡ 1 [MOD p ^ 2 - 1] :=
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr dvd_rfl).symm
      rw [pow_zero]; exact this
    have e1 := (local_iff p hp _).mp ((h 1).mpr hHL1)
    have e2 := (local_iff p hp _).mp ((h p).mpr hHLp)
    have e3 := (local_iff p hp _).mp ((h (p ^ 2)).mpr hHLp2)
    obtain ⟨a1, ha1, b1, hb1, e1a, e1b⟩ := e1
    obtain ⟨a2, ha2, b2, hb2, e2a, e2b⟩ := e2
    obtain ⟨a3, ha3, b3, hb3, e3a, e3b⟩ := e3
    have hM2 : p ^ 2 - 1 ∣ t := key2 p t hp ⟨a1, ha1, e1a⟩ ⟨a2, ha2, e2a⟩
    have hM3 : p ^ 3 - 1 ∣ t := key3 p t hp ⟨b1, hb1, e1b⟩ ⟨b3, hb3, e3b⟩
    rw [← lcm23 p hp]
    exact Nat.lcm_dvd hM2 hM3
  · intro hdt x
    have h2 : p ^ 2 - 1 ∣ t := hd2.trans hdt
    have h3 : p ^ 3 - 1 ∣ t := hd3.trans hdt
    have m2 : x + t ≡ x [MOD p ^ 2 - 1] := by
      simpa using ((Nat.modEq_zero_iff_dvd.mpr h2).add_left x)
    have m3 : x + t ≡ x [MOD p ^ 3 - 1] := by
      simpa using ((Nat.modEq_zero_iff_dvd.mpr h3).add_left x)
    rw [local_iff p hp, local_iff p hp]
    constructor
    · rintro ⟨a, ha, b, hb, h1, h2⟩
      exact ⟨a, ha, b, hb, m2.symm.trans h1, m3.symm.trans h2⟩
    · rintro ⟨a, ha, b, hb, h1, h2⟩
      exact ⟨a, ha, b, hb, m2.trans h1, m3.trans h2⟩

private lemma lt_bounds (p : ℕ) (hp : 2 ≤ p) :
    (∀ a : ℕ, a < 2 → p ^ a < p ^ 2 - 1) ∧ (∀ b : ℕ, b < 3 → p ^ b < p ^ 3 - 1) := by
  have h2 : 4 ≤ p ^ 2 := by nlinarith
  have h1 : 2 * p ≤ p ^ 2 := by nlinarith
  have h3 : p ^ 2 * 2 ≤ p ^ 3 := by
    calc p ^ 2 * 2 ≤ p ^ 2 * p := Nat.mul_le_mul_left _ hp
      _ = p ^ 3 := (pow_succ p 2).symm
  constructor
  · intro a ha
    interval_cases a <;> (try simp only [pow_zero, pow_one]) <;> omega
  · intro b hb
    interval_cases b <;> (try simp only [pow_zero, pow_one]) <;> omega

private lemma exists_cls (p : ℕ) (hp : 2 ≤ p) (a b : ℕ) (ha : a < 2) (hb : b < 3) :
    ∃ x, x < (p + 1) * (p ^ 3 - 1) ∧ x ≡ p ^ a [MOD p ^ 2 - 1] ∧ x ≡ p ^ b [MOD p ^ 3 - 1] := by
  have hg : p ^ a ≡ p ^ b [MOD Nat.gcd (p ^ 2 - 1) (p ^ 3 - 1)] := by
    rw [gcd23 p hp]
    exact (pow_modeq_one p a (by omega)).trans (pow_modeq_one p b (by omega)).symm
  have hM2 : p ^ 2 - 1 ≠ 0 :=
    (lt_of_le_of_lt (Nat.zero_le _) ((lt_bounds p hp).1 0 (by norm_num))).ne'
  have hM3 : p ^ 3 - 1 ≠ 0 :=
    (lt_of_le_of_lt (Nat.zero_le _) ((lt_bounds p hp).2 0 (by norm_num))).ne'
  refine ⟨(Nat.chineseRemainder' hg).1, ?_, (Nat.chineseRemainder' hg).2.1,
    (Nat.chineseRemainder' hg).2.2⟩
  have := Nat.chineseRemainder'_lt_lcm hg hM2 hM3
  rwa [lcm23 p hp] at this

private lemma uniq (p : ℕ) (hp : 2 ≤ p) (x y : ℕ) (hx : x < (p + 1) * (p ^ 3 - 1))
    (hy : y < (p + 1) * (p ^ 3 - 1)) (h2 : x ≡ y [MOD p ^ 2 - 1]) (h3 : x ≡ y [MOD p ^ 3 - 1]) :
    x = y := by
  rcases le_total x y with h | h
  · have d2 := (Nat.modEq_iff_dvd' h).mp h2
    have d3 := (Nat.modEq_iff_dvd' h).mp h3
    have hN : (p + 1) * (p ^ 3 - 1) ∣ y - x := by
      rw [← lcm23 p hp]; exact Nat.lcm_dvd d2 d3
    have := Nat.eq_zero_of_dvd_of_lt hN (by omega)
    omega
  · have d2 := (Nat.modEq_iff_dvd' h).mp h2.symm
    have d3 := (Nat.modEq_iff_dvd' h).mp h3.symm
    have hN : (p + 1) * (p ^ 3 - 1) ∣ x - y := by
      rw [← lcm23 p hp]; exact Nat.lcm_dvd d2 d3
    have := Nat.eq_zero_of_dvd_of_lt hN (by omega)
    omega

private lemma count (p : ℕ) (hp : 2 ≤ p) :
    {x : ℕ | x < (p + 1) * (p ^ 3 - 1) ∧ HoweLocal 3 p x}.ncard = 6 := by
  have hex : ∀ ab : ℕ × ℕ, ∃ x, ab.1 < 2 → ab.2 < 3 →
      x < (p + 1) * (p ^ 3 - 1) ∧ x ≡ p ^ ab.1 [MOD p ^ 2 - 1] ∧ x ≡ p ^ ab.2 [MOD p ^ 3 - 1] := by
    intro ab
    by_cases h : ab.1 < 2 ∧ ab.2 < 3
    · obtain ⟨x, hx⟩ := exists_cls p hp ab.1 ab.2 h.1 h.2
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Φ hΦ using hex
  have hS : {x : ℕ | x < (p + 1) * (p ^ 3 - 1) ∧ HoweLocal 3 p x} =
      ((Finset.range 2 ×ˢ Finset.range 3).image Φ : Finset ℕ) := by
    ext x
    simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨hx, hl⟩
      obtain ⟨a, ha, b, hb, h2, h3⟩ := (local_iff p hp x).mp hl
      refine ⟨(a, b), ⟨ha, hb⟩, ?_⟩
      obtain ⟨h0, h2', h3'⟩ := hΦ (a, b) ha hb
      exact uniq p hp _ _ h0 hx (h2'.trans h2.symm) (h3'.trans h3.symm)
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      obtain ⟨h0, h2', h3'⟩ := hΦ (a, b) ha hb
      exact ⟨h0, (local_iff p hp _).mpr ⟨a, ha, b, hb, h2', h3'⟩⟩
  rw [hS, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_product]
  · simp
  · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hab hab'
    obtain ⟨_, h2, h3⟩ := hΦ (a, b) hab.1 hab.2
    obtain ⟨_, h2', h3'⟩ := hΦ (a', b') hab'.1 hab'.2
    try dsimp only at h2 h3 h2' h3'
    rw [heq] at h2 h3
    have e2 : p ^ a ≡ p ^ a' [MOD p ^ 2 - 1] := h2.symm.trans h2'
    have e3 : p ^ b ≡ p ^ b' [MOD p ^ 3 - 1] := h3.symm.trans h3'
    unfold Nat.ModEq at e2 e3
    rw [Nat.mod_eq_of_lt ((lt_bounds p hp).1 a hab.1),
      Nat.mod_eq_of_lt ((lt_bounds p hp).1 a' hab'.1)] at e2
    rw [Nat.mod_eq_of_lt ((lt_bounds p hp).2 b hab.2),
      Nat.mod_eq_of_lt ((lt_bounds p hp).2 b' hab'.2)] at e3
    exact Prod.ext (Nat.pow_right_injective hp e2) (Nat.pow_right_injective hp e3)

end P210aLoc

theorem _root_.P2MRelease.sol_HigherCarmichael_local_condition_order_three (p : ℕ) (hp : p.Prime) :
    (Nat.lcm (p - 1) (Nat.lcm (p ^ 2 - 1) (p ^ 3 - 1)) = (p + 1) * (p ^ 3 - 1) ∧
      HigherCarmichael.howeModulus 3 p = (p + 1) * (p ^ 3 - 1)) ∧
    (∀ n : ℕ, HigherCarmichael.HoweLocal 3 p n ↔
      ∃ a : ℕ, a < 2 ∧ ∃ b : ℕ, b < 3 ∧ n ≡ p ^ a [MOD p ^ 2 - 1] ∧ n ≡ p ^ b [MOD p ^ 3 - 1]) ∧
    {x : ℕ | x < (p + 1) * (p ^ 3 - 1) ∧ HigherCarmichael.HoweLocal 3 p x}.ncard = 6 ∧
    (∀ t : ℕ, (∀ x : ℕ, HigherCarmichael.HoweLocal 3 p (x + t) ↔ HigherCarmichael.HoweLocal 3 p x) ↔
      (p + 1) * (p ^ 3 - 1) ∣ t) := by
  have hp2 := hp.two_le
  exact ⟨⟨P210aLoc.lcm_clause p hp2, P210aLoc.howe_clause p hp2⟩, P210aLoc.local_iff p hp2,
    P210aLoc.count p hp2, P210aLoc.period_iff p hp2⟩
