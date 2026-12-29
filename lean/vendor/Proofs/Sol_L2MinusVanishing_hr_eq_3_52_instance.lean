/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.hr_eq_3_52_instance`, Prove2Me theorem cf027112-cdbd-599c-8661-9582af29d4d5
  https://prove2.me/theorems/cf027112-cdbd-599c-8661-9582af29d4d5
Submission 7f03ec8a-a665-4b64-be18-d85077124cf6 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:56 UTC.
Statement by vincentmele, published 2026-12-26 20:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_hr_eq_3_52_instance`;
  18 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

namespace P245E52

/-- square roots of one modulo `d` -/
private abbrev Roots (d : ℕ) : Type := {x : ZMod d // x ^ 2 = 1}

private lemma card_roots_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : Nat.Coprime m n) :
    Nat.card (Roots (m * n)) = Nat.card (Roots m) * Nat.card (Roots n) := by
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  let e := ZMod.chineseRemainder h
  have : Roots (m * n) ≃ Roots m × Roots n := by
    refine (e.toEquiv.subtypeEquiv (p := fun x : ZMod (m * n) => x ^ 2 = 1)
      (q := fun y : ZMod m × ZMod n => y.1 ^ 2 = 1 ∧ y.2 ^ 2 = 1) ?_).trans
      (Equiv.subtypeProdEquivProd (p := fun x : ZMod m => x ^ 2 = 1) (q := fun y : ZMod n => y ^ 2 = 1))
    intro x
    simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    constructor
    · intro hx
      have := congrArg e hx
      rw [map_pow, map_one] at this
      exact ⟨by simpa using congrArg Prod.fst this, by simpa using congrArg Prod.snd this⟩
    · rintro ⟨h1, h2⟩
      exact e.injective (by rw [map_pow, map_one]; exact Prod.ext (by simpa using h1) (by simpa using h2))
  rw [Nat.card_congr this, Nat.card_prod]

private lemma card_roots_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : Nat.card (Roots p) = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : (1 : ZMod p) ≠ -1 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = -1 + 1 := by rw [← h]
          _ = 0 := by ring
      simpa [one_add_one_eq_two] using this
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
    exact h2 this
  have e : Roots p ≃ ({1, -1} : Finset (ZMod p)) := by
    refine Equiv.subtypeEquivRight ?_
    intro x
    rw [sq, mul_self_eq_one_iff]
    simp
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_pair hne]

private lemma card_roots_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2) :
    Nat.card (Roots (∏ p ∈ s, p)) = 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    have : Unique (Roots 1) := ⟨⟨⟨0, Subsingleton.elim _ _⟩⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Nat.card_unique
  | insert a s ha ih =>
    have hs' : ∀ p ∈ s, p.Prime ∧ p ≠ 2 := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hsa := hs a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, card_roots_mul hsa.1.ne_zero
      (Finset.prod_ne_zero_iff.2 fun p hp => (hs' p hp).1.ne_zero), ih hs', card_roots_prime hsa.1 hsa.2,
      Finset.card_insert_of_notMem ha]
    · ring
    · exact Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hsa.1 (hs' p hp).1).2 (fun h => ha (h ▸ hp))

private lemma card_roots_sqfree (d : ℕ) (hd : Squarefree d) (hodd : Odd d) :
    Nat.card (Roots d) = 2 ^ d.primeFactors.card := by
  have := card_roots_prod d.primeFactors (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, fun h2 => by
      have := Nat.dvd_of_mem_primeFactors hp
      rw [h2] at this
      exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 this)⟩)
  rwa [Nat.prod_primeFactors_of_squarefree hd] at this

/-- residues modulo `4 d` that are `3` mod `4` with square `1` mod `d` -/
private def Tset (d : ℕ) : Finset ℕ := (Finset.range (4 * d)).filter fun a => a % 4 = 3 ∧ ((a : ZMod d) ^ 2 = 1)

private lemma card_Tset (d : ℕ) (hd : 0 < d) (hodd : Odd d) : (Tset d).card = Nat.card (Roots d) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hcop : Nat.Coprime 4 d := by
    have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hodd)
    simpa using this
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun a _ => (a : ZMod d)) ?_ ?_ ?_
  · intro a ha
    simp only [Tset, Finset.mem_filter] at ha
    simp [ha.2.2]
  · intro a ha b hb hab
    simp only [Tset, Finset.mem_filter, Finset.mem_range] at ha hb
    have h1 : a ≡ b [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).1 hab
    have h2 : a ≡ b [MOD 4] := by unfold Nat.ModEq; omega
    have h3 : a ≡ b [MOD 4 * d] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h2, h1⟩
    exact Nat.ModEq.eq_of_lt_of_lt h3 ha.1 hb.1
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨k, hk4, hkd⟩ := Nat.chineseRemainder hcop 3 x.val
    refine ⟨k % (4 * d), ?_, ?_⟩
    · simp only [Tset, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by omega), ?_, ?_⟩
      · rw [Nat.mod_mod_of_dvd _ (by omega : 4 ∣ 4 * d)]
        exact hk4
      · have : ((k % (4 * d) : ℕ) : ZMod d) = (k : ZMod d) := by
          rw [ZMod.natCast_eq_natCast_iff]
          exact (Nat.mod_modEq k (4 * d)).of_mul_left 4
        rw [this, (ZMod.natCast_eq_natCast_iff _ _ _).2 hkd, ZMod.natCast_zmod_val]
        exact hx
    · show (((k % (4 * d) : ℕ)) : ZMod d) = x
      have : ((k % (4 * d) : ℕ) : ZMod d) = (k : ZMod d) := by
        rw [ZMod.natCast_eq_natCast_iff]
        exact (Nat.mod_modEq k (4 * d)).of_mul_left 4
      rw [this, (ZMod.natCast_eq_natCast_iff _ _ _).2 hkd, ZMod.natCast_zmod_val]

private lemma li_nonneg {y : ℝ} (hy : 2 ≤ y) : 0 ≤ li y := by
  unfold li
  apply intervalIntegral.integral_nonneg hy
  intro s hs
  have : 0 ≤ Real.log s := Real.log_nonneg (by linarith [hs.1])
  positivity

private lemma li_le {y : ℝ} (hy : 2 ≤ y) : li y ≤ y / Real.log 2 := by
  unfold li
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc ∫ t in (2 : ℝ)..y, 1 / Real.log t ≤ ∫ t in (2 : ℝ)..y, 1 / Real.log 2 := by
        apply intervalIntegral.integral_mono_on hy
        · apply ContinuousOn.intervalIntegrable
          apply ContinuousOn.div continuousOn_const (Real.continuousOn_log.mono ?_)
          · intro t ht
            rw [Set.uIcc_of_le hy] at ht
            exact (Real.log_pos (by linarith [ht.1])).ne'
          · intro t ht
            rw [Set.uIcc_of_le hy] at ht
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            linarith [ht.1]
        · exact intervalIntegrable_const
        · intro t ht
          apply one_div_le_one_div_of_le hl
          exact Real.log_le_log (by norm_num) ht.1
    _ = (y - 2) / Real.log 2 := by simp [div_eq_mul_inv]
    _ ≤ y / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ hl.le
        linarith

private lemma piAP_le {y : ℝ} (hy : 0 ≤ y) (q : ℕ) (a : ℤ) : (piAP y q a : ℝ) ≤ y := by
  unfold piAP
  calc ((Finset.filter _ (Finset.Icc 1 ⌊y⌋₊)).card : ℝ) ≤ ((Finset.Icc 1 ⌊y⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
    _ = (⌊y⌋₊ : ℝ) := by simp
    _ ≤ y := Nat.floor_le hy

private lemma Ebv_bdd (t : ℝ) (q : ℕ) (hq : 0 < q) :
    BddAbove ((fun yl : ℝ × ℕ => |(piAP yl.1 q yl.2 : ℝ) - li yl.1 / (Nat.totient q : ℝ)|) ''
      {yl : ℝ × ℕ | 2 ≤ yl.1 ∧ yl.1 ≤ t ∧ yl.2 < q ∧ Nat.Coprime yl.2 q}) := by
  refine ⟨t + t / Real.log 2, ?_⟩
  rintro _ ⟨⟨y, l⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
  have hphi : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.2 hq
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hli0 := li_nonneg h1
  have hli := li_le h1
  have hp0 : (0 : ℝ) ≤ piAP y q l := Nat.cast_nonneg _
  have hp := piAP_le (by linarith : 0 ≤ y) q l
  have : li y / (Nat.totient q : ℝ) ≤ li y := div_le_self hli0 hphi
  have hy : y / Real.log 2 ≤ t / Real.log 2 := div_le_div_of_nonneg_right h2 hl.le
  have : 0 ≤ li y / (Nat.totient q : ℝ) := by positivity
  simp only
  rw [abs_le]
  constructor <;> nlinarith

private lemma le_Ebv (t : ℝ) (ht : 2 ≤ t) (q a : ℕ) (hq : 0 < q) (ha : a < q) (hc : Nat.Coprime a q) :
    |(piAP t q a : ℝ) - li t / (Nat.totient q : ℝ)| ≤ Ebv t q := by
  unfold Ebv
  apply le_csSup (Ebv_bdd t q hq)
  exact ⟨(t, a), ⟨ht, le_rfl, ha, hc⟩, rfl⟩

private lemma dvd_iff_zmod (d p : ℕ) : (d : ℤ) ∣ (p : ℤ) ^ 2 - 1 ↔ (p : ZMod d) ^ 2 = 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero

private lemma multCount_eq (t : ℝ) (d : ℕ) :
    multCount (shiftedSeq t) d =
      ((Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ (p : ZMod d) ^ 2 = 1).card := by
  classical
  unfold multCount shiftedSeq
  rw [Multiset.filter_map, Multiset.card_map]
  have : ((Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ (p : ZMod d) ^ 2 = 1) =
      ((Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ p % 4 = 3).filter
        (fun p : ℕ => (d : ℤ) ∣ (p : ℤ) ^ 2 - 1) := by
    ext p
    simp only [Finset.mem_filter, dvd_iff_zmod]
    tauto
  rw [this]
  rfl

private lemma fiber_eq (t : ℝ) (d : ℕ) (a : ℕ) (ha : a ∈ Tset d) :
    ((Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ (p : ZMod d) ^ 2 = 1).filter
        (fun p : ℕ => p % (4 * d) = a) =
      (Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD ((4 * d : ℕ) : ℤ)] := by
  simp only [Tset, Finset.mem_filter, Finset.mem_range] at ha
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp, hpr, _, _⟩, hmod⟩
    refine ⟨hp, hpr, ?_⟩
    rw [Int.natCast_modEq_iff]
    unfold Nat.ModEq
    rw [hmod, Nat.mod_eq_of_lt ha.1]
  · rintro ⟨hp, hpr, hmod⟩
    rw [Int.natCast_modEq_iff] at hmod
    unfold Nat.ModEq at hmod
    rw [Nat.mod_eq_of_lt ha.1] at hmod
    refine ⟨⟨hp, hpr, ?_, ?_⟩, hmod⟩
    · rw [← Nat.mod_mod_of_dvd p (by omega : 4 ∣ 4 * d), hmod]; exact ha.2.1
    · have : (p : ZMod d) = (a : ZMod d) := by
        rw [ZMod.natCast_eq_natCast_iff]
        have : p ≡ a [MOD 4 * d] := by unfold Nat.ModEq; rw [hmod, Nat.mod_eq_of_lt ha.1]
        exact this.of_mul_left 4
      rw [this]; exact ha.2.2

private lemma count_eq_sum (t : ℝ) (d : ℕ) (hd : 0 < d) :
    (((Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ (p : ZMod d) ^ 2 = 1).card : ℝ) =
      ∑ a ∈ Tset d, (piAP t (4 * d) a : ℝ) := by
  have hmap : ∀ p ∈ ((Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ (p : ZMod d) ^ 2 = 1),
      p % (4 * d) ∈ Tset d := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨_, hpr, h4, hsq⟩ := hp
    simp only [Tset, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by omega), ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ (by omega : 4 ∣ 4 * d)]; exact h4
    · have : ((p % (4 * d) : ℕ) : ZMod d) = (p : ZMod d) := by
        rw [ZMod.natCast_eq_natCast_iff]
        exact (Nat.mod_modEq p (4 * d)).of_mul_left 4
      rw [this]; exact hsq
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [fiber_eq t d a ha]
  rfl

private lemma sieve_pre (d : ℕ) (hd : Squarefree d) (hd6 : Nat.Coprime d 6) :
    omegaSq omegaShifted d / d = (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) := by
  have hd0 : 0 < d := hd.ne_zero.bot_lt
  have h5 : ∀ ℓ ∈ d.primeFactors, 5 ≤ ℓ := by
    intro ℓ hℓ
    have hp := Nat.prime_of_mem_primeFactors hℓ
    have hdv := Nat.dvd_of_mem_primeFactors hℓ
    have h2 : ℓ ≠ 2 := by
      rintro rfl
      have := Nat.dvd_gcd hdv (by norm_num : 2 ∣ 6)
      rw [hd6] at this; omega
    have h3 : ℓ ≠ 3 := by
      rintro rfl
      have := Nat.dvd_gcd hdv (by norm_num : 3 ∣ 6)
      rw [hd6] at this; omega
    have := hp.two_le
    have h4 : ℓ ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
    omega
  have hφ : (Nat.totient d : ℝ) = ∏ ℓ ∈ d.primeFactors, ((ℓ : ℝ) - 1) := by
    have h := Nat.totient_mul_prod_primeFactors d
    rw [Nat.prod_primeFactors_of_squarefree hd] at h
    have : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) := by
      have := Nat.eq_of_mul_eq_mul_left hd0 (by rw [mul_comm, h] : d * Nat.totient d = d * ∏ p ∈ d.primeFactors, (p - 1))
      exact this
    rw [this]
    push_cast
    refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hℓ).one_le]
    simp
  have hdR : (d : ℝ) = ∏ ℓ ∈ d.primeFactors, (ℓ : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
    push_cast; rfl
  unfold omegaSq
  have hω : ∏ p ∈ d.primeFactors, omegaShifted p = ∏ ℓ ∈ d.primeFactors, (2 * (ℓ : ℝ) / ((ℓ : ℝ) - 1)) :=
    Finset.prod_congr rfl fun ℓ hℓ => by simp [omegaShifted, h5 ℓ hℓ]
  rw [hω, hφ, hdR, ← Finset.prod_div_distrib]
  have : (2 : ℝ) ^ d.primeFactors.card = ∏ ℓ ∈ d.primeFactors, (2 : ℝ) := by simp
  rw [this, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun ℓ hℓ => ?_
  have h5' : (5 : ℝ) ≤ ℓ := by exact_mod_cast h5 ℓ hℓ
  have : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  have : (ℓ : ℝ) ≠ 0 := by linarith
  field_simp

private lemma Tset_coprime (d a : ℕ) (hd : 0 < d) (ha : a ∈ Tset d) : a < 4 * d ∧ Nat.Coprime a (4 * d) := by
  simp only [Tset, Finset.mem_filter, Finset.mem_range] at ha
  refine ⟨ha.1, Nat.Coprime.mul_right ?_ ?_⟩
  · have : Odd a := by rw [Nat.odd_iff]; omega
    have := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 this)
    simpa using this
  · rw [← ZMod.isUnit_iff_coprime]
    exact IsUnit.of_mul_eq_one (a : ZMod d) (by rw [← sq]; exact ha.2.2)

end P245E52

open P245E52 in
theorem _root_.P2MRelease.sol_L2MinusVanishing_hr_eq_3_52_instance (t : ℝ) (ht : 2 ≤ t) (d : ℕ) (hd : Squarefree d) (hd6 : Nat.Coprime d 6) :
    |sieveRem (shiftedSeq t) omegaShifted (li t / 2) d| ≤
      (2 : ℝ) ^ d.primeFactors.card * (Ebv t (4 * d) + 1) := by
  have hd0 : 0 < d := hd.ne_zero.bot_lt
  have hodd : Odd d := Nat.coprime_two_right.1 (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 6) hd6)
  have hcop4 : Nat.Coprime 4 d := by
    have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hodd)
    simpa using this
  have hT : ((Tset d).card : ℝ) = (2 : ℝ) ^ d.primeFactors.card := by
    rw [card_Tset d hd0 hodd, card_roots_sqfree d hd hodd]; push_cast; rfl
  have hφ4 : (Nat.totient (4 * d) : ℝ) = 2 * (Nat.totient d : ℝ) := by
    rw [Nat.totient_mul hcop4]
    have : Nat.totient 4 = 2 := by decide
    rw [this]; push_cast; rfl
  have hφpos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd0
  unfold sieveRem
  rw [multCount_eq, count_eq_sum t d hd0, sieve_pre d hd hd6]
  have hE0 : 0 ≤ Ebv t (4 * d) := by
    have hne : (Tset d).Nonempty := by
      rw [← Finset.card_pos, card_Tset d hd0 hodd, card_roots_sqfree d hd hodd]; positivity
    obtain ⟨a, ha⟩ := hne
    obtain ⟨h1, h2⟩ := Tset_coprime d a hd0 ha
    exact (abs_nonneg _).trans (le_Ebv t ht (4 * d) a (by omega) h1 h2)
  have key : ∑ a ∈ Tset d, (piAP t (4 * d) a : ℝ) - (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) * (li t / 2) =
      ∑ a ∈ Tset d, ((piAP t (4 * d) a : ℝ) - li t / (Nat.totient (4 * d) : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hT, hφ4]
    congr 1
    field_simp
  rw [key]
  calc |∑ a ∈ Tset d, ((piAP t (4 * d) a : ℝ) - li t / (Nat.totient (4 * d) : ℝ))|
      ≤ ∑ a ∈ Tset d, |(piAP t (4 * d) a : ℝ) - li t / (Nat.totient (4 * d) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Tset d, Ebv t (4 * d) := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨h1, h2⟩ := Tset_coprime d a hd0 ha
        exact le_Ebv t ht (4 * d) a (by omega) h1 h2
    _ = (2 : ℝ) ^ d.primeFactors.card * Ebv t (4 * d) := by
        rw [Finset.sum_const, nsmul_eq_mul, hT]
    _ ≤ (2 : ℝ) ^ d.primeFactors.card * (Ebv t (4 * d) + 1) := by
        have : (0 : ℝ) < (2 : ℝ) ^ d.primeFactors.card := by positivity
        nlinarith
