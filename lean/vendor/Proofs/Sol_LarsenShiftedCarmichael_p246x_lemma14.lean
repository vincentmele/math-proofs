/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246x_lemma14`, Prove2Me theorem 9e5ce060-4afa-5583-9456-47b0f1aedbc6
  https://prove2.me/theorems/9e5ce060-4afa-5583-9456-47b0f1aedbc6
Submission 135d574b-c455-41e3-8389-08f89481c883 by vincentmele,
  submitted 2026-12-30 00:35 UTC, accepted 2026-12-30 00:37 UTC.
Statement by vincentmele, published 2026-12-30 00:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 00:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_lemma14`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
Larsen's Lemma 14 (the larger sieve) with an explicit constant. For each modulus `k`,
`∑_{a < k} #{b ∈ B : b ≡ a (k)}² = #{(b, b') ∈ B² : b ≡ b' (k)}`; the diagonal gives `|K||B|`. For `b ≠ b'` the
moduli `k ∈ K` with `k ∣ |b - b'|` are even with `k / 2` a divisor of `|b - b'| / 2` all of whose prime factors exceed
`z`; a number `N ≥ 1` has at most `N ^ c` such divisors, `c = log 2 / log z` (induction: removing one prime `p > z`
at most halves the count and divides `N ^ c` by `p ^ c ≥ 2`). So each pair contributes at most `Bb ^ c`.
-/

open LarsenShiftedCarmichael Finset

namespace P246xL14

/-- The divisors of `N` all of whose prime factors exceed `z`. -/
private noncomputable def rough (z : ℝ) (N : ℕ) : Finset ℕ :=
  by classical exact (Nat.divisors N).filter fun d => ∀ p : ℕ, p.Prime → p ∣ d → z < p

private lemma two_le_rpow (z : ℝ) (hz : 1 < z) (p : ℕ) (hp : z < p) :
    (2 : ℝ) ≤ (p : ℝ) ^ (Real.log 2 / Real.log z) := by
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hc : 0 ≤ Real.log 2 / Real.log z := div_nonneg (Real.log_nonneg (by norm_num)) hlogz.le
  have hzc : z ^ (Real.log 2 / Real.log z) = 2 := by
    rw [Real.rpow_def_of_pos hz0, mul_div_cancel₀ _ hlogz.ne', Real.exp_log (by norm_num)]
  calc (2 : ℝ) = z ^ (Real.log 2 / Real.log z) := hzc.symm
    _ ≤ (p : ℝ) ^ (Real.log 2 / Real.log z) := Real.rpow_le_rpow hz0.le hp.le hc

private lemma card_rough_le (z : ℝ) (hz : 1 < z) :
    ∀ N : ℕ, 1 ≤ N → ((rough z N).card : ℝ) ≤ (N : ℝ) ^ (Real.log 2 / Real.log z) := by
  classical
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hc : 0 ≤ Real.log 2 / Real.log z := div_nonneg (Real.log_nonneg (by norm_num)) hlogz.le
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases hex : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ z < p
    · obtain ⟨p, hp, hpN, hzp⟩ := hex
      obtain ⟨M, rfl⟩ := hpN
      have hM : 1 ≤ M := by
        rcases Nat.eq_zero_or_pos M with h | h
        · rw [h, mul_zero] at hN; omega
        · exact h
      have hMlt : M < p * M := by
        have := hp.two_le; nlinarith
      have ihM := ih M hMlt hM
      -- rough (p M) ⊆ rough M ∪ (rough M).image (p * ·)
      have hsub : rough z (p * M) ⊆ rough z M ∪ (rough z M).image (fun e => p * e) := by
        intro d hd
        simp only [rough, mem_filter, Nat.mem_divisors] at hd
        obtain ⟨⟨hdN, hN0⟩, hdr⟩ := hd
        have hM0 : M ≠ 0 := by omega
        by_cases hpd : p ∣ d
        · obtain ⟨e, rfl⟩ := hpd
          apply mem_union_right
          rw [mem_image]
          refine ⟨e, ?_, rfl⟩
          simp only [rough, mem_filter, Nat.mem_divisors]
          refine ⟨⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hdN, hM0⟩, ?_⟩
          intro q hq hqe
          exact hdr q hq (Dvd.dvd.mul_left hqe p)
        · apply mem_union_left
          simp only [rough, mem_filter, Nat.mem_divisors]
          refine ⟨⟨?_, hM0⟩, hdr⟩
          have hcop : Nat.Coprime d p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd))
          exact hcop.dvd_of_dvd_mul_left hdN
      have hcard : ((rough z (p * M)).card : ℝ) ≤ 2 * ((rough z M).card : ℝ) := by
        have h1 := card_le_card hsub
        have h2 := card_union_le (rough z M) ((rough z M).image (fun e => p * e))
        have h3 : ((rough z M).image (fun e => p * e)).card ≤ (rough z M).card := card_image_le
        have : (rough z (p * M)).card ≤ 2 * (rough z M).card := by omega
        exact_mod_cast this
      have hpc := two_le_rpow z hz p hzp
      have hMc : (0 : ℝ) ≤ (M : ℝ) ^ (Real.log 2 / Real.log z) := by positivity
      calc ((rough z (p * M)).card : ℝ) ≤ 2 * ((rough z M).card : ℝ) := hcard
        _ ≤ 2 * (M : ℝ) ^ (Real.log 2 / Real.log z) := by linarith
        _ ≤ (p : ℝ) ^ (Real.log 2 / Real.log z) * (M : ℝ) ^ (Real.log 2 / Real.log z) := by nlinarith
        _ = ((p * M : ℕ) : ℝ) ^ (Real.log 2 / Real.log z) := by
          rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    · push Not at hex
      have hsub : rough z N ⊆ {1} := by
        intro d hd
        simp only [rough, mem_filter, Nat.mem_divisors] at hd
        obtain ⟨⟨hdN, _⟩, hdr⟩ := hd
        rw [mem_singleton]
        by_contra hd1
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
        have h1 := hdr q hq hqd
        have h2 := hex q hq (hqd.trans hdN)
        linarith
      have h1 : ((rough z N).card : ℝ) ≤ 1 := by
        have := card_le_card hsub
        rw [card_singleton] at this
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (Real.log 2 / Real.log z) :=
        Real.one_le_rpow (by exact_mod_cast hN) hc
      linarith

/-- For `b ≠ b'` in `(0, Bb)`, at most `Bb ^ c` moduli `k ∈ K` have `b ≡ b' (mod k)`. -/
private lemma card_moduli_le (z : ℝ) (hz : 1 < z) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k ∧ Even k ∧ ∀ p : ℕ, p.Prime → p ∣ k / 2 → z < p)
    (Bb : ℝ) (b b' : ℕ) (hb : 0 < b ∧ (b : ℝ) < Bb) (hb' : 0 < b' ∧ (b' : ℝ) < Bb) (hne : b ≠ b') :
    ((K.filter fun k => b % k = b' % k).card : ℝ) ≤ Bb ^ (Real.log 2 / Real.log z) := by
  classical
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hc : 0 ≤ Real.log 2 / Real.log z := div_nonneg (Real.log_nonneg (by norm_num)) hlogz.le
  -- n = |b - b'|
  set n := if b ≤ b' then b' - b else b - b' with hn
  have hnpos : 0 < n := by rw [hn]; split_ifs <;> omega
  have hnlt : (n : ℝ) < Bb := by
    rw [hn]; split_ifs with h
    · have : ((b' - b : ℕ) : ℝ) ≤ b' := by exact_mod_cast Nat.sub_le b' b
      linarith
    · have : ((b - b' : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b b'
      linarith
  have hdvd : ∀ k ∈ K.filter (fun k => b % k = b' % k), k ∣ n := by
    intro k hk
    rw [mem_filter] at hk
    have hmod : b ≡ b' [MOD k] := hk.2
    rw [hn]; split_ifs with h
    · exact (Nat.modEq_iff_dvd' h).mp hmod
    · exact (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  -- the map k ↦ k / 2 into rough z (n / 2)
  have hmaps : ∀ k ∈ K.filter (fun k => b % k = b' % k), k / 2 ∈ rough z (n / 2) := by
    intro k hk
    have hkK := (mem_filter.mp hk).1
    obtain ⟨hk0, ⟨t, ht⟩, hkr⟩ := hK k hkK
    obtain ⟨u, hu⟩ := hdvd k hk
    simp only [rough, mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, ?_⟩, hkr⟩
    · refine ⟨u, ?_⟩
      rw [hu, ht]
      have e1 : (t + t) / 2 = t := by omega
      have e2 : (t + t) * u / 2 = t * u := by
        rw [show (t + t) * u = 2 * (t * u) by ring]
        exact Nat.mul_div_cancel_left _ two_pos
      rw [e1, e2]
    · have hkn : k ≤ n := Nat.le_of_dvd hnpos (hdvd k hk)
      omega
  have hinj : Set.InjOn (fun k => k / 2) (K.filter (fun k => b % k = b' % k) : Set ℕ) := by
    intro k hk k' hk' hkk
    simp only [coe_filter, Set.mem_setOf_eq] at hk hk'
    obtain ⟨_, ⟨t, ht⟩, _⟩ := hK k hk.1
    obtain ⟨_, ⟨t', ht'⟩, _⟩ := hK k' hk'.1
    simp only at hkk
    rw [ht, ht'] at hkk ⊢
    omega
  have h1 := card_le_card_of_injOn (fun k => k / 2) hmaps hinj
  have hn2 : 1 ≤ n / 2 ∨ n / 2 = 0 := by omega
  rcases hn2 with hn2 | hn2
  · have h2 := card_rough_le z hz (n / 2) hn2
    have h3 : ((n / 2 : ℕ) : ℝ) ^ (Real.log 2 / Real.log z) ≤ Bb ^ (Real.log 2 / Real.log z) := by
      apply Real.rpow_le_rpow (by positivity) _ hc
      have : ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
      linarith
    calc ((K.filter fun k => b % k = b' % k).card : ℝ) ≤ ((rough z (n / 2)).card : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2
      _ ≤ _ := h3
  · have : rough z (n / 2) = ∅ := by
      rw [hn2]; simp [rough]
    rw [this, card_empty] at h1
    have h0 : (K.filter fun k => b % k = b' % k).card = 0 := by omega
    rw [h0, Nat.cast_zero]
    have hBb : 0 < Bb := by
      have : (0 : ℝ) < b := by exact_mod_cast hb.1
      linarith [hb.2]
    positivity

/-- `∑_{a < k} #{b : b % k = a}² = #{(b, b') : b % k = b' % k}`, written as a double sum. -/
private lemma sum_sq_eq (k : ℕ) (hk : 0 < k) (B : Finset ℕ) :
    ∑ a ∈ Finset.range k, (((B.filter fun b => b % k = a).card : ℕ) : ℝ) ^ 2 =
      ∑ b ∈ B, ∑ b' ∈ B, (if b % k = b' % k then (1 : ℝ) else 0) := by
  classical
  have h1 : ∀ a ∈ Finset.range k, (((B.filter fun b => b % k = a).card : ℕ) : ℝ) ^ 2 =
      ∑ b ∈ B, ∑ b' ∈ B, ((if b % k = a then (1 : ℝ) else 0) * (if b' % k = a then (1 : ℝ) else 0)) := by
    intro a _
    rw [sq, card_filter, Nat.cast_sum, sum_mul_sum]
    apply sum_congr rfl; intro b _; apply sum_congr rfl; intro b' _
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  apply sum_congr rfl; intro b _
  rw [sum_comm]
  apply sum_congr rfl; intro b' _
  have hb : b % k ∈ Finset.range k := mem_range.mpr (Nat.mod_lt b hk)
  rw [Finset.sum_eq_single (b % k)]
  · by_cases h : b % k = b' % k
    · simp [h]
    · simp [h, Ne.symm h]
  · intro a _ ha
    simp [Ne.symm ha]
  · intro h; exact absurd hb h

end P246xL14

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_lemma14 (z : ℝ) (hz : 1 < z) (K B : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k ∧ Even k ∧ ∀ p : ℕ, p.Prime → p ∣ k / 2 → z < p)
    (Bb : ℝ) (hB : ∀ b ∈ B, 0 < b ∧ (b : ℝ) < Bb) :
    ∑ k ∈ K, ∑ a ∈ Finset.range k, (((B.filter fun b => b % k = a).card : ℕ) : ℝ) ^ 2 ≤
      (K.card : ℝ) * B.card + Bb ^ (Real.log 2 / Real.log z) * (B.card : ℝ) ^ 2 := by
  set c := Real.log 2 / Real.log z with hcdef
  -- rewrite each inner sum as a double sum over pairs
  have h1 : ∀ k ∈ K, ∑ a ∈ Finset.range k, (((B.filter fun b => b % k = a).card : ℕ) : ℝ) ^ 2 =
      ∑ b ∈ B, ∑ b' ∈ B, (if b % k = b' % k then (1 : ℝ) else 0) :=
    fun k hk => P246xL14.sum_sq_eq k (hK k hk).1 B
  rw [sum_congr rfl h1]
  -- swap the sums: ∑_k ∑_b ∑_b' = ∑_b ∑_b' #{k}
  rw [sum_comm]
  have h2 : ∀ b ∈ B, ∑ k ∈ K, ∑ b' ∈ B, (if b % k = b' % k then (1 : ℝ) else 0) ≤
      (K.card : ℝ) + (B.card : ℝ) * Bb ^ c := by
    intro b hb
    rw [sum_comm]
    have hsplit := Finset.add_sum_erase B
      (fun b' => ∑ k ∈ K, (if b % k = b' % k then (1 : ℝ) else 0)) hb
    simp only at hsplit
    rw [← hsplit]
    have hdiag : ∑ k ∈ K, (if True then (1 : ℝ) else 0) = K.card := by simp
    rw [hdiag]
    have hoff : ∑ b' ∈ B.erase b, ∑ k ∈ K, (if b % k = b' % k then (1 : ℝ) else 0) ≤
        ∑ b' ∈ B.erase b, Bb ^ c := by
      apply sum_le_sum
      intro b' hb'
      have hb'B := mem_of_mem_erase hb'
      have hne : b ≠ b' := (ne_of_mem_erase hb').symm
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact P246xL14.card_moduli_le z hz K hK Bb b b' (hB b hb) (hB b' hb'B) hne
    have hBb : 0 < Bb := by
      have : (0 : ℝ) < b := by exact_mod_cast (hB b hb).1
      linarith [(hB b hb).2]
    have hcnn : 0 ≤ Bb ^ c := Real.rpow_nonneg hBb.le c
    rw [sum_const, nsmul_eq_mul] at hoff
    have hle : ((B.erase b).card : ℝ) ≤ B.card := by exact_mod_cast card_erase_le
    nlinarith
  calc ∑ b ∈ B, ∑ k ∈ K, ∑ b' ∈ B, (if b % k = b' % k then (1 : ℝ) else 0)
      ≤ ∑ b ∈ B, ((K.card : ℝ) + (B.card : ℝ) * Bb ^ c) := sum_le_sum h2
    _ = (K.card : ℝ) * B.card + Bb ^ c * (B.card : ℝ) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]; ring
