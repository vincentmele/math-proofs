/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.lemma_4_5_siegel_walfisz_pi`, Prove2Me theorem f2cb597b-8fe4-5030-9b2c-cbbb6b9c678c
  https://prove2.me/theorems/f2cb597b-8fe4-5030-9b2c-cbbb6b9c678c
Submission 284c5dfd-0a9e-4b3d-8722-e4db1cb03b73 by vincentmele,
  submitted 2026-12-27 03:15 UTC, accepted 2026-12-27 03:17 UTC.
Statement by vincentmele, published 2026-12-27 02:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_lemma_4_5_siegel_walfisz_pi`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_ArtinPrimitiveRoots_siegel_walfisz

open L2MinusVanishing

namespace P245JSW

/-- `n ≤ φ(n)^2` times `2` if `n` is even. -/
private lemma tot_lower_pp (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 * (if 2 ∣ p ^ k then 2 else 1) := by
  rw [Nat.totient_prime_pow hp hk]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hp2 := hp.two_le
  by_cases h2 : p = 2
  · subst h2
    simp only [dvd_pow_self 2 (Nat.succ_ne_zero j), if_true]
    have : (2 ^ j * (2 - 1)) ^ 2 * 2 = 2 ^ (2 * j + 1) := by ring
    rw [this]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · have hodd : ¬ 2 ∣ p ^ (j + 1) := by
      intro h
      have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h)
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 this
      omega
    simp only [hodd, if_false, mul_one]
    have hp3 : 3 ≤ p := by omega
    have h1 : p ^ (j + 1) ≤ (p ^ j) ^ 2 * (p - 1) ^ 2 := by
      calc p ^ (j + 1) = p ^ j * p := by ring
        _ ≤ p ^ j * (p ^ j * (p - 1) ^ 2) := by
          apply Nat.mul_le_mul_left
          have hpj : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
          have : p ≤ (p - 1) ^ 2 := by
            obtain ⟨t, rfl⟩ : ∃ t, p = t + 3 := ⟨p - 3, by omega⟩
            simp only [show t + 3 - 1 = t + 2 by omega]; nlinarith
          calc p ≤ (p - 1) ^ 2 := this
            _ = 1 * (p - 1) ^ 2 := by ring
            _ ≤ p ^ j * (p - 1) ^ 2 := Nat.mul_le_mul_right _ hpj
        _ = (p ^ j) ^ 2 * (p - 1) ^ 2 := by ring
    calc p ^ (j + 1) ≤ (p ^ j) ^ 2 * (p - 1) ^ 2 := h1
      _ = (p ^ j * (p - 1)) ^ 2 := by ring

private lemma tot_lower (n : ℕ) (hn : 0 < n) :
    n ≤ (Nat.totient n) ^ 2 * (if 2 ∣ n then 2 else 1) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p k hp hk => exact tot_lower_pp p k hp hk
  | coprime a b ha hb hab iha ihb =>
    have iha := iha (by omega)
    have ihb := ihb (by omega)
    rw [Nat.totient_mul hab]
    by_cases h2a : 2 ∣ a
    · have h2b : ¬ 2 ∣ b := fun h => by
        have h3 := Nat.dvd_gcd h2a h
        rw [hab.gcd_eq_one] at h3
        omega
      simp only [h2a, h2b, if_true, if_false, mul_one] at iha ihb
      have : 2 ∣ a * b := Dvd.dvd.mul_right h2a b
      simp only [this, if_true]
      calc a * b ≤ (Nat.totient a ^ 2 * 2) * Nat.totient b ^ 2 := Nat.mul_le_mul iha (by simpa using ihb)
        _ = (Nat.totient a * Nat.totient b) ^ 2 * 2 := by ring
    · by_cases h2b : 2 ∣ b
      · simp only [h2a, h2b, if_true, if_false, mul_one] at iha ihb
        have : 2 ∣ a * b := Dvd.dvd.mul_left h2b a
        simp only [this, if_true]
        calc a * b ≤ Nat.totient a ^ 2 * (Nat.totient b ^ 2 * 2) := Nat.mul_le_mul (by simpa using iha) ihb
          _ = (Nat.totient a * Nat.totient b) ^ 2 * 2 := by ring
      · have h2 : ¬ 2 ∣ a * b := by
          intro h
          rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h | h <;> contradiction
        simp only [h2a, h2b, if_false, mul_one] at iha ihb
        simp only [h2, if_false, mul_one]
        calc a * b ≤ Nat.totient a ^ 2 * Nat.totient b ^ 2 := Nat.mul_le_mul iha ihb
          _ = (Nat.totient a * Nat.totient b) ^ 2 := by ring

private lemma tot_lower2 (n : ℕ) (hn : 0 < n) : n ≤ 2 * (Nat.totient n) ^ 2 := by
  have := tot_lower n hn
  split_ifs at this <;> nlinarith

private lemma piAP_le (x : ℝ) (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hx : 0 ≤ x) :
    (piAP x q a : ℝ) ≤ x / q + 1 := by
  classical
  unfold piAP
  have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]).card ≤
      (Finset.range (⌊x⌋₊ / q + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p => p / q)
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hp
      simp only [Finset.coe_range, Set.mem_Iio]
      have := Nat.div_le_div_right (c := q) hp.1.2
      omega
    · intro p hp p' hp' h
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hp hp'
      have hmod : (p : ℤ) ≡ p' [ZMOD q] := hp.2.2.trans hp'.2.2.symm
      have hmod' : p % q = p' % q := Int.natCast_modEq_iff.1 hmod
      have h1 := Nat.div_add_mod p q
      have h2 := Nat.div_add_mod p' q
      simp only at h
      rw [h, hmod'] at h1
      omega
  simp only [Finset.card_range] at hcard
  have h1 : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / q := Nat.cast_div_le
  have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h3 : (⌊x⌋₊ : ℝ) / q ≤ x / q := div_le_div_of_nonneg_right h2 hq'.le
  have h4 : (((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]).card : ℝ) ≤ ((⌊x⌋₊ / q + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  push_cast at h4
  linarith

private lemma li_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ li x := by
  unfold li
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  positivity

private lemma li_le {x : ℝ} (hx : 2 ≤ x) : li x ≤ x / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold li
  have hint : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    apply continuousOn_const.div
    · exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])
    · intro t ht; exact (Real.log_pos (by linarith [ht.1])).ne'
  have hmono : ∫ t in (2:ℝ)..x, 1 / Real.log t ≤ ∫ t in (2:ℝ)..x, 1 / Real.log 2 := by
    apply intervalIntegral.integral_mono_on hx hint
    · exact intervalIntegrable_const
    · intro t ht
      have h2 : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      exact one_div_le_one_div_of_le hl2 (Real.log_le_log (by norm_num) ht.1)
  rw [intervalIntegral.integral_const] at hmono
  simp only [smul_eq_mul] at hmono
  calc _ ≤ (x - 2) * (1 / Real.log 2) := hmono
    _ ≤ x * (1 / Real.log 2) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = x / Real.log 2 := by ring

private lemma log_pow_le (A x : ℝ) (hA : 0 < A) (hx : 2 ≤ x) :
    Real.log x ^ A ≤ A ^ A * x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : Real.log x ≤ x ^ (1 / A) / (1 / A) := Real.log_le_rpow_div hx0.le (by positivity)
  have h2 : x ^ (1 / A) / (1 / A) = x ^ (1 / A) * A := by field_simp
  rw [h2] at h1
  calc Real.log x ^ A ≤ (x ^ (1 / A) * A) ^ A := Real.rpow_le_rpow hl.le h1 hA.le
    _ = (x ^ (1 / A)) ^ A * A ^ A := Real.mul_rpow (by positivity) hA.le
    _ = x * A ^ A := by
      rw [← Real.rpow_mul hx0.le]; field_simp; simp
    _ = A ^ A * x := by ring

private lemma piAP_eq (x : ℝ) (q : ℕ) (a : ℤ) (hq : 1 ≤ q) :
    piAP x q a = ArtinPrimitiveRoots.primeCountingAP x q (a % q).toNat := by
  unfold piAP ArtinPrimitiveRoots.primeCountingAP
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp, hm⟩
    refine ⟨by omega, hp, ?_⟩
    have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
    have hv : (((a % q).toNat : ℕ) : ℤ) = a % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')
    rw [← Int.natCast_modEq_iff, hv]
    exact hm.trans (Int.mod_modEq a q).symm
  · rintro ⟨h1, hp, hm⟩
    refine ⟨⟨hp.one_lt.le, by omega⟩, hp, ?_⟩
    have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
    have hv : (((a % q).toNat : ℕ) : ℤ) = a % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')
    rw [← Int.natCast_modEq_iff, hv] at hm
    exact hm.trans (Int.mod_modEq a q)

private lemma coprime_toNat (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (h : IsCoprime a (q : ℤ)) :
    Nat.Coprime (a % q).toNat q := by
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  have hv : (((a % q).toNat : ℕ) : ℤ) = a % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')
  rw [← Nat.isCoprime_iff_coprime, hv]
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u, v + u * (a / q), ?_⟩
  have := Int.emod_add_mul_ediv a q
  linear_combination huv + u * this

end P245JSW

open P245JSW in
theorem _root_.P2MRelease.sol_L2MinusVanishing_lemma_4_5_siegel_walfisz_pi (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ (q : ℕ) (x : ℝ) (a : ℤ), 1 ≤ q → 2 ≤ x → IsCoprime a (q : ℤ) →
      |(piAP x q a : ℝ) - li x / (Nat.totient q : ℝ)| ≤ C * x / Real.log x ^ A := by
  obtain ⟨C₁, hC₁⟩ := ArtinPrimitiveRoots.siegel_walfisz A (2 * A) hA (by positivity)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := 1 / Real.log 2 ^ A + A ^ A + 2 / Real.log 2 with hK
  refine ⟨max C₁ K, ?_⟩
  intro q x a hq hx hcop
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hT : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL A
  set T := Real.log x ^ A with hTdef
  have hxT : 0 ≤ x / T := by positivity
  by_cases hs : (q : ℝ) ≤ Real.log x ^ (2 * A)
  · -- small modulus: the platform's Siegel–Walfisz
    have h := hC₁ x hx q hq hs _ (coprime_toNat q a hq hcop)
    rw [← piAP_eq x q a hq] at h
    have e : x * Real.log x ^ (-A) = x / T := by
      rw [Real.rpow_neg hL.le]; ring
    have h' : |(piAP x q a : ℝ) - li x / (Nat.totient q : ℝ)| ≤ C₁ * (x / T) := by
      rw [← e]; exact h
    calc _ ≤ C₁ * (x / T) := h'
      _ ≤ max C₁ K * (x / T) := mul_le_mul_of_nonneg_right (le_max_left _ _) hxT
      _ = max C₁ K * x / T := by ring
  · -- large modulus: trivial bounds
    have hs := not_le.1 hs
    have hTT : T * T < q := by
      have : Real.log x ^ (2 * A) = T * T := by
        rw [show 2 * A = A + A by ring, Real.rpow_add hL]
      rw [← this]; exact hs
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hφ2 : (q : ℝ) ≤ 2 * (Nat.totient q : ℝ) ^ 2 := by exact_mod_cast tot_lower2 q (by omega)
    have hφpos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hφT : T ≤ 2 * (Nat.totient q : ℝ) := by
      by_contra hc
      have hc := not_le.1 hc
      nlinarith
    have hpi := piAP_le x q a hq hx0.le
    have hpi0 : (0 : ℝ) ≤ piAP x q a := Nat.cast_nonneg _
    have hli0 := li_nonneg hx
    have hli1 := li_le hx
    have hTl : Real.log 2 ^ A ≤ T :=
      Real.rpow_le_rpow hl2.le (Real.log_le_log (by norm_num) hx) hA.le
    have hl2A : 0 < Real.log 2 ^ A := Real.rpow_pos_of_pos hl2 A
    -- pieces
    have p1 : x / q ≤ x / (Real.log 2 ^ A * T) := by
      apply div_le_div_of_nonneg_left hx0.le (by positivity)
      calc Real.log 2 ^ A * T ≤ T * T := mul_le_mul_of_nonneg_right hTl hT.le
        _ ≤ q := hTT.le
    have p2 : (1 : ℝ) ≤ A ^ A * x / T := by
      rw [le_div_iff₀ hT]; simpa using log_pow_le A x hA hx
    have p3 : li x / (Nat.totient q : ℝ) ≤ 2 * x / (Real.log 2 * T) := by
      calc li x / (Nat.totient q : ℝ) ≤ (x / Real.log 2) / (Nat.totient q : ℝ) :=
            div_le_div_of_nonneg_right hli1 hφpos.le
        _ ≤ (x / Real.log 2) / (T / 2) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            linarith
        _ = 2 * x / (Real.log 2 * T) := by field_simp
    have hli_div0 : 0 ≤ li x / (Nat.totient q : ℝ) := by positivity
    have habs : |(piAP x q a : ℝ) - li x / (Nat.totient q : ℝ)| ≤
        (piAP x q a : ℝ) + li x / (Nat.totient q : ℝ) :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have e1 : x / (Real.log 2 ^ A * T) = (1 / Real.log 2 ^ A) * (x / T) := by field_simp
    have e2 : A ^ A * x / T = A ^ A * (x / T) := by ring
    have e3 : 2 * x / (Real.log 2 * T) = (2 / Real.log 2) * (x / T) := by field_simp
    calc _ ≤ (piAP x q a : ℝ) + li x / (Nat.totient q : ℝ) := habs
      _ ≤ (x / q + 1) + 2 * x / (Real.log 2 * T) := by linarith
      _ ≤ (1 / Real.log 2 ^ A) * (x / T) + A ^ A * (x / T) + (2 / Real.log 2) * (x / T) := by
          rw [← e1, ← e2, ← e3]; linarith
      _ = K * (x / T) := by rw [hK]; ring
      _ ≤ max C₁ K * (x / T) := mul_le_mul_of_nonneg_right (le_max_right _ _) hxT
      _ = max C₁ K * x / T := by ring
