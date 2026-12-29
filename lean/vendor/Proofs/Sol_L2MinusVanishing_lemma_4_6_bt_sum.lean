/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.lemma_4_6_bt_sum`, Prove2Me theorem b47c383e-2cee-52e9-ab48-62585e3ffa6e
  https://prove2.me/theorems/b47c383e-2cee-52e9-ab48-62585e3ffa6e
Submission bb6e09f1-24d0-472f-81fa-4664e7f3ee93 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:57 UTC.
Statement by vincentmele, published 2026-12-26 20:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:57 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_lemma_4_6_bt_sum`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_ABCarmichael_brun_titchmarsh_mv

open L2MinusVanishing

namespace P245DBT

/-- Block bound: primes `p ≡ ε (ℓ)` in `(t, 2t]` have reciprocal sum `≤ 2 / (φ(ℓ) log (t/ℓ))`. -/
private lemma blk (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ε : ℤ) (hε : IsCoprime ε (ℓ : ℤ)) (t : ℝ) (ht : (ℓ : ℝ) < t) :
    ∑ p ∈ (Finset.Icc 1 ⌊2 * t⌋₊).filter
        (fun p : ℕ => p.Prime ∧ t < (p : ℝ) ∧ (p : ℤ) ≡ ε [ZMOD ℓ]), (1 : ℝ) / p ≤
      2 / ((Nat.totient ℓ : ℝ) * Real.log (t / ℓ)) := by
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have ht0 : 0 < t := lt_trans hℓ0 ht
  have hlog : 0 < Real.log (t / ℓ) := Real.log_pos ((one_lt_div hℓ0).2 ht)
  have hphi : (0 : ℝ) < Nat.totient ℓ := by exact_mod_cast Nat.totient_pos.2 hℓ
  have hD : 0 < (Nat.totient ℓ : ℝ) * Real.log (t / ℓ) := mul_pos hphi hlog
  set F := (Finset.Icc 1 ⌊2 * t⌋₊).filter
    (fun p : ℕ => p.Prime ∧ t < (p : ℝ) ∧ (p : ℤ) ≡ ε [ZMOD ℓ]) with hF
  have hbt := ABCarmichael.brun_titchmarsh_mv ℓ ε t t hℓ ht hε ht0.le
  have hset : {p : ℕ | p.Prime ∧ t < (p : ℝ) ∧ (p : ℝ) ≤ t + t ∧ (p : ℤ) ≡ ε [ZMOD ℓ]} = ↑F := by
    ext p
    simp only [Set.mem_setOf_eq, hF, Finset.coe_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, h1, h2, h3⟩
      exact ⟨⟨hp.one_lt.le, Nat.le_floor (by linarith)⟩, hp, h1, h3⟩
    · rintro ⟨⟨h0, h2⟩, hp, h1, h3⟩
      exact ⟨hp, h1, by linarith [(Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ 2 * t)).1 h2], h3⟩
  rw [hset, Set.ncard_coe_finset] at hbt
  have hsum : ∑ p ∈ F, (1 : ℝ) / p ≤ F.card * (1 / t) := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).2.2.1
    exact one_div_le_one_div_of_le ht0 hp'.le
  refine hsum.trans ?_
  calc (F.card : ℝ) * (1 / t) ≤ 2 * t / ((Nat.totient ℓ : ℝ) * Real.log (t / ℓ)) * (1 / t) :=
        mul_le_mul_of_nonneg_right hbt (by positivity)
    _ = 2 / ((Nat.totient ℓ : ℝ) * Real.log (t / ℓ)) := by field_simp

private lemma mod_cases (ℓ p : ℕ) (hℓ : 2 ≤ ℓ) (h : p % ℓ = 1 ∨ p % ℓ = ℓ - 1) :
    (p : ℤ) ≡ 1 [ZMOD ℓ] ∨ (p : ℤ) ≡ -1 [ZMOD ℓ] := by
  rcases h with h | h
  · left
    have : p ≡ 1 [MOD ℓ] := by
      rw [Nat.ModEq, h, Nat.mod_eq_of_lt (by omega)]
    exact_mod_cast (Int.natCast_modEq_iff.2 this)
  · right
    rw [Int.modEq_iff_dvd]
    have hdm := Nat.div_add_mod p ℓ
    rw [h] at hdm
    generalize p / ℓ = q at hdm
    refine ⟨-((q : ℤ) + 1), ?_⟩
    have h1 : (ℓ : ℤ) * q + ((ℓ : ℤ) - 1) = p := by
      zify [(by omega : 1 ≤ ℓ)] at hdm
      linarith
    linarith


private lemma sum_union_le (A B : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ A ∪ B, f i ≤ ∑ i ∈ A, f i + ∑ i ∈ B, f i := by
  classical
  have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have h2 : 0 ≤ ∑ i ∈ A ∩ B, f i := Finset.sum_nonneg (fun i _ => hf i)
  linarith

private lemma harm_real (n : ℕ) : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / i := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp [one_div]

/-- Primes `p ≤ ℓ²` with `p ≡ ±1 (ℓ)`. -/
private lemma small (ℓ : ℕ) (h5 : 5 ≤ ℓ) (y : ℝ) :
    ∑ p ∈ ((Finset.Icc 1 ⌊y⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).filter (fun p => p ≤ ℓ ^ 2),
      (1 : ℝ) / p ≤ 3 * (1 + Real.log ℓ) / ℓ := by
  classical
  have hℓ0 : 0 < ℓ := by omega
  set U1 : Finset ℕ := (Finset.Icc 1 ℓ).image (fun k => k * ℓ + 1) with hU1
  set U2 : Finset ℕ := (Finset.Icc 1 ℓ).image (fun k => k * ℓ - 1) with hU2
  have hsub : ((Finset.Icc 1 ⌊y⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).filter (fun p => p ≤ ℓ ^ 2) ⊆
      U1 ∪ U2 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨h1, h2⟩, hpr, hmod⟩, hle⟩ := hp
    have hdm := Nat.div_add_mod p ℓ
    have hq := Nat.div_le_of_le_mul (m := p) (k := ℓ) (n := ℓ) (by nlinarith [hle])
    have hlt : p % ℓ = ℓ - 1 → p / ℓ < ℓ := by
      intro hm
      apply Nat.div_lt_of_lt_mul
      have h3 : p ≠ ℓ ^ 2 := by
        intro hpe
        rw [hpe, pow_two, Nat.mul_mod_right] at hm
        omega
      have : p < ℓ ^ 2 := lt_of_le_of_ne hle h3
      nlinarith
    have hlt' := hlt
    generalize p / ℓ = q at hdm hq hlt'
    rcases hmod with hm | hm
    · apply Finset.mem_union_left
      simp only [hU1, Finset.mem_image, Finset.mem_Icc]
      refine ⟨q, ⟨?_, hq⟩, ?_⟩
      · by_contra h0
        have h0' : q = 0 := by omega
        rw [h0', hm] at hdm
        have : p = 1 := by omega
        exact hpr.one_lt.ne' this
      · rw [hm] at hdm
        have := mul_comm q ℓ
        omega
    · apply Finset.mem_union_right
      simp only [hU2, Finset.mem_image, Finset.mem_Icc]
      have hlt2 := hlt' hm
      refine ⟨q + 1, ⟨by omega, by omega⟩, ?_⟩
      have hm' : p % ℓ + 1 = ℓ := by omega
      have h3 : (q + 1) * ℓ = ℓ * q + ℓ := by ring
      omega
  have hnn : ∀ i : ℕ, (0 : ℝ) ≤ (1 : ℝ) / i := fun i => by positivity
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnn i)).trans ?_
  refine (sum_union_le U1 U2 _ hnn).trans ?_
  have hinj1 : Set.InjOn (fun k : ℕ => k * ℓ + 1) (Finset.Icc 1 ℓ : Set ℕ) := by
    intro a _ b _ hab
    have : a * ℓ = b * ℓ := by simpa using hab
    exact Nat.eq_of_mul_eq_mul_right hℓ0 this
  have hinj2 : Set.InjOn (fun k : ℕ => k * ℓ - 1) (Finset.Icc 1 ℓ : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have h1 : 1 ≤ a * ℓ := Nat.mul_pos (by omega) hℓ0
    have h2 : 1 ≤ b * ℓ := Nat.mul_pos (by omega) hℓ0
    have : a * ℓ = b * ℓ := by simp only at hab; omega
    exact Nat.eq_of_mul_eq_mul_right hℓ0 this
  rw [hU1, hU2, Finset.sum_image hinj1, Finset.sum_image hinj2]
  have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
  have e1 : ∑ k ∈ Finset.Icc 1 ℓ, (1 : ℝ) / ((k * ℓ + 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 ℓ, (1 / (ℓ : ℝ)) * (1 / (k : ℝ)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
    push_cast
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have e2 : ∑ k ∈ Finset.Icc 1 ℓ, (1 : ℝ) / ((k * ℓ - 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 ℓ, (2 / (ℓ : ℝ)) * (1 / (k : ℝ)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
    have hkl : 1 ≤ k * ℓ := Nat.mul_pos (by have := (Finset.mem_Icc.1 hk).1; omega) hℓ0
    have hℓ5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast h5
    rw [Nat.cast_sub hkl]
    push_cast
    have : (k : ℝ) * ℓ / 2 ≤ k * ℓ - 1 := by nlinarith
    calc (1 : ℝ) / (k * ℓ - 1) ≤ 1 / (k * ℓ / 2) :=
          one_div_le_one_div_of_le (by positivity) this
      _ = (2 / (ℓ : ℝ)) * (1 / (k : ℝ)) := by field_simp
  rw [← Finset.mul_sum] at e1 e2
  have hH : ∑ k ∈ Finset.Icc 1 ℓ, (1 / (k : ℝ)) ≤ 1 + Real.log ℓ := by
    rw [← harm_real]; exact_mod_cast harmonic_le_one_add_log ℓ
  have hH0 : 0 ≤ ∑ k ∈ Finset.Icc 1 ℓ, (1 / (k : ℝ)) := Finset.sum_nonneg (fun k _ => by positivity)
  calc _ ≤ (1 / (ℓ : ℝ)) * ∑ k ∈ Finset.Icc 1 ℓ, (1 / (k : ℝ)) +
        (2 / (ℓ : ℝ)) * ∑ k ∈ Finset.Icc 1 ℓ, (1 / (k : ℝ)) := add_le_add e1 e2
    _ = 3 / (ℓ : ℝ) * ∑ k ∈ Finset.Icc 1 ℓ, (1 / (k : ℝ)) := by ring
    _ ≤ 3 / (ℓ : ℝ) * (1 + Real.log ℓ) := mul_le_mul_of_nonneg_left hH (by positivity)
    _ = 3 * (1 + Real.log ℓ) / ℓ := by ring


/-- Primes `p > ℓ²`, by dyadic blocks. -/
private lemma large (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (y : ℝ) :
    ∑ p ∈ ((Finset.Icc 1 ⌊y⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).filter (fun p => ¬ p ≤ ℓ ^ 2),
      (1 : ℝ) / p ≤
      4 / ((ℓ : ℝ) - 1) * ∑ j ∈ Finset.range (Nat.log 2 ⌊y⌋₊ + 1),
        1 / (Real.log ℓ + j * Real.log 2) := by
  classical
  have hℓ0 : 0 < ℓ := by omega
  have hℓr : (5 : ℝ) ≤ ℓ := by exact_mod_cast h5
  set S2 := ((Finset.Icc 1 ⌊y⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).filter (fun p => ¬ p ≤ ℓ ^ 2) with hS2
  set J := Nat.log 2 ⌊y⌋₊ + 1 with hJ
  set t : ℕ → ℝ := fun j => ((ℓ ^ 2 * 2 ^ j : ℕ) : ℝ) with ht
  set B : ℕ → ℤ → Finset ℕ := fun j ε => (Finset.Icc 1 ⌊2 * t j⌋₊).filter
    (fun p : ℕ => p.Prime ∧ t j < (p : ℝ) ∧ (p : ℤ) ≡ ε [ZMOD ℓ]) with hB
  have hnn : ∀ i : ℕ, (0 : ℝ) ≤ (1 : ℝ) / i := fun i => by positivity
  -- covering
  have hcover : ∀ p ∈ S2, ∃ j ∈ Finset.range J, ∃ ε ∈ ({1, -1} : Finset ℤ), p ∈ B j ε := by
    intro p hp
    simp only [hS2, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨h1, h2⟩, hpr, hmod⟩, hgt⟩ := hp
    rw [not_le] at hgt
    have hℓ2 : ℓ ^ 2 ≤ p - 1 := by omega
    set q := (p - 1) / ℓ ^ 2 with hq
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
    have hq0 : q ≠ 0 := by omega
    set j := Nat.log 2 q with hj
    have hj1 : 2 ^ j ≤ q := Nat.pow_log_le_self 2 hq0
    have hj2 : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hqy : q ≤ ⌊y⌋₊ := le_trans (Nat.div_le_self _ _) (by omega)
    have hjJ : j < J := by
      have := Nat.log_mono_right (b := 2) hqy
      omega
    have hdiv : q * ℓ ^ 2 ≤ p - 1 := Nat.div_mul_le_self _ _
    have hlow : ℓ ^ 2 * 2 ^ j < p := by
      have : ℓ ^ 2 * 2 ^ j ≤ ℓ ^ 2 * q := Nat.mul_le_mul_left _ hj1
      have e := Nat.mul_comm (ℓ ^ 2) q
      omega
    have hup : p ≤ ℓ ^ 2 * 2 ^ (j + 1) := by
      have := (Nat.div_lt_iff_lt_mul (by positivity : 0 < ℓ ^ 2)).1 hj2
      have e := Nat.mul_comm (ℓ ^ 2) (2 ^ (j + 1))
      omega
    refine ⟨j, Finset.mem_range.2 hjJ, ?_⟩
    have hmem : ∀ ε : ℤ, (p : ℤ) ≡ ε [ZMOD ℓ] → p ∈ B j ε := by
      intro ε hε
      simp only [hB, ht, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, ?_⟩, hpr, by exact_mod_cast hlow, hε⟩
      apply Nat.le_floor
      have : 2 * ((ℓ ^ 2 * 2 ^ j : ℕ) : ℝ) = ((ℓ ^ 2 * 2 ^ (j + 1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [this]
      exact_mod_cast hup
    rcases mod_cases ℓ p (by omega) hmod with hm | hm
    · exact ⟨1, by simp, hmem _ hm⟩
    · exact ⟨-1, by simp, hmem _ hm⟩
  -- blocks
  have hblk : ∀ j ∈ Finset.range J, ∀ ε ∈ ({1, -1} : Finset ℤ),
      ∑ p ∈ B j ε, (1 : ℝ) / p ≤ 2 / (((ℓ : ℝ) - 1) * (Real.log ℓ + j * Real.log 2)) := by
    intro j _ ε hε
    have hcop : IsCoprime ε (ℓ : ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hε
      rcases hε with rfl | rfl
      · exact isCoprime_one_left
      · exact isCoprime_one_left.neg_left
    have hlt : (ℓ : ℝ) < t j := by
      simp only [ht]
      have : ℓ < ℓ ^ 2 * 2 ^ j := by
        calc ℓ < ℓ ^ 2 := by nlinarith
          _ ≤ ℓ ^ 2 * 2 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
      exact_mod_cast this
    have := blk ℓ (by omega) ε hcop (t j) hlt
    have e1 : t j / ℓ = ℓ * 2 ^ j := by
      simp only [ht]; push_cast; field_simp
    have e2 : Real.log (t j / ℓ) = Real.log ℓ + j * Real.log 2 := by
      rw [e1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [e2, Nat.totient_prime hℓ, Nat.cast_sub (by omega)] at this
    simpa using this
  have hmain : ∑ p ∈ S2, (1 : ℝ) / p ≤
      ∑ j ∈ Finset.range J, ∑ ε ∈ ({1, -1} : Finset ℤ), ∑ p ∈ B j ε, (1 : ℝ) / p := by
    calc ∑ p ∈ S2, (1 : ℝ) / p
        ≤ ∑ p ∈ S2, ∑ j ∈ Finset.range J, ∑ ε ∈ ({1, -1} : Finset ℤ),
            (if p ∈ B j ε then (1 : ℝ) / p else 0) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨j, hj, ε, hε, hpB⟩ := hcover p hp
          have h1 : (if p ∈ B j ε then (1 : ℝ) / p else 0) ≤
              ∑ ε ∈ ({1, -1} : Finset ℤ), (if p ∈ B j ε then (1 : ℝ) / p else 0) :=
            Finset.single_le_sum (f := fun ε => if p ∈ B j ε then (1 : ℝ) / p else 0)
              (fun ε _ => by split_ifs <;> simp) hε
          have h2 : ∑ ε ∈ ({1, -1} : Finset ℤ), (if p ∈ B j ε then (1 : ℝ) / p else 0) ≤
              ∑ j ∈ Finset.range J, ∑ ε ∈ ({1, -1} : Finset ℤ),
                (if p ∈ B j ε then (1 : ℝ) / p else 0) :=
            Finset.single_le_sum
              (f := fun j => ∑ ε ∈ ({1, -1} : Finset ℤ), (if p ∈ B j ε then (1 : ℝ) / p else 0))
              (fun j _ => Finset.sum_nonneg (fun ε _ => by split_ifs <;> simp)) hj
          rw [if_pos hpB] at h1
          linarith
      _ = ∑ j ∈ Finset.range J, ∑ ε ∈ ({1, -1} : Finset ℤ), ∑ p ∈ S2,
            (if p ∈ B j ε then (1 : ℝ) / p else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro ε _
          rw [← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp; exact (Finset.mem_filter.1 hp).2
          · intro i _ _; exact hnn i
  refine hmain.trans ?_
  have hlogpos : 0 < Real.log ℓ := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc ∑ j ∈ Finset.range J, ∑ ε ∈ ({1, -1} : Finset ℤ), ∑ p ∈ B j ε, (1 : ℝ) / p
      ≤ ∑ j ∈ Finset.range J, ∑ ε ∈ ({1, -1} : Finset ℤ),
          2 / (((ℓ : ℝ) - 1) * (Real.log ℓ + j * Real.log 2)) :=
        Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun ε hε => hblk j hj ε hε))
    _ = ∑ j ∈ Finset.range J, 4 / ((ℓ : ℝ) - 1) * (1 / (Real.log ℓ + j * Real.log 2)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_pair (by norm_num)]
        have : 0 < (ℓ : ℝ) - 1 := by linarith
        have : 0 < Real.log ℓ + j * Real.log 2 := by positivity
        field_simp
        ring
    _ = _ := by rw [← Finset.mul_sum]


private lemma logsum (ℓ : ℕ) (h5 : 5 ≤ ℓ) (y : ℝ) (hy : 3 ≤ y) :
    ∑ j ∈ Finset.range (Nat.log 2 ⌊y⌋₊ + 1), 1 / (Real.log ℓ + j * Real.log 2) ≤
      73 / 100 + 145 / 100 * (145 / 100 + Real.log (Real.log y)) := by
  have hℓr : (5 : ℝ) ≤ ℓ := by exact_mod_cast h5
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2' : 0 < Real.log 2 := by linarith
  have hlogℓ : 2 * Real.log 2 ≤ Real.log ℓ := by
    have : Real.log 4 ≤ Real.log ℓ := Real.log_le_log (by norm_num) (by linarith)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hy1 : 1 < Real.log y := by
    have := Real.exp_one_lt_d9
    rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hL : 0 ≤ Real.log (Real.log y) := Real.log_nonneg hy1.le
  set K := Nat.log 2 ⌊y⌋₊ with hK
  have hfl : ⌊y⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  have hKy : (K : ℝ) * Real.log 2 ≤ Real.log y := by
    have h1 : 2 ^ K ≤ ⌊y⌋₊ := Nat.pow_log_le_self 2 hfl
    have h2 : ((2 : ℝ) ^ K) ≤ y := by
      calc ((2 : ℝ) ^ K) = ((2 ^ K : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ y := Nat.floor_le (by linarith)
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow] at this
  have hH : ((harmonic K : ℚ) : ℝ) ≤ 145 / 100 + Real.log (Real.log y) := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0]; simp; linarith
    · have h1 : ((harmonic K : ℚ) : ℝ) ≤ 1 + Real.log K := by exact_mod_cast harmonic_le_one_add_log K
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hpos
      have h2 : Real.log K ≤ Real.log (Real.log y / Real.log 2) := by
        apply Real.log_le_log hKpos
        rw [le_div_iff₀ hl2']; exact hKy
      rw [Real.log_div (by linarith) (by linarith)] at h2
      have h3 : -Real.log (Real.log 2) ≤ 45 / 100 := by
        have := Real.log_le_sub_one_of_pos (inv_pos.2 hl2')
        rw [Real.log_inv] at this
        have h4 : (Real.log 2)⁻¹ ≤ 145 / 100 := by
          rw [inv_le_comm₀ hl2' (by norm_num)]; linarith
        linarith
      linarith
  rw [Finset.sum_range_succ']
  have hz : (1 : ℝ) / (Real.log ℓ + ((0 : ℕ) : ℝ) * Real.log 2) ≤ 73 / 100 := by
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hrest : ∑ j ∈ Finset.range K, 1 / (Real.log ℓ + ((j + 1 : ℕ) : ℝ) * Real.log 2) ≤
      (145 / 100) * ((harmonic K : ℚ) : ℝ) := by
    have : ∀ j ∈ Finset.range K, 1 / (Real.log ℓ + ((j + 1 : ℕ) : ℝ) * Real.log 2) ≤
        (145 / 100) * (1 / ((j + 1 : ℕ) : ℝ)) := by
      intro j _
      have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      have h1 : 1 / (Real.log ℓ + ((j + 1 : ℕ) : ℝ) * Real.log 2) ≤
          1 / (((j + 1 : ℕ) : ℝ) * Real.log 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      refine h1.trans ?_
      rw [show (145 : ℝ) / 100 * (1 / ((j + 1 : ℕ) : ℝ)) = 145 / 100 / ((j + 1 : ℕ) : ℝ) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simp only [harmonic, Rat.cast_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    simp [one_div]
  linarith

end P245DBT

open P245DBT in
theorem _root_.P2MRelease.sol_L2MinusVanishing_lemma_4_6_bt_sum (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (y : ℝ) (hy : 3 ≤ y) :
    ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), (1 : ℝ) / p ≤
      12 * (2 + Real.log ℓ + Real.log (Real.log y)) / ((ℓ : ℝ) - 1) := by
  classical
  have hℓr : (5 : ℝ) ≤ ℓ := by exact_mod_cast h5
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)))
    (fun p => p ≤ ℓ ^ 2) (fun p : ℕ => (1 : ℝ) / p)
  rw [← hsplit]
  have hs := small ℓ h5 y
  have hl := large ℓ hℓ h5 y
  have hls := logsum ℓ h5 y hy
  have hy1 : 1 < Real.log y := by
    rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hL : 0 ≤ Real.log (Real.log y) := Real.log_nonneg hy1.le
  have hlℓ : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
  have hℓ1 : 0 < (ℓ : ℝ) - 1 := by linarith
  have h1 : 3 * (1 + Real.log ℓ) / ℓ ≤ 3 * (1 + Real.log ℓ) / ((ℓ : ℝ) - 1) :=
    div_le_div_of_nonneg_left (by positivity) hℓ1 (by linarith)
  have h2 : 4 / ((ℓ : ℝ) - 1) * ∑ j ∈ Finset.range (Nat.log 2 ⌊y⌋₊ + 1),
        1 / (Real.log ℓ + j * Real.log 2) ≤
      4 / ((ℓ : ℝ) - 1) * (73 / 100 + 145 / 100 * (145 / 100 + Real.log (Real.log y))) :=
    mul_le_mul_of_nonneg_left hls (by positivity)
  have h3 : 3 * (1 + Real.log ℓ) / ((ℓ : ℝ) - 1) +
      4 / ((ℓ : ℝ) - 1) * (73 / 100 + 145 / 100 * (145 / 100 + Real.log (Real.log y))) ≤
      12 * (2 + Real.log ℓ + Real.log (Real.log y)) / ((ℓ : ℝ) - 1) := by
    rw [div_mul_eq_mul_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hℓ1.le
    nlinarith
  linarith
