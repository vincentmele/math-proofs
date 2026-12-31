/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246p_recipap`, Prove2Me theorem f02f7ab0-a796-5945-a276-c37e80231ec7
  https://prove2.me/theorems/f02f7ab0-a796-5945-a276-c37e80231ec7
Submission 09c0a6ca-29a8-46c5-a049-00ed8c57cf55 by vincentmele,
  submitted 2026-12-29 18:26 UTC, accepted 2026-12-29 18:27 UTC.
Statement by vincentmele, published 2026-12-29 18:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_recipap`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_ABCarmichael_brun_titchmarsh_mv

/-!
`∑_{z ≤ ℓ ≤ w, ℓ ≡ 1 (mod 2^T)} 1/ℓ ≤ C 2^{-T} (log(log w / log z) + 1)` for `z ≥ 2^{2T+2}`, from the
Brun–Titchmarsh inequality `ABCarmichael.brun_titchmarsh_mv` on dyadic blocks `[2^i, 2^{i+1})`.
-/

open Finset Real

namespace LarsenShiftedCarmichael.P246pRecip

/-- A harmonic sum: `∑_{a ≤ i ≤ b} 1/(i - T) ≤ 1/(a - T) + log((b - T)/(a - T))`. -/
private theorem harmonic (T a : ℕ) (hTa : T < a) : ∀ b : ℕ, a ≤ b →
    ∑ i ∈ Icc a b, (1 : ℝ) / ((i : ℝ) - T) ≤
      1 / ((a : ℝ) - T) + Real.log (((b : ℝ) - T) / ((a : ℝ) - T)) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hTr : (T : ℝ) < a := by exact_mod_cast hTa
    have hb : (a : ℝ) ≤ b := by exact_mod_cast hab
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
    have h1 : (1 : ℝ) / (((b + 1 : ℕ) : ℝ) - T) ≤
        Real.log ((((b + 1 : ℕ) : ℝ) - T) / ((b : ℝ) - T)) := by
      have hpos : 0 < (((b + 1 : ℕ) : ℝ) - T) / ((b : ℝ) - T) := by
        push_cast; apply div_pos <;> linarith
      have := Real.one_sub_inv_le_log_of_pos hpos
      have e : 1 - ((((b + 1 : ℕ) : ℝ) - T) / ((b : ℝ) - T))⁻¹ = 1 / (((b + 1 : ℕ) : ℝ) - T) := by
        push_cast
        have : (b : ℝ) + 1 - T ≠ 0 := by linarith
        field_simp
        ring
      linarith
    have h2 : Real.log ((((b + 1 : ℕ) : ℝ) - T) / ((b : ℝ) - T)) +
        Real.log (((b : ℝ) - T) / ((a : ℝ) - T)) = Real.log ((((b + 1 : ℕ) : ℝ) - T) / ((a : ℝ) - T)) := by
      rw [← Real.log_mul (by push_cast; apply div_ne_zero <;> linarith)
        (by apply div_ne_zero <;> linarith)]
      congr 1
      have : (b : ℝ) - T ≠ 0 := by linarith
      field_simp
    linarith

/-- One dyadic block. -/
private theorem block (T i : ℕ) (hT : 1 ≤ T) (hTi : T < i) :
    ∑ ℓ ∈ (range (2 ^ (i + 1))).filter (fun ℓ : ℕ => ℓ.Prime ∧ ℓ ≡ 1 [MOD 2 ^ T] ∧ Nat.log 2 ℓ = i),
        (1 : ℝ) / ℓ ≤ 4 / ((2 : ℝ) ^ T * (((i : ℝ) - T) * Real.log 2)) := by
  set F := (range (2 ^ (i + 1))).filter (fun ℓ : ℕ => ℓ.Prime ∧ ℓ ≡ 1 [MOD 2 ^ T] ∧ Nat.log 2 ℓ = i)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hge : ∀ ℓ ∈ F, (2 : ℝ) ^ i ≤ ℓ := by
    intro ℓ hℓ
    simp only [F, mem_filter] at hℓ
    have := Nat.pow_log_le_self 2 hℓ.2.1.ne_zero
    rw [hℓ.2.2.2] at this
    exact_mod_cast this
  have h1 : ∑ ℓ ∈ F, (1 : ℝ) / ℓ ≤ F.card / (2 : ℝ) ^ i := by
    rw [div_eq_mul_one_div, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro ℓ hℓ
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (hge ℓ hℓ)
  -- the block lies in `(2^i - 1, 2^i - 1 + 2^i]`
  have hBT := ABCarmichael.brun_titchmarsh_mv (2 ^ T) 1 ((2 : ℝ) ^ i - 1) ((2 : ℝ) ^ i)
    (Nat.one_le_two_pow) (by
      push_cast
      exact pow_lt_pow_right₀ (by norm_num) hTi)
    isCoprime_one_left (by
      have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      linarith)
  have hsub : (↑F : Set ℕ) ⊆ {p : ℕ | p.Prime ∧ (2 : ℝ) ^ i - 1 < p ∧ (p : ℝ) ≤ (2 : ℝ) ^ i - 1 + 2 ^ i ∧
      (p : ℤ) ≡ 1 [ZMOD ((2 ^ T : ℕ) : ℤ)]} := by
    intro ℓ hℓ
    have hℓ' := hℓ
    simp only [F, coe_filter, mem_range, Set.mem_setOf_eq] at hℓ'
    refine ⟨hℓ'.2.1, by linarith [hge ℓ hℓ], ?_, ?_⟩
    · have h2 : ℓ < 2 ^ (i + 1) := hℓ'.1
      have h3 : ℓ + 1 ≤ 2 ^ (i + 1) := h2
      have h4 : ((ℓ : ℝ) + 1) ≤ 2 ^ (i + 1) := by exact_mod_cast h3
      rw [pow_succ] at h4
      linarith
    · have := hℓ'.2.2.1
      exact_mod_cast (Int.natCast_modEq_iff.2 this)
  have hfin : {p : ℕ | p.Prime ∧ (2 : ℝ) ^ i - 1 < p ∧ (p : ℝ) ≤ (2 : ℝ) ^ i - 1 + 2 ^ i ∧
      (p : ℤ) ≡ 1 [ZMOD ((2 ^ T : ℕ) : ℤ)]}.Finite := by
    apply (Set.finite_Iic (2 ^ (i + 1))).subset
    intro p hp
    simp only [Set.mem_setOf_eq] at hp
    simp only [Set.mem_Iic]
    have : (p : ℝ) ≤ 2 ^ (i + 1) := by rw [pow_succ]; linarith [hp.2.2.1]
    exact_mod_cast this
  have hcard : (F.card : ℝ) ≤ 2 * (2 : ℝ) ^ i /
      ((Nat.totient (2 ^ T) : ℝ) * Real.log ((2 : ℝ) ^ i / ((2 ^ T : ℕ) : ℝ))) := by
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at this
    calc (F.card : ℝ) ≤ _ := by exact_mod_cast this
      _ ≤ _ := hBT
  have htot : (Nat.totient (2 ^ T) : ℝ) = (2 : ℝ) ^ T / 2 := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    push_cast
    rw [show T = (T - 1) + 1 by omega, pow_succ]
    simp
  have hlg : Real.log ((2 : ℝ) ^ i / ((2 ^ T : ℕ) : ℝ)) = ((i : ℝ) - T) * Real.log 2 := by
    push_cast
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    ring
  rw [htot, hlg] at hcard
  have hiT : (0 : ℝ) < (i : ℝ) - T := by
    have : (T : ℝ) < i := by exact_mod_cast hTi
    linarith
  calc ∑ ℓ ∈ F, (1 : ℝ) / ℓ ≤ F.card / (2 : ℝ) ^ i := h1
    _ ≤ (2 * (2 : ℝ) ^ i / ((2 : ℝ) ^ T / 2 * (((i : ℝ) - T) * Real.log 2))) / (2 : ℝ) ^ i :=
        div_le_div_of_nonneg_right hcard (by positivity)
    _ = 4 / ((2 : ℝ) ^ T * (((i : ℝ) - T) * Real.log 2)) := by
        field_simp
        ring

end LarsenShiftedCarmichael.P246pRecip

open LarsenShiftedCarmichael.P246pRecip

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_recipap :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T → ∀ z w : ℝ, (2 : ℝ) ^ (2 * T + 2) ≤ z → z ≤ w →
      ∑ ℓ ∈ (Finset.range (⌊w⌋₊ + 1)).filter
          (fun ℓ : ℕ => ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ≡ 1 [MOD 2 ^ T]), (1 : ℝ) / ℓ ≤
        C / 2 ^ T * (Real.log (Real.log w / Real.log z) + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * (1 + Real.log 4) / Real.log 2, by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity, ?_⟩
  intro T hT z w hz hzw
  set S := (Finset.range (⌊w⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ≡ 1 [MOD 2 ^ T])
  have hz1 : (1 : ℝ) ≤ z := le_trans (one_le_pow₀ (by norm_num)) hz
  have hz0 : 0 < z := by linarith
  set i₀ := Nat.log 2 ⌈z⌉₊ with hi₀
  set i₁ := Nat.log 2 ⌊w⌋₊ with hi₁
  -- `i₀ ≥ 2T + 2`
  have hi₀T : 2 * T + 2 ≤ i₀ := by
    apply Nat.le_log_of_pow_le (by norm_num)
    have : (2 : ℝ) ^ (2 * T + 2) ≤ ⌈z⌉₊ := le_trans hz (Nat.le_ceil z)
    exact_mod_cast this
  -- every `ℓ ∈ S` lies in a block `i ∈ [i₀, i₁]`
  have hmaps : ∀ ℓ ∈ S, Nat.log 2 ℓ ∈ Icc i₀ i₁ := by
    intro ℓ hℓ
    simp only [S, mem_filter, mem_range] at hℓ
    rw [mem_Icc]
    constructor
    · exact Nat.log_mono_right (Nat.ceil_le.2 hℓ.2.2.1)
    · exact Nat.log_mono_right (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hblock : ∀ i ∈ Icc i₀ i₁, ∑ ℓ ∈ S with Nat.log 2 ℓ = i, (1 : ℝ) / ℓ ≤
      4 / ((2 : ℝ) ^ T * (((i : ℝ) - T) * Real.log 2)) := by
    intro i hi
    rw [mem_Icc] at hi
    refine le_trans ?_ (block T i hT (by omega))
    apply sum_le_sum_of_subset_of_nonneg
    · intro ℓ hℓ
      simp only [S, mem_filter, mem_range] at hℓ ⊢
      refine ⟨?_, hℓ.1.2.1, hℓ.1.2.2.2, hℓ.2⟩
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ℓ
      rw [hℓ.2] at this
      exact this
    · intro ℓ _ _; positivity
  by_cases hii : i₀ ≤ i₁
  · have hTa : T < i₀ := by omega
    have hsum := sum_le_sum hblock
    have e : ∀ i ∈ Icc i₀ i₁, 4 / ((2 : ℝ) ^ T * (((i : ℝ) - T) * Real.log 2)) =
        4 / ((2 : ℝ) ^ T * Real.log 2) * (1 / ((i : ℝ) - T)) := by
      intro i _
      field_simp
    rw [sum_congr rfl e, ← mul_sum] at hsum
    have hH := harmonic T i₀ hTa i₁ hii
    -- the log ratio
    have hw1 : (1 : ℝ) ≤ w := by linarith
    have hfw : (1 : ℕ) ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw1)
    have hi₁w : (i₁ : ℝ) ≤ Real.log w / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      have h1 : 2 ^ i₁ ≤ ⌊w⌋₊ := Nat.pow_log_le_self 2 (by omega)
      have h2 : (2 : ℝ) ^ i₁ ≤ w := le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_pow] at h3
      linarith
    have hi₀z : Real.log z / Real.log 2 ≤ i₀ + 2 := by
      rw [div_le_iff₀ hlog2]
      have h1 : ⌈z⌉₊ < 2 ^ (i₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : z ≤ (2 : ℝ) ^ (i₀ + 1) := le_trans (Nat.le_ceil z) (by exact_mod_cast h1.le)
      have h3 := Real.log_le_log hz0 h2
      rw [Real.log_pow] at h3
      push_cast at h3
      nlinarith
    have hlz : 0 < Real.log z := by
      apply Real.log_pos
      have : (2 : ℝ) ≤ 2 ^ (2 * T + 2) := le_self_pow₀ (by norm_num) (by omega)
      linarith
    have hlzw : Real.log z ≤ Real.log w := Real.log_le_log hz0 hzw
    have hiT0 : (0 : ℝ) < (i₀ : ℝ) - T := by
      have : (T : ℝ) < i₀ := by exact_mod_cast hTa
      linarith
    have hi₀big : (2 * T + 2 : ℝ) ≤ i₀ := by exact_mod_cast hi₀T
    have hratio : ((i₁ : ℝ) - T) / ((i₀ : ℝ) - T) ≤ 4 * (Real.log w / Real.log z) := by
      rw [div_le_iff₀ hiT0]
      have hA : (i₁ : ℝ) - T ≤ Real.log w / Real.log 2 := by
        have : (0 : ℝ) ≤ T := by positivity
        linarith
      have hB : Real.log z / Real.log 2 ≤ 2 * ((i₀ : ℝ) - T) := by
        have : (1 : ℝ) ≤ T := by exact_mod_cast hT
        linarith
      have hC : Real.log w / Real.log 2 = (Real.log w / Real.log z) * (Real.log z / Real.log 2) := by
        field_simp
      have hD : 0 ≤ Real.log w / Real.log z := div_nonneg (by linarith) hlz.le
      nlinarith
    have hratio0 : 0 < ((i₁ : ℝ) - T) / ((i₀ : ℝ) - T) := by
      apply div_pos _ hiT0
      have : (i₀ : ℝ) ≤ i₁ := by exact_mod_cast hii
      linarith
    have hlogr : Real.log (((i₁ : ℝ) - T) / ((i₀ : ℝ) - T)) ≤ Real.log 4 + Real.log (Real.log w / Real.log z) := by
      have hpos : 0 < Real.log w / Real.log z := div_pos (by linarith) hlz
      rw [← Real.log_mul (by norm_num) hpos.ne']
      exact Real.log_le_log hratio0 hratio
    have h1a : 1 / ((i₀ : ℝ) - T) ≤ 1 := by
      rw [div_le_one hiT0]
      have : (1 : ℝ) ≤ T := by exact_mod_cast hT
      linarith
    have hL0 : 0 ≤ Real.log (Real.log w / Real.log z) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hlz]; linarith
    have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hK0 : 0 < 4 / ((2 : ℝ) ^ T * Real.log 2) := by positivity
    calc ∑ i ∈ Icc i₀ i₁, ∑ ℓ ∈ S with Nat.log 2 ℓ = i, (1 : ℝ) / ℓ
        ≤ 4 / ((2 : ℝ) ^ T * Real.log 2) * ∑ i ∈ Icc i₀ i₁, (1 : ℝ) / ((i : ℝ) - T) := hsum
      _ ≤ 4 / ((2 : ℝ) ^ T * Real.log 2) * (1 + (Real.log 4 + Real.log (Real.log w / Real.log z))) := by
          apply mul_le_mul_of_nonneg_left _ hK0.le
          linarith
      _ ≤ 4 / ((2 : ℝ) ^ T * Real.log 2) * ((1 + Real.log 4) * (Real.log (Real.log w / Real.log z) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hK0.le
          nlinarith
      _ = 4 * (1 + Real.log 4) / Real.log 2 / 2 ^ T * (Real.log (Real.log w / Real.log z) + 1) := by
          field_simp
  · have : Icc i₀ i₁ = ∅ := Icc_eq_empty (by omega)
    rw [this, sum_empty]
    have hL0 : 0 ≤ Real.log (Real.log w / Real.log z) := by
      have hlz : 0 < Real.log z := by
        apply Real.log_pos
        have : (2 : ℝ) ≤ 2 ^ (2 * T + 2) := le_self_pow₀ (by norm_num) (by omega)
        linarith
      apply Real.log_nonneg
      rw [le_div_iff₀ hlz, one_mul]; exact Real.log_le_log hz0 hzw
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
