/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_bt_recip`, Prove2Me theorem 2fcb7e6d-097c-5b86-8267-4759e8083902
  https://prove2.me/theorems/2fcb7e6d-097c-5b86-8267-4759e8083902
Submission a5cc3618-824a-4ea8-8d46-803acde7413a by vincentmele,
  submitted 2026-12-30 02:21 UTC, accepted 2026-12-30 02:23 UTC.
Statement by vincentmele, published 2026-12-30 02:12 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:23 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_bt_recip`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_ABCarmichael_brun_titchmarsh_mv

/-!
# Reciprocals of primes `≡ 1 (mod r)` from the Brun–Titchmarsh inequality

Split `(A, B]` into the `J = ⌈log₂(B/A)⌉` dyadic blocks `(A 2^j, A 2^{j+1}]`; by Brun–Titchmarsh (in the
Montgomery–Vaughan form) a block holds at most `2t/(φ(r) log(t/r))` primes `≡ 1 (mod r)`, `t = A 2^j`, so it
contributes at most `2/(φ(r) log(A/r))` to the sum.
-/

namespace P246uBt

open Finset

private lemma block (r : ℕ) (hr : 1 ≤ r) (t : ℝ) (ht : 2 * (r : ℝ) ≤ t) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, ℓ.Prime ∧ t < ℓ ∧ (ℓ : ℝ) ≤ 2 * t ∧ ℓ ≡ 1 [MOD r]) :
    ∑ ℓ ∈ S, (1 : ℝ) / ℓ ≤ 2 / (Nat.totient r * Real.log (t / r)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have ht0 : 0 < t := by linarith
  have hbt := ABCarmichael.brun_titchmarsh_mv r 1 t t hr (by linarith) isCoprime_one_left ht0.le
  have hsub : (S : Set ℕ) ⊆ {p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + t ∧ (p : ℤ) ≡ 1 [ZMOD r]} := by
    intro ℓ hℓ
    obtain ⟨h1, h2, h3, h4⟩ := hS ℓ hℓ
    refine ⟨h1, h2, by linarith, ?_⟩
    have := (Int.natCast_modEq_iff (a := ℓ) (b := 1) (n := r)).2 h4
    simpa using this
  have hfin : {p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + t ∧ (p : ℤ) ≡ 1 [ZMOD r]}.Finite := by
    apply (Set.finite_Iic ⌊t + t⌋₊).subset
    intro p hp
    exact Nat.le_floor hp.2.2.1
  have hcard : (S.card : ℝ) ≤ 2 * t / ((Nat.totient r : ℝ) * Real.log (t / r)) := by
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at this
    exact le_trans (by exact_mod_cast this) hbt
  have hterm : ∀ ℓ ∈ S, (1 : ℝ) / ℓ ≤ 1 / t := by
    intro ℓ hℓ
    exact one_div_le_one_div_of_le ht0 (hS ℓ hℓ).2.1.le
  have hphi : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.2 hr
  have hlog : 0 < Real.log (t / r) := Real.log_pos (by rw [one_lt_div hr0]; linarith)
  calc ∑ ℓ ∈ S, (1 : ℝ) / ℓ ≤ ∑ ℓ ∈ S, 1 / t := Finset.sum_le_sum hterm
    _ = S.card / t := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * t / ((Nat.totient r : ℝ) * Real.log (t / r))) / t := by gcongr
    _ = 2 / (Nat.totient r * Real.log (t / r)) := by field_simp

end P246uBt

open P246uBt Finset in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_bt_recip :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (A B : ℝ), 1 ≤ r → 2 * (r : ℝ) ≤ A → A ≤ B →
      ∑ ℓ ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ A < (ℓ : ℝ) ∧ ℓ ≡ 1 [MOD r]), (1 : ℝ) / ℓ ≤
        C * (Real.log (B / A) + 1) / (Nat.totient r * Real.log (A / r)) := by
  refine ⟨2 / Real.log 2, by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); positivity,
    fun r A B hr hA hAB => ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hphi : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.2 hr
  have hlogA : 0 < Real.log (A / r) := Real.log_pos (by rw [one_lt_div hr0]; linarith)
  set s := (Finset.Icc 1 ⌊B⌋₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ A < (ℓ : ℝ) ∧ ℓ ≡ 1 [MOD r]) with hs
  set J : ℕ := ⌈Real.logb 2 (B / A)⌉₊ with hJ
  have hBA1 : 1 ≤ B / A := by rw [le_div_iff₀ hA0]; linarith
  have hlogBA : 0 ≤ Real.log (B / A) := Real.log_nonneg hBA1
  have hJpow : B ≤ A * 2 ^ J := by
    have h1 : Real.logb 2 (B / A) ≤ J := Nat.le_ceil _
    have h2 : B / A ≤ (2 : ℝ) ^ (J : ℝ) := by
      rw [← Real.rpow_logb (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) ≠ 1 by norm_num) (show 0 < B / A by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [Real.rpow_natCast] at h2
    rw [div_le_iff₀ hA0] at h2; linarith
  have hJle : (J : ℝ) ≤ Real.log (B / A) / Real.log 2 + 1 := by
    have h : (J : ℝ) < Real.logb 2 (B / A) + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg (show (1:ℝ) < 2 by norm_num) hBA1)
    rw [Real.logb] at h; linarith
  -- every element of `s` lies in some dyadic block
  have hcover : ∀ ℓ ∈ s, ∃ j ∈ Finset.range J, A * 2 ^ j < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ A * 2 ^ (j + 1) := by
    intro ℓ hℓ
    rw [hs, Finset.mem_filter, Finset.mem_Icc] at hℓ
    have hℓB : (ℓ : ℝ) ≤ B := le_trans (by exact_mod_cast hℓ.1.2) (Nat.floor_le hB0.le)
    have hex : ∃ j, (ℓ : ℝ) ≤ A * 2 ^ (j + 1) := ⟨J, by
      have : A * 2 ^ J ≤ A * 2 ^ (J + 1) := by
        apply mul_le_mul_of_nonneg_left _ hA0.le
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith⟩
    classical
    set j₀ := Nat.find hex with hj₀
    have hj₀spec : (ℓ : ℝ) ≤ A * 2 ^ (j₀ + 1) := Nat.find_spec hex
    refine ⟨j₀, ?_, ?_, hj₀spec⟩
    · rw [Finset.mem_range]
      by_contra h
      push Not at h
      -- then `j₀ - 1 + 1 ≥ J` also works, contradicting minimality, unless `j₀ = 0`
      rcases Nat.eq_zero_or_pos j₀ with h0 | h0
      · -- `J = 0`: then `B ≤ A < ℓ ≤ B`
        have hJ0 : J = 0 := by omega
        rw [hJ0, pow_zero, mul_one] at hJpow
        linarith [hℓ.2.2.1]
      · have hmin := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
        apply hmin
        have : A * 2 ^ J ≤ A * 2 ^ (j₀ - 1 + 1) := by
          apply mul_le_mul_of_nonneg_left _ hA0.le
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
    · rcases Nat.eq_zero_or_pos j₀ with h0 | h0
      · rw [h0, pow_zero, mul_one]; exact hℓ.2.2.1
      · have hmin := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
        push Not at hmin
        rwa [show j₀ - 1 + 1 = j₀ by omega] at hmin
  -- sum over the blocks
  have hsplit : ∑ ℓ ∈ s, (1 : ℝ) / ℓ ≤
      ∑ j ∈ Finset.range J, ∑ ℓ ∈ s.filter (fun ℓ : ℕ => A * 2 ^ j < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ A * 2 ^ (j + 1)),
        (1 : ℝ) / ℓ := by
    rw [Finset.sum_comm' (t' := s) (s' := fun ℓ => (Finset.range J).filter
      (fun j => A * 2 ^ j < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ A * 2 ^ (j + 1)))]
    · apply Finset.sum_le_sum
      intro ℓ hℓ
      obtain ⟨j, hj, hj1⟩ := hcover ℓ hℓ
      rw [Finset.sum_const, nsmul_eq_mul]
      have hne : 1 ≤ ((Finset.range J).filter
          (fun j => A * 2 ^ j < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ A * 2 ^ (j + 1))).card :=
        Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, hj1⟩⟩
      have hnn : (0 : ℝ) ≤ 1 / ℓ := by positivity
      have : (1 : ℝ) ≤ ((Finset.range J).filter
          (fun j => A * 2 ^ j < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ A * 2 ^ (j + 1))).card := by exact_mod_cast hne
      nlinarith
    · intro j ℓ
      simp only [Finset.mem_filter]
      tauto
  have hblock : ∀ j ∈ Finset.range J,
      ∑ ℓ ∈ s.filter (fun ℓ : ℕ => A * 2 ^ j < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ A * 2 ^ (j + 1)), (1 : ℝ) / ℓ ≤
        2 / (Nat.totient r * Real.log (A / r)) := by
    intro j _
    have ht : 2 * (r : ℝ) ≤ A * 2 ^ j := by
      have : A ≤ A * 2 ^ j := le_mul_of_one_le_right hA0.le (one_le_pow₀ (by norm_num))
      linarith
    have h1 := block r hr (A * 2 ^ j) ht
      (s.filter (fun ℓ : ℕ => A * 2 ^ j < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ A * 2 ^ (j + 1))) (by
      intro ℓ hℓ
      obtain ⟨hs1, hb⟩ := Finset.mem_filter.1 hℓ
      obtain ⟨_, hpr, _, hmod⟩ := Finset.mem_filter.1 hs1
      refine ⟨hpr, hb.1, ?_, hmod⟩
      have := hb.2; rw [pow_succ] at this; linarith)
    refine h1.trans ?_
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply mul_le_mul_of_nonneg_left _ hphi.le
    apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_right _ hr0.le
    exact le_mul_of_one_le_right hA0.le (one_le_pow₀ (by norm_num))
  calc ∑ ℓ ∈ s, (1 : ℝ) / ℓ ≤ _ := hsplit
    _ ≤ ∑ j ∈ Finset.range J, 2 / (Nat.totient r * Real.log (A / r)) := Finset.sum_le_sum hblock
    _ = J * (2 / (Nat.totient r * Real.log (A / r))) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    _ ≤ (Real.log (B / A) / Real.log 2 + 1) * (2 / (Nat.totient r * Real.log (A / r))) :=
        mul_le_mul_of_nonneg_right hJle (by positivity)
    _ ≤ ((Real.log (B / A) + 1) / Real.log 2) * (2 / (Nat.totient r * Real.log (A / r))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hl21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h1 : 1 ≤ 1 / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
        rw [add_div]
        linarith
    _ = 2 / Real.log 2 * (Real.log (B / A) + 1) / (Nat.totient r * Real.log (A / r)) := by ring
