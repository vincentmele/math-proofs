/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_base`, Prove2Me theorem a1f1df83-98b7-5d9e-94f0-3771a93b4c02
  https://prove2.me/theorems/a1f1df83-98b7-5d9e-94f0-3771a93b4c02
Submission 39bae5f3-762e-46f8-ac53-cf8c80a36ecd by vincentmele,
  submitted 2026-12-30 01:04 UTC, accepted 2026-12-30 01:07 UTC.
Statement by vincentmele, published 2026-12-30 00:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:07 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_base`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_lemma_3_2_moduli

/-!
# The set `𝒬⁽¹⁾`: Lemma 3.2 restricted to `q ≥ y/log⁴ y` and to one value of `ℓ = ω((q-1)/2)`

Lemma 3.2 gives `≥ C₀ y/log³ y` primes; at most `y/log⁴ y + 1` of them are below `y/log⁴ y`; every `(q-1)/2 < y` has
at most six prime factors `≥ y^{1/6-ι}` (as `7(1/6 - ι) > 1`); pigeonhole over `ℓ ∈ [2, 6]`.
-/

namespace LarsenShiftedCarmichael

open Finset Filter

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset Filter

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_base (t : ℤ) (ht : Odd t) (htE : ¬ InE t) (c : ℤ) (hc4 : c % 4 = 3)
    (hcK : ∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1)
    (hct : ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → jacobiSym t q = 1)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∃ (ℓ : ℕ) (Q₀ : Finset ℕ), 2 ≤ ℓ ∧ ℓ ≤ 6 ∧
      C * y / Real.log y ^ 3 ≤ (Q₀.card : ℝ) ∧
      ∀ q ∈ Q₀, q.Prime ∧ y / Real.log y ^ 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧
        (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] ∧ Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧
        ((q - 1) / 2).primeFactors.card = ℓ ∧
        ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ) := by
  classical
  obtain ⟨C₀, hC₀, y₁, hy₁⟩ := (lemma_3_2_moduli t ht htE c hc4 hcK hct ι hι).1
  -- y/log⁴ y + 1 ≤ (C₀/2) y/log³ y for large y
  have hev : ∀ᶠ y : ℝ in atTop, y / Real.log y ^ 4 + 1 ≤ C₀ / 2 * y / Real.log y ^ 3 := by
    have h1 := (Real.tendsto_log_atTop.eventually_ge_atTop (4 / C₀))
    have h2 := (isLittleO_log_rpow_rpow_atTop 3 (show (0 : ℝ) < 1 by norm_num)).bound
      (show (0 : ℝ) < C₀ / 4 by positivity)
    filter_upwards [h1, h2, eventually_ge_atTop (Real.exp 1)] with y hy1 hy2 hy3
    have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy3
    have hlog1 : 1 ≤ Real.log y := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hy3
    have hlpos : 0 < Real.log y := by linarith
    have hl3 : 0 < Real.log y ^ 3 := by positivity
    have hy2' : Real.log y ^ 3 ≤ C₀ / 4 * y := by
      have h := hy2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, abs_of_pos hy0,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_of_pos hl3] at h
      exact h
    have h4 : 4 ≤ C₀ * Real.log y := by
      have := (div_le_iff₀ hC₀).1 hy1; linarith
    have e1 : y / Real.log y ^ 4 ≤ C₀ / 4 * y / Real.log y ^ 3 := by
      calc y / Real.log y ^ 4 = (y / Real.log y ^ 3) * (1 / Real.log y) := by field_simp
        _ ≤ (y / Real.log y ^ 3) * (C₀ / 4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_iff₀ hlpos]; linarith
        _ = C₀ / 4 * y / Real.log y ^ 3 := by ring
    have e2 : (1 : ℝ) ≤ C₀ / 4 * y / Real.log y ^ 3 := by
      rw [le_div_iff₀ hl3]; linarith
    have e3 : C₀ / 2 * y / Real.log y ^ 3 = C₀ / 4 * y / Real.log y ^ 3 + C₀ / 4 * y / Real.log y ^ 3 := by
      ring
    linarith
  obtain ⟨y₂, hy₂⟩ := eventually_atTop.1 hev
  refine ⟨C₀ / 10, by positivity, max (max y₁ y₂) (Real.exp 1), fun y hy => ?_⟩
  have hyy₁ : y₁ ≤ y := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hy)
  have hyy₂ : y₂ ≤ y := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hy)
  have hye : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hye
  have hy1 : 1 < y := lt_of_lt_of_le (by have := Real.add_one_lt_exp (one_ne_zero); linarith) hye
  -- the set of Lemma 3.2 as a finset
  set P : ℕ → Prop := fun q => q.Prime ∧ (q : ℝ) ≤ y ∧ (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] ∧
      Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ 2 ≤ ((q - 1) / 2).primeFactors.card ∧
      ∀ ℓ ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ) with hP
  set S : Finset ℕ := (Finset.range (⌊y⌋₊ + 1)).filter P with hS
  have hSset : {q : ℕ | P q} = ↑S := by
    ext q
    simp only [Set.mem_setOf_eq, hS, Finset.coe_filter, Finset.mem_range]
    constructor
    · intro h; exact ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.1), h⟩
    · intro h; exact h.2
  have hScard : C₀ * y / Real.log y ^ 3 ≤ (S.card : ℝ) := by
    have := hy₁ y hyy₁
    rw [show ({q : ℕ | q.Prime ∧ (q : ℝ) ≤ y ∧ (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] ∧
        Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ 2 ≤ ((q - 1) / 2).primeFactors.card ∧
        ∀ ℓ ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ)} : Set ℕ) = ↑S from hSset,
      Set.ncard_coe_finset] at this
    exact this
  -- discard the small q
  set S' := S.filter (fun q : ℕ => y / Real.log y ^ 4 ≤ (q : ℝ)) with hS'
  have hsmall : ((S.filter (fun q : ℕ => ¬ y / Real.log y ^ 4 ≤ (q : ℝ))).card : ℝ) ≤ y / Real.log y ^ 4 + 1 := by
    have hsub : S.filter (fun q : ℕ => ¬ y / Real.log y ^ 4 ≤ (q : ℝ)) ⊆ Finset.range (⌊y / Real.log y ^ 4⌋₊ + 1) := by
      intro q hq
      have h := (Finset.mem_filter.1 hq).2
      push Not at h
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor h.le))
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    have hfl : (⌊y / Real.log y ^ 4⌋₊ : ℝ) ≤ y / Real.log y ^ 4 :=
      Nat.floor_le (by have := Real.log_nonneg hy1.le; positivity)
    calc ((S.filter (fun q : ℕ => ¬ y / Real.log y ^ 4 ≤ (q : ℝ))).card : ℝ) ≤ (⌊y / Real.log y ^ 4⌋₊ + 1 : ℕ) := by
          exact_mod_cast this
      _ ≤ y / Real.log y ^ 4 + 1 := by push_cast; linarith
  have hS'card : C₀ / 2 * y / Real.log y ^ 3 ≤ (S'.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun q : ℕ => y / Real.log y ^ 4 ≤ (q : ℝ))
    have h' : (S'.card : ℝ) + ((S.filter (fun q : ℕ => ¬ y / Real.log y ^ 4 ≤ (q : ℝ))).card : ℝ) = S.card := by
      exact_mod_cast h
    have := hy₂ y hyy₂
    have e : C₀ * y / Real.log y ^ 3 = 2 * (C₀ / 2 * y / Real.log y ^ 3) := by ring
    linarith
  -- ω((q-1)/2) ≤ 6
  have hω6 : ∀ q ∈ S', ((q - 1) / 2).primeFactors.card ≤ 6 := by
    intro q hq
    obtain ⟨hqS, _⟩ := Finset.mem_filter.1 hq
    obtain ⟨_, hPq⟩ := Finset.mem_filter.1 hqS
    obtain ⟨hqp, hqy, _, _, hsq, _, hbig⟩ := hPq
    by_contra h7
    push Not at h7
    have hm0 : (q - 1) / 2 ≠ 0 := by
      intro h0; rw [h0] at h7; simp at h7
    have hprod : ∏ p ∈ ((q - 1) / 2).primeFactors, p = (q - 1) / 2 := Nat.prod_primeFactors_of_squarefree hsq
    have hge : (y ^ ((1 : ℝ) / 6 - ι)) ^ ((q - 1) / 2).primeFactors.card ≤ (((q - 1) / 2 : ℕ) : ℝ) := by
      calc (y ^ ((1 : ℝ) / 6 - ι)) ^ ((q - 1) / 2).primeFactors.card
          = ∏ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ ((q - 1) / 2).primeFactors, (p : ℝ) :=
            Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => hbig p hp)
        _ = (((q - 1) / 2 : ℕ) : ℝ) := by rw [← Nat.cast_prod, hprod]
    have hyb : 1 ≤ y ^ ((1 : ℝ) / 6 - ι) := Real.one_le_rpow hy1.le (by linarith)
    have h7' : (y ^ ((1 : ℝ) / 6 - ι)) ^ 7 ≤ (y ^ ((1 : ℝ) / 6 - ι)) ^ ((q - 1) / 2).primeFactors.card :=
      pow_le_pow_right₀ hyb h7
    have hpow : (y ^ ((1 : ℝ) / 6 - ι)) ^ 7 = y ^ (7 * ((1 : ℝ) / 6 - ι)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; ring_nf
    have hlt : y < y ^ (7 * ((1 : ℝ) / 6 - ι)) := by
      calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
        _ < y ^ (7 * ((1 : ℝ) / 6 - ι)) := Real.rpow_lt_rpow_of_exponent_lt hy1 (by linarith)
    have hmq : (((q - 1) / 2 : ℕ) : ℝ) ≤ y := by
      have : (q - 1) / 2 ≤ q := by omega
      calc (((q - 1) / 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast this
        _ ≤ y := hqy
    linarith
  -- pigeonhole over ℓ ∈ [2, 6]
  have hmaps : ∀ q ∈ S', ((q - 1) / 2).primeFactors.card ∈ Finset.Icc 2 6 := by
    intro q hq
    have h2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).2.2.2.2.2.2.1
    exact Finset.mem_Icc.2 ⟨h2, hω6 q hq⟩
  have hb : (Finset.Icc 2 6).card • (C₀ / 10 * y / Real.log y ^ 3) ≤ (S'.card : ℝ) := by
    rw [Nat.card_Icc, nsmul_eq_mul]
    have : ((6 + 1 - 2 : ℕ) : ℝ) * (C₀ / 10 * y / Real.log y ^ 3) = C₀ / 2 * y / Real.log y ^ 3 := by
      norm_num; ring
    rw [this]; exact hS'card
  obtain ⟨ℓ, hℓ, hfib⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps
    ⟨2, by simp⟩ hb
  refine ⟨ℓ, S'.filter (fun q => ((q - 1) / 2).primeFactors.card = ℓ), (Finset.mem_Icc.1 hℓ).1,
    (Finset.mem_Icc.1 hℓ).2, hfib, fun q hq => ?_⟩
  obtain ⟨hqS', hqℓ⟩ := Finset.mem_filter.1 hq
  obtain ⟨hqS, hqbig⟩ := Finset.mem_filter.1 hqS'
  obtain ⟨_, hqp, hqy, hqc, hodd, hsq, _, hpf⟩ := Finset.mem_filter.1 hqS
  exact ⟨hqp, hqbig, hqy, hqc, hodd, hsq, hqℓ, hpf⟩
