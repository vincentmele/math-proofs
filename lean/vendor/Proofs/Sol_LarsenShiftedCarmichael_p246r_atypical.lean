/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_atypical`, Prove2Me theorem bdc0c967-4275-525c-8ae3-c93e63c1cc91
  https://prove2.me/theorems/bdc0c967-4275-525c-8ae3-c93e63c1cc91
Submission fa272b7c-466e-4028-b2a0-cb0b77cdb449 by vincentmele,
  submitted 2026-12-30 01:02 UTC, accepted 2026-12-30 01:04 UTC.
Statement by vincentmele, published 2026-12-30 00:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:04 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_atypical`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_ArtinBV
import Theorems.Thm_ArtinPrimitiveRoots_multiplicative_large_sieve

/-!
# Few atypical moduli (Larsen's (2), p. 21)

The multiplicative large sieve with `a_m = 1` on the set `𝒮` of products of `2s` distinct elements of `Q₀`
(all `≤ y^{2s}`) and moduli `n ≤ y^s`: every atypical `n` contributes at least `(|𝒮|/4)²`, so the number of atypical
`n` times `|𝒮|` is at most `16 (2 y^{2s} + 13 y^{2s})`.
-/

namespace LarsenShiftedCarmichael

open Finset

private theorem atyp_per_d (B : ℝ) {d : ℕ} (hd1 : 1 ≤ d) (f : DirichletCharacter ℂ d → ℝ)
    (hf : ∀ χ, 0 ≤ f χ) (χ : DirichletCharacter ℂ d) (hχ : χ ∈ ArtinPrimitiveRoots.primChars d)
    (hbig : (B / 4) ^ 2 ≤ f χ) :
    (B / 4) ^ 2 ≤ ((d : ℝ) / d.totient) * ∑ χ ∈ ArtinPrimitiveRoots.primChars d, f χ := by
  have h2 : f χ ≤ ∑ χ ∈ ArtinPrimitiveRoots.primChars d, f χ :=
    Finset.single_le_sum (fun χ _ => hf χ) hχ
  have h3 : (1 : ℝ) ≤ (d : ℝ) / d.totient := by
    have htp : 0 < d.totient := Nat.totient_pos.2 (by omega)
    rw [le_div_iff₀ (by exact_mod_cast htp), one_mul]
    exact_mod_cast Nat.totient_le d
  have h4 : 0 ≤ ∑ χ ∈ ArtinPrimitiveRoots.primChars d, f χ := Finset.sum_nonneg fun χ _ => hf χ
  exact le_trans (hbig.trans h2) (le_mul_of_one_le_left h4 h3)

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_atypical (Q₀ : Finset ℕ) (hQ : ∀ q ∈ Q₀, q.Prime) (y : ℝ) (hy : 1 ≤ y)
    (hQy : ∀ q ∈ Q₀, (q : ℝ) ≤ y) (s : ℕ) :
    (((Finset.Icc 1 ⌊y ^ s⌋₊).filter (fun n => ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧
        (Q₀.card.choose (2 * s) : ℝ) / 4 <
          ‖∑ U ∈ Q₀.powersetCard (2 * s), χ ((∏ q ∈ U, q : ℕ) : ZMod n)‖)).card : ℝ) *
      (Q₀.card.choose (2 * s) : ℝ) ≤ 240 * y ^ (2 * s) := by
  classical
  set B : ℝ := (Q₀.card.choose (2 * s) : ℝ) with hB
  set At := (Finset.Icc 1 ⌊y ^ s⌋₊).filter (fun n => ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧
        B / 4 < ‖∑ U ∈ Q₀.powersetCard (2 * s), χ ((∏ q ∈ U, q : ℕ) : ZMod n)‖) with hAt
  set R : ℕ := ⌊y ^ s⌋₊ with hR
  set H : ℕ := ⌊y ^ (2 * s)⌋₊ with hH
  have hys : 1 ≤ y ^ s := one_le_pow₀ hy
  have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.2 (by
    have := Nat.floor_pos.2 hys; omega)
  -- the set of products
  set S := (Q₀.powersetCard (2 * s)).image (fun U => ∏ q ∈ U, q) with hS
  have hinj : Set.InjOn (fun U : Finset ℕ => ∏ q ∈ U, q) (Q₀.powersetCard (2 * s)) := by
    intro U hU U' hU' h
    have h1 := Nat.primeFactors_prod (fun p hp => hQ p ((Finset.mem_powersetCard.1 hU).1 hp))
    have h2 := Nat.primeFactors_prod (fun p hp => hQ p ((Finset.mem_powersetCard.1 hU').1 hp))
    simp only at h
    rw [← h1, ← h2, h]
  have hScard : S.card = Q₀.card.choose (2 * s) := by
    rw [hS, Finset.card_image_of_injOn hinj, Finset.card_powersetCard]
  have hSsub : S ⊆ Finset.Ioc 0 (0 + H) := by
    intro m hm
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨hUQ, hUc⟩ := Finset.mem_powersetCard.1 hU
    refine Finset.mem_Ioc.2 ⟨Finset.prod_pos fun q hq => (hQ q (hUQ hq)).pos, ?_⟩
    rw [zero_add]
    apply Nat.le_floor
    push_cast
    calc ∏ q ∈ U, (q : ℝ) ≤ ∏ q ∈ U, y :=
          Finset.prod_le_prod (fun q _ => Nat.cast_nonneg q) (fun q hq => hQy q (hUQ hq))
      _ = y ^ (2 * s) := by rw [Finset.prod_const, hUc]
  set a : ℕ → ℂ := fun n => if n ∈ S then 1 else 0 with ha
  have hLS := ArtinPrimitiveRoots.multiplicative_large_sieve R 0 H hR1 a
  have hsum_a : ∀ {d : ℕ} (χ : DirichletCharacter ℂ d),
      ∑ n ∈ Finset.Ioc 0 (0 + H), a n * χ n =
        ∑ U ∈ Q₀.powersetCard (2 * s), χ ((∏ q ∈ U, q : ℕ) : ZMod d) := by
    intro d χ
    simp only [ha, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hSsub, hS,
      Finset.sum_image hinj]
  have hnorm_a : ∑ n ∈ Finset.Ioc 0 (0 + H), ‖a n‖ ^ 2 = B := by
    simp only [ha]
    rw [hB, ← hScard]
    have : ∀ n, ‖(if n ∈ S then (1 : ℂ) else 0)‖ ^ 2 = if n ∈ S then (1 : ℝ) else 0 := by
      intro n; split_ifs <;> simp
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hSsub]
    simp
  rw [hnorm_a] at hLS
  -- lower bound for the left side
  have hB0 : 0 ≤ B := by positivity
  have hlow : (At.card : ℝ) * (B / 4) ^ 2 ≤
      ∑ d ∈ Finset.Icc 1 R, ((d : ℝ) / d.totient) *
        ∑ χ ∈ ArtinPrimitiveRoots.primChars d, ‖∑ n ∈ Finset.Ioc 0 (0 + H), a n * χ n‖ ^ 2 := by
    have hAtsub : At ⊆ Finset.Icc 1 R := Finset.filter_subset _ _
    calc (At.card : ℝ) * (B / 4) ^ 2 = ∑ d ∈ At, (B / 4) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ At, ((d : ℝ) / d.totient) *
            ∑ χ ∈ ArtinPrimitiveRoots.primChars d, ‖∑ n ∈ Finset.Ioc 0 (0 + H), a n * χ n‖ ^ 2 := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hdI, χ, hprim, hbig⟩ := Finset.mem_filter.1 hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hdI).1
          have hχmem : χ ∈ ArtinPrimitiveRoots.primChars d := by
            simp only [ArtinPrimitiveRoots.primChars, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hprim
          refine atyp_per_d B hd1 (fun χ => ‖∑ n ∈ Finset.Ioc 0 (0 + H), a n * χ n‖ ^ 2)
            (fun _ => by positivity) χ hχmem ?_
          show (B / 4) ^ 2 ≤ ‖∑ n ∈ Finset.Ioc 0 (0 + H), a n * χ n‖ ^ 2
          rw [hsum_a χ]
          exact pow_le_pow_left₀ (by positivity) hbig.le 2
      _ ≤ ∑ d ∈ Finset.Icc 1 R, ((d : ℝ) / d.totient) *
            ∑ χ ∈ ArtinPrimitiveRoots.primChars d, ‖∑ n ∈ Finset.Ioc 0 (0 + H), a n * χ n‖ ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hAtsub fun d _ _ => ?_
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hRle : ((R : ℝ)) ^ 2 ≤ y ^ (2 * s) := by
    have : (R : ℝ) ≤ y ^ s := Nat.floor_le (by positivity)
    calc ((R : ℝ)) ^ 2 ≤ (y ^ s) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
      _ = y ^ (2 * s) := by rw [← pow_mul, mul_comm]
  have hHle : (H : ℝ) ≤ y ^ (2 * s) := Nat.floor_le (by positivity)
  have hcomb : (At.card : ℝ) * (B / 4) ^ 2 ≤ (2 * (R : ℝ) ^ 2 + 13 * H) * B := le_trans hlow hLS
  show (At.card : ℝ) * B ≤ 240 * y ^ (2 * s)
  rcases eq_or_lt_of_le hB0 with hBz | hBpos
  · rw [← hBz, mul_zero]; positivity
  · have h1 : (At.card : ℝ) * B * B ≤ 16 * (2 * (R : ℝ) ^ 2 + 13 * H) * B := by
      have : (At.card : ℝ) * (B / 4) ^ 2 = (At.card : ℝ) * B * B / 16 := by ring
      rw [this] at hcomb
      linarith
    have h2 : (At.card : ℝ) * B ≤ 16 * (2 * (R : ℝ) ^ 2 + 13 * H) := le_of_mul_le_mul_right h1 hBpos
    linarith
