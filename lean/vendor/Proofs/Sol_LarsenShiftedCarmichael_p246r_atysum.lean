/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_atysum`, Prove2Me theorem 6524b549-52e7-509c-85ac-0cfefc0a2d81
  https://prove2.me/theorems/6524b549-52e7-509c-85ac-0cfefc0a2d81
Submission 6d19b7fc-589f-41e4-94d5-f583c9e07145 by vincentmele,
  submitted 2026-12-30 01:12 UTC, accepted 2026-12-30 01:13 UTC.
Statement by vincentmele, published 2026-12-30 00:52 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_atysum`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246r_atypical

/-!
# The expected number of atypical products in the random set (Larsen, p. 22)

Products of `s` distinct elements of `Q₀` are distinct integers `≤ y^s`, so there are at most as many atypical ones as
atypical `n ≤ y^s`, which `p246r_atypical` bounds by `240 y^{2s} / C(N, 2s)`; with `C(N, 2s) ≥ (N/(4s))^{2s}` each
`s` contributes at most `240 r^s`, and `Σ_{s ≥ 1} 240 r^s ≤ 480 r` for `r ≤ 1/2`.
-/

namespace LarsenShiftedCarmichael

open Finset

/-- `C(N, k) ≥ (N/(2k))^k` for `2k ≤ N + 2`, `k ≥ 1`. -/
private theorem choose_lower (N k : ℕ) (hk : 1 ≤ k) (hkN : 2 * k ≤ N) :
    ((N : ℝ) / (2 * k)) ^ k ≤ (N.choose k : ℝ) := by
  have h := Nat.pow_le_choose (α := ℝ) k N
  have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hbase : (N : ℝ) / 2 ≤ ((N + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have : (2 * k : ℝ) ≤ N := by exact_mod_cast hkN
    linarith
  calc ((N : ℝ) / (2 * k)) ^ k = ((N : ℝ) / 2) ^ k / (k : ℝ) ^ k := by rw [← div_pow, div_div]
    _ ≤ ((N + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := by
        apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase k) hfpos hfac
    _ ≤ (N.choose k : ℝ) := h

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_atysum (y : ℝ) (hy : 1 ≤ y) (Q₀ : Finset ℕ) (hQ : ∀ q ∈ Q₀, q.Prime ∧ (q : ℝ) ≤ y)
    (m : ℕ) (π₃ r : ℝ) (hπ₃ : 0 ≤ π₃) (hm : 4 * m ≤ Q₀.card)
    (hr : 16 * (m : ℝ) ^ 2 * y ^ 2 * π₃ ≤ r * (Q₀.card : ℝ) ^ 2) (hr0 : 0 ≤ r) (hr2 : r ≤ 1 / 2) :
    ∑ T ∈ Q₀.powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ m ∧
        ∃ χ : DirichletCharacter ℂ (∏ q ∈ T, q), χ.IsPrimitive ∧
          (Q₀.card.choose (2 * T.card) : ℝ) / 4 <
            ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖),
      π₃ ^ T.card ≤ 480 * r := by
  set N := Q₀.card with hN
  set 𝔅 := Q₀.powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ m ∧
        ∃ χ : DirichletCharacter ℂ (∏ q ∈ T, q), χ.IsPrimitive ∧
          (N.choose (2 * T.card) : ℝ) / 4 <
            ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖) with h𝔅
  have hQp : ∀ q ∈ Q₀, q.Prime := fun q hq => (hQ q hq).1
  -- group by the size s
  have hmaps : ((𝔅 : Set (Finset ℕ))).MapsTo (fun T => T.card) (Finset.Icc 1 m) := by
    intro T hT
    simp only [h𝔅, Finset.coe_filter, Set.mem_ofPred_eq] at hT
    exact Finset.mem_Icc.2 ⟨hT.2.1, hT.2.2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ s ∈ Finset.Icc 1 m, ∑ T ∈ 𝔅.filter (fun T => T.card = s), π₃ ^ T.card ≤ 240 * r ^ s := by
    intro s hs
    obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.1 hs
    rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.1 hT).2]), Finset.sum_const,
      nsmul_eq_mul]
    -- injection into the atypical moduli
    set At := (Finset.Icc 1 ⌊y ^ s⌋₊).filter (fun n => ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧
        (N.choose (2 * s) : ℝ) / 4 <
          ‖∑ U ∈ Q₀.powersetCard (2 * s), χ ((∏ q ∈ U, q : ℕ) : ZMod n)‖) with hAt
    have hinj : ((𝔅.filter fun T => T.card = s).card) ≤ At.card := by
      refine Finset.card_le_card_of_injOn (fun T => ∏ q ∈ T, q) ?_ ?_
      · intro T hT
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, h𝔅, Finset.mem_filter, Finset.mem_powerset] at hT
        obtain ⟨⟨hTQ, _, _, χ, hχ, hbig⟩, hTs⟩ := hT
        simp only [hAt, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc]
        refine ⟨⟨Finset.prod_pos fun q hq => (hQp q (hTQ hq)).pos, ?_⟩, χ, hχ, ?_⟩
        · apply Nat.le_floor
          push_cast
          calc ∏ q ∈ T, (q : ℝ) ≤ ∏ q ∈ T, y :=
                Finset.prod_le_prod (fun q _ => Nat.cast_nonneg q) (fun q hq => (hQ q (hTQ hq)).2)
            _ = y ^ s := by rw [Finset.prod_const, hTs]
        · rw [← hTs]; exact hbig
      · intro T hT T' hT' h
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, h𝔅, Finset.mem_filter, Finset.mem_powerset] at hT hT'
        have h1 := Nat.primeFactors_prod (fun p hp => hQp p (hT.1.1 hp))
        have h2 := Nat.primeFactors_prod (fun p hp => hQp p (hT'.1.1 hp))
        simp only at h
        rw [← h1, ← h2, h]
    have hAt := p246r_atypical Q₀ hQp y hy (fun q hq => (hQ q hq).2) s
    have h2s : 2 * (2 * s) ≤ N := by omega
    have hcl := choose_lower N (2 * s) (by omega) h2s
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    have hN0 : (0 : ℝ) < N := by
      have : 0 < N := by omega
      exact_mod_cast this
    have hcpos : (0 : ℝ) < ((N : ℝ) / (2 * (2 * s : ℕ))) ^ (2 * s) := by positivity
    have hBpos : (0 : ℝ) < (N.choose (2 * s) : ℝ) := lt_of_lt_of_le hcpos hcl
    -- #𝔅_s ≤ 240 y^{2s} / C(N, 2s)
    have hcnt : ((𝔅.filter fun T => T.card = s).card : ℝ) ≤ 240 * y ^ (2 * s) / (N.choose (2 * s) : ℝ) := by
      rw [le_div_iff₀ hBpos]
      calc ((𝔅.filter fun T => T.card = s).card : ℝ) * (N.choose (2 * s) : ℝ)
          ≤ (At.card : ℝ) * (N.choose (2 * s) : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hinj) hBpos.le
        _ ≤ 240 * y ^ (2 * s) := hAt
    have hπs : 0 ≤ π₃ ^ s := pow_nonneg hπ₃ s
    calc ((𝔅.filter fun T => T.card = s).card : ℝ) * π₃ ^ s
        ≤ 240 * y ^ (2 * s) / (N.choose (2 * s) : ℝ) * π₃ ^ s := mul_le_mul_of_nonneg_right hcnt hπs
      _ ≤ 240 * y ^ (2 * s) / ((N : ℝ) / (2 * (2 * s : ℕ))) ^ (2 * s) * π₃ ^ s := by
          apply mul_le_mul_of_nonneg_right _ hπs
          exact div_le_div_of_nonneg_left (by positivity) hcpos hcl
      _ = 240 * (16 * (s : ℝ) ^ 2 * y ^ 2 * π₃ / (N : ℝ) ^ 2) ^ s := by
          have hNne : (N : ℝ) ≠ 0 := hN0.ne'
          rw [div_pow, div_div_eq_mul_div, mul_div_assoc]
          push_cast
          rw [pow_mul, pow_mul, pow_mul]
          field_simp
          have hpow : (N : ℝ) ^ (s * 2) * ((N : ℝ)⁻¹) ^ (s * 2) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hNne, one_pow]
          linear_combination (-(y ^ (s * 2) * (s : ℝ) ^ (s * 2) * π₃ ^ s * 16 ^ s)) * hpow
      _ ≤ 240 * r ^ s := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply pow_le_pow_left₀ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          have hsm' : (s : ℝ) ≤ m := by exact_mod_cast hsm
          have : 16 * (s : ℝ) ^ 2 * y ^ 2 * π₃ ≤ 16 * (m : ℝ) ^ 2 * y ^ 2 * π₃ := by
            have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ s) hsm' 2
            have hy2 : 0 ≤ y ^ 2 * π₃ := by positivity
            nlinarith
          linarith
  calc ∑ s ∈ Finset.Icc 1 m, ∑ T ∈ 𝔅.filter (fun T => T.card = s), π₃ ^ T.card
      ≤ ∑ s ∈ Finset.Icc 1 m, 240 * r ^ s := Finset.sum_le_sum hfib
    _ = 240 * ∑ s ∈ Finset.Ico 1 (m + 1), r ^ s := by
        rw [← Finset.mul_sum]; rfl
    _ ≤ 240 * (r ^ 1 / (1 - r)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact geom_sum_Ico_le_of_lt_one hr0 (by linarith)
    _ ≤ 480 * r := by
        have : r / (1 - r) ≤ 2 * r := by rw [div_le_iff₀ (by linarith)]; nlinarith
        rw [pow_one]; linarith
