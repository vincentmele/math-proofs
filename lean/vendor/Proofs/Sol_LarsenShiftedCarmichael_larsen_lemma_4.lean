/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.larsen_lemma_4`, Prove2Me theorem be2a7778-be44-56b5-b511-2013ba544c43
  https://prove2.me/theorems/be2a7778-be44-56b5-b511-2013ba544c43
Submission 7e349ec2-6581-40ec-93fe-68ea1e9252cf by vincentmele,
  submitted 2026-12-29 19:04 UTC, accepted 2026-12-29 19:06 UTC.
Statement by vincentmele, published 2026-12-26 21:53 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 19:06 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_4`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_BombieriVinogradov_VaughanMeanValue_vaughanMean_le_sourceScale_nat

/-!
Larsen's Lemma 4: `vaughanSum (x^{1/6}) 0 x 0 1 ≤ C x log⁴ x` for `x ≥ 2`.

Reduction to the platform's maximal Vaughan mean-value theorem
`BombieriVinogradov.VaughanMeanValue.vaughanMean_le_sourceScale_nat`
(`Σ_{q ≤ Q} q/φ(q) Σ*_χ max_{Y ≤ X} |ψ(Y, χ)| ≤ 200000 (X + X^{5/6} Q + X^{1/2} Q²) log³(XQ)`),
taken at `X = ⌊x⌋`, `Q = ⌊x^{1/6}⌋`. The principal character modulo `1` carries the extra `−X'`,
which costs at most `x`.
-/

open LarsenShiftedCarmichael

namespace Lemma4Aux

open Real Finset

/-- `ψ(X, χ)` of the mission is the platform's `mangoldtSum ⌊X⌋ χ`. -/
private lemma psiChar_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) :
    psiChar χ X =
      BombieriVinogradov.VaughanIdentity.mangoldtSum ⌊X⌋₊ (fun n => χ (n : ZMod q)) := rfl

/-- For `X ≤ x`, `‖ψ(X, χ)‖` is at most the platform's maximum over `Y ≤ ⌊x⌋`. -/
private lemma norm_psiChar_le_max {q : ℕ} (χ : DirichletCharacter ℂ q) (x X : ℝ) (hX : X ≤ x) :
    ‖psiChar χ X‖ ≤
      BombieriVinogradov.VaughanMeanValue.maximalMangoldtCharacterNorm ⌊x⌋₊ q χ := by
  rw [psiChar_eq]
  unfold BombieriVinogradov.VaughanMeanValue.maximalMangoldtCharacterNorm
  have hmem : ⌊X⌋₊ ∈ Finset.range (⌊x⌋₊ + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono hX))
  exact Finset.le_sup'
    (fun Y => ‖BombieriVinogradov.VaughanIdentity.mangoldtSum Y (fun n => χ (n : ZMod q))‖) hmem

/-- One term of `vaughanSum`: the supremum over `X' ∈ [0, x]` is at most the platform's maximum,
plus `x` for the modulus `1`. -/
private lemma term_le {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (x : ℝ) (hx : 0 ≤ x) :
    (⨆ X' : Set.Icc (0 : ℝ) x, (fun _ => (1 : ℝ)) X' * ‖psiPrime χ X'‖) ≤
      BombieriVinogradov.VaughanMeanValue.maximalMangoldtCharacterNorm ⌊x⌋₊ q χ +
        (if q = 1 then x else 0) := by
  have hne : Nonempty (Set.Icc (0 : ℝ) x) := ⟨⟨0, Set.mem_Icc.2 ⟨le_rfl, hx⟩⟩⟩
  refine ciSup_le fun X' => ?_
  simp only [one_mul]
  have hmax := norm_psiChar_le_max χ x X' X'.2.2
  unfold psiPrime
  by_cases hq1 : q = 1
  · rw [if_pos hq1]
    split_ifs
    · calc ‖psiChar χ X' - ((X' : ℝ) : ℂ)‖ ≤ ‖psiChar χ X'‖ + ‖((X' : ℝ) : ℂ)‖ :=
            norm_sub_le _ _
        _ ≤ _ := by
          gcongr
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg X'.2.1]
          exact X'.2.2
    · rw [sub_zero]; linarith
  · rw [if_neg hq1]
    have : NeZero q := ⟨by omega⟩
    have hχne : χ ≠ 1 := by
      intro h
      have h' := hχ
      rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at h'
      omega
    rw [if_neg hχne, sub_zero, add_zero]
    exact hmax

/-- `vaughanSum (x^{1/6}) 0 x 0 1 ≤ vaughanMean ⌊x⌋ ⌊x^{1/6}⌋ + x`. -/
private lemma vaughanSum_le_mean (x : ℝ) (hx : 0 ≤ x) (hx1 : 1 ≤ x) :
    vaughanSum (x ^ ((1 : ℝ) / 6)) 0 x 0 (fun _ => 1) ≤
      BombieriVinogradov.VaughanMeanValue.vaughanMean ⌊x⌋₊ ⌊x ^ ((1 : ℝ) / 6)⌋₊ + x := by
  classical
  set Q : ℕ := ⌊x ^ ((1 : ℝ) / 6)⌋₊ with hQ
  unfold vaughanSum BombieriVinogradov.VaughanMeanValue.vaughanMean
  rw [← hQ]
  have hfilt : (Finset.Icc 1 Q).filter (fun q => ¬ 0 ∣ q) = Finset.Icc 1 Q := by
    apply Finset.filter_true_of_mem
    intro q hq
    rw [Finset.mem_Icc] at hq
    rw [zero_dvd_iff]
    omega
  rw [hfilt]
  have hprim : ∀ q, (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.IsPrimitive) = BombieriVinogradov.LargeSieve.primitiveCharacters q := by
    intro q
    ext χ
    simp [BombieriVinogradov.LargeSieve.primitiveCharacters]
  calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ BombieriVinogradov.LargeSieve.primitiveCharacters q,
            (BombieriVinogradov.VaughanMeanValue.maximalMangoldtCharacterNorm ⌊x⌋₊ q χ +
              (if q = 1 then x else 0)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [Finset.mem_Icc] at hq
        rw [hprim q]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ hχ => ?_) (by positivity)
        have hχ' : χ.IsPrimitive := by
          simpa [BombieriVinogradov.LargeSieve.primitiveCharacters] using hχ
        exact term_le hq.1 χ hχ' x hx
    _ = (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ BombieriVinogradov.LargeSieve.primitiveCharacters q,
            BombieriVinogradov.VaughanMeanValue.maximalMangoldtCharacterNorm ⌊x⌋₊ q χ) +
        ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ BombieriVinogradov.LargeSieve.primitiveCharacters q,
            (if q = 1 then x else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ _ := by
        have hQ1 : 1 ∈ Finset.Icc 1 Q := by
          rw [Finset.mem_Icc]
          refine ⟨le_rfl, Nat.le_floor ?_⟩
          rw [Nat.cast_one]
          exact Real.one_le_rpow hx1 (by norm_num)
        have hrest : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ BombieriVinogradov.LargeSieve.primitiveCharacters q,
              (if q = 1 then x else 0) ≤ x := by
          rw [Finset.sum_eq_single_of_mem 1 hQ1]
          · simp only [if_true, Nat.cast_one, Nat.totient_one, div_one, one_mul,
              Finset.sum_const, nsmul_eq_mul]
            have hcard : (BombieriVinogradov.LargeSieve.primitiveCharacters 1).card ≤ 1 := by
              refine Finset.card_le_one.2 fun a _ b _ => ?_
              rw [DirichletCharacter.level_one a, DirichletCharacter.level_one b]
            have hc : ((BombieriVinogradov.LargeSieve.primitiveCharacters 1).card : ℝ) ≤ 1 := by
              exact_mod_cast hcard
            nlinarith
          · intro b _ hb
            simp [hb]
        linarith

end Lemma4Aux

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_4 :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      vaughanSum (x ^ ((1 : ℝ) / 6)) 0 x 0 (fun _ => 1) ≤ C * x * Real.log x ^ 4 := by
  refine ⟨10000000, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  set X : ℕ := ⌊x⌋₊ with hXdef
  set Q : ℕ := ⌊x ^ ((1 : ℝ) / 6)⌋₊ with hQdef
  have hy0 : 0 ≤ x ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hx0.le _
  have hy1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 6) := Real.one_le_rpow hx1 (by norm_num)
  have hX2 : 2 ≤ X := Nat.le_floor (by exact_mod_cast hx)
  have hQ1 : 1 ≤ Q := Nat.le_floor (by exact_mod_cast hy1)
  have hXle : (X : ℝ) ≤ x := Nat.floor_le hx0.le
  have hQle : (Q : ℝ) ≤ x ^ ((1 : ℝ) / 6) := Nat.floor_le hy0
  have hX2r : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hQ1r : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  -- Step 1: reduce to the platform's mean value
  have step1 := Lemma4Aux.vaughanSum_le_mean x hx0.le hx1
  rw [← hXdef, ← hQdef] at step1
  have step2 := BombieriVinogradov.VaughanMeanValue.vaughanMean_le_sourceScale_nat X Q hX2 hQ1
  -- Step 2: the scale is at most 3x
  have hscale : BombieriVinogradov.VaughanMeanValue.vaughanSourceScale X Q ≤ 3 * x := by
    unfold BombieriVinogradov.VaughanMeanValue.vaughanSourceScale
    have h56 : (X : ℝ) ^ (5 / 6 : ℝ) ≤ x ^ (5 / 6 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hXle (by norm_num)
    have hmid : (X : ℝ) ^ (5 / 6 : ℝ) * (Q : ℝ) ≤ x := by
      calc (X : ℝ) ^ (5 / 6 : ℝ) * (Q : ℝ) ≤ x ^ (5 / 6 : ℝ) * x ^ ((1 : ℝ) / 6) :=
            mul_le_mul h56 hQle (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
        _ = x := by
            rw [← Real.rpow_add hx0]
            norm_num
    have hsq : Real.sqrt (X : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hXle
    have hQ2 : (Q : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 6)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hQle 2
    have hlast : Real.sqrt (X : ℝ) * (Q : ℝ) ^ 2 ≤ x := by
      calc Real.sqrt (X : ℝ) * (Q : ℝ) ^ 2 ≤ Real.sqrt x * (x ^ ((1 : ℝ) / 6)) ^ 2 :=
            mul_le_mul hsq hQ2 (by positivity) (Real.sqrt_nonneg _)
        _ = x ^ (5 / 6 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
              ← Real.rpow_add hx0]
            norm_num
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    linarith
  have hscale0 : 0 ≤ BombieriVinogradov.VaughanMeanValue.vaughanSourceScale X Q := by
    unfold BombieriVinogradov.VaughanMeanValue.vaughanSourceScale
    positivity
  -- Step 3: the logarithm
  set L := Real.log x with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hx
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hLh : (1 / 2 : ℝ) ≤ L := le_trans hlog2 hL2
  have hlog : BombieriVinogradov.VaughanMeanValue.vaughanLogScale X Q ≤ 2 * L := by
    unfold BombieriVinogradov.VaughanMeanValue.vaughanLogScale
    have hXQpos : 0 < (X : ℝ) * (Q : ℝ) := by positivity
    have h1 : Real.log ((X : ℝ) * (Q : ℝ)) ≤ Real.log (x * x ^ ((1 : ℝ) / 6)) :=
      Real.log_le_log hXQpos (mul_le_mul hXle hQle (Nat.cast_nonneg _) hx0.le)
    rw [Real.log_mul hx0.ne' (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have hLpos : 0 < L := by linarith
    linarith
  have hlog0 : 0 ≤ BombieriVinogradov.VaughanMeanValue.vaughanLogScale X Q := by
    unfold BombieriVinogradov.VaughanMeanValue.vaughanLogScale
    apply Real.log_nonneg
    nlinarith
  have hlog3 : BombieriVinogradov.VaughanMeanValue.vaughanLogScale X Q ^ 3 ≤ 8 * L ^ 3 := by
    calc BombieriVinogradov.VaughanMeanValue.vaughanLogScale X Q ^ 3 ≤ (2 * L) ^ 3 :=
          pow_le_pow_left₀ hlog0 hlog 3
      _ = 8 * L ^ 3 := by ring
  -- Step 4: assemble
  have hL0 : 0 ≤ L := by linarith
  have hL34 : L ^ 3 ≤ 2 * L ^ 4 := by
    have : L ^ 4 = L * L ^ 3 := by ring
    rw [this]
    nlinarith [pow_nonneg hL0 3]
  have hL4 : (1 : ℝ) ≤ 16 * L ^ 4 := by
    have h : (1 / 2 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hLh 4
    nlinarith
  have hmean : BombieriVinogradov.VaughanMeanValue.vaughanMean X Q ≤ 200000 * (3 * x) * (8 * L ^ 3) := by
    calc BombieriVinogradov.VaughanMeanValue.vaughanMean X Q
        ≤ 200000 * BombieriVinogradov.VaughanMeanValue.vaughanSourceScale X Q *
            BombieriVinogradov.VaughanMeanValue.vaughanLogScale X Q ^ 3 := step2
      _ ≤ 200000 * (3 * x) * (8 * L ^ 3) := by
          gcongr
  have hfin1 : 200000 * (3 * x) * (8 * L ^ 3) ≤ 4800000 * x * (2 * L ^ 4) := by
    have : 200000 * (3 * x) * (8 * L ^ 3) = 4800000 * x * L ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hL34 (by positivity)
  have hfin2 : x ≤ 16 * x * L ^ 4 := by
    have := mul_le_mul_of_nonneg_left hL4 hx0.le
    linarith
  calc vaughanSum (x ^ ((1 : ℝ) / 6)) 0 x 0 (fun _ => 1)
      ≤ BombieriVinogradov.VaughanMeanValue.vaughanMean X Q + x := step1
    _ ≤ 4800000 * x * (2 * L ^ 4) + 16 * x * L ^ 4 := by linarith
    _ ≤ 10000000 * x * L ^ 4 := by nlinarith [pow_nonneg hL0 4]
