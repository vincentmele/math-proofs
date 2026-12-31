/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246v_perd`, Prove2Me theorem a68af6b3-15d8-542a-8cc0-86f7e1df83e0
  https://prove2.me/theorems/a68af6b3-15d8-542a-8cc0-86f7e1df83e0
Submission 5fa5d4f7-62e5-4be4-9eb7-2e56610d36d3 by vincentmele,
  submitted 2026-12-29 21:28 UTC, accepted 2026-12-29 21:29 UTC.
Statement by vincentmele, published 2026-12-29 21:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:29 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_perd`;
  27 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_larsen_lemma_4
import Theorems.Thm_LarsenShiftedCarmichael_larsen_lemma_5
import Theorems.Thm_LarsenShiftedCarmichael_p246v_reduction
import Theorems.Thm_LarsenShiftedCarmichael_p246v_split
import Theorems.Thm_LarsenShiftedCarmichael_p246v_badcount
import Theorems.Thm_LarsenShiftedCarmichael_p246v_dyadic

/-!
The double sum `Σ_{d ∈ 𝒟} Σ_{q ≤ x^δ, 2d | q} E(dx, q)` bounded by explicit functions of `x` (Larsen's proof of his
Proposition 2, with the moduli `d` in `[D₀, T]`).

For each `d`: the reduction to primitive characters (`p246v_reduction`), Larsen's four buckets (`p246v_split`), and
in them Lemma 5 (`q₁ ≤ log^{2A} x`), Lemma 6 in the form of the hypothesis `hs` at the scale `⌊Tx⌋` (`q₁ ≤ E`,
`s ∤ q₁`), Lemma 4 at the scale `dx` (weight `1/L`; the moduli `q₁ ≤ x^δ ≤ (dx)^{1/6}`). The fourth bucket is summed
over `d` first: for fixed `q₁ > E` at most `L |𝒟| 2^{-log(q₁/L)/log P}` divisors `d` are bad (`p246v_badcount`), and
the remaining sum over `q₁` is the dyadic form of Lemma 4 (`p246v_dyadic`) on `[D₀x, Tx]`.
-/

open LarsenShiftedCarmichael Finset

namespace PaSum

private lemma norm_psiPrime_le {q : ℕ} (χ : DirichletCharacter ℂ q) {X Y : ℝ} (hY0 : 0 ≤ Y) (hYX : Y ≤ X) :
    ‖psiPrime χ Y‖ ≤ (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n) + X := by
  unfold psiPrime psiChar
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hYX)
  · split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg hY0]; exact hYX
    · rw [norm_zero]; linarith

private lemma bddW {q : ℕ} (χ : DirichletCharacter ℂ q) (a X W : ℝ) (ha : 0 ≤ a) (w : ℝ → ℝ)
    (hw : ∀ Y, a ≤ Y → Y ≤ X → 0 ≤ w Y ∧ w Y ≤ W) :
    BddAbove (Set.range fun Y : Set.Icc a X => w Y * ‖psiPrime χ Y‖) := by
  refine ⟨W * ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n) + X), ?_⟩
  rintro _ ⟨Y, rfl⟩
  have h1 := hw Y Y.2.1 Y.2.2
  have h2 := norm_psiPrime_le χ (ha.trans Y.2.1) Y.2.2
  exact mul_le_mul h1.2 h2 (norm_nonneg _) (h1.1.trans h1.2)

private lemma bdd1 {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) :
    BddAbove (Set.range fun Y : Set.Icc (0 : ℝ) X => ‖psiPrime χ Y‖) := by
  have := bddW χ 0 X 1 le_rfl (fun _ => 1) (fun _ _ _ => ⟨zero_le_one, le_rfl⟩)
  simpa only [one_mul] using this

private lemma sup1_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) (hX : 0 ≤ X) :
    0 ≤ ⨆ Y : Set.Icc (0 : ℝ) X, ‖psiPrime χ Y‖ :=
  le_trans (norm_nonneg _) (le_ciSup (bdd1 χ X) ⟨0, Set.mem_Icc.2 ⟨le_rfl, hX⟩⟩)

/-- A sup with a nonnegative weight on a nonempty interval is nonnegative. -/
private lemma supW_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (a X W : ℝ) (ha : 0 ≤ a) (haX : a ≤ X) (w : ℝ → ℝ)
    (hw : ∀ Y, a ≤ Y → Y ≤ X → 0 ≤ w Y ∧ w Y ≤ W) :
    0 ≤ ⨆ Y : Set.Icc a X, w Y * ‖psiPrime χ Y‖ := by
  refine le_trans ?_ (le_ciSup (bddW χ a X W ha w hw) ⟨a, Set.mem_Icc.2 ⟨le_rfl, haX⟩⟩)
  exact mul_nonneg (hw a le_rfl haX).1 (norm_nonneg _)

open Classical in
private lemma vs_one (Q X : ℝ) : vaughanSum Q 0 X 0 (fun _ => 1) =
    ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ((q : ℝ) / (Nat.totient q : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ⨆ Y : Set.Icc (0 : ℝ) X, ‖psiPrime χ Y‖ := by
  unfold vaughanSum
  rw [Finset.filter_true_of_mem (fun q hq => by rw [mem_Icc] at hq; rw [zero_dvd_iff]; omega)]
  simp only [one_mul]

open Classical in
private lemma vs_mono (Q Q' X : ℝ) (hX : 0 ≤ X) (hQ : Q ≤ Q') :
    vaughanSum Q 0 X 0 (fun _ => 1) ≤ vaughanSum Q' 0 X 0 (fun _ => 1) := by
  rw [vs_one, vs_one]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hQ)) ?_
  intro q _ _
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun χ _ => sup1_nonneg χ X hX)

/-- The second bucket: Lemma 6 above `√n`, the trivial bound below. -/
private lemma sup_le_L6 {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) (hn : 1 ≤ n) (X : ℝ)
    (hX : 0 ≤ X) (hXn : ⌊X⌋₊ ≤ n) :
    ⨆ Y : Set.Icc (0 : ℝ) X, ‖psiPrime χ Y‖ ≤
      X * (⨆ Y : Set.Icc (Real.sqrt n) n, (fun X' : ℝ => 1 / X') Y * ‖psiPrime χ Y‖) +
        6 * Real.sqrt n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hsn_le : Real.sqrt n ≤ n := by
    calc Real.sqrt n ≤ Real.sqrt n * Real.sqrt n :=
          le_mul_of_one_le_right hsn.le (Real.one_le_sqrt.2 hn1)
      _ = n := Real.mul_self_sqrt (by linarith)
  have hw : ∀ Y, Real.sqrt n ≤ Y → Y ≤ n → 0 ≤ (fun X' : ℝ => 1 / X') Y ∧
      (fun X' : ℝ => 1 / X') Y ≤ 1 / Real.sqrt n :=
    fun Y hY _ => ⟨one_div_nonneg.2 (hsn.le.trans hY), one_div_le_one_div_of_le hsn hY⟩
  have hb := bddW χ (Real.sqrt n) n (1 / Real.sqrt n) hsn.le (fun X' : ℝ => 1 / X') hw
  set L6 := ⨆ Y : Set.Icc (Real.sqrt n) n, (fun X' : ℝ => 1 / X') Y * ‖psiPrime χ Y‖ with hL6
  have hL6nn : 0 ≤ L6 := supW_nonneg χ (Real.sqrt n) n (1 / Real.sqrt n) hsn.le hsn_le _ hw
  have : Nonempty (Set.Icc (0 : ℝ) X) := ⟨⟨0, Set.mem_Icc.2 ⟨le_rfl, hX⟩⟩⟩
  refine ciSup_le fun Y => ?_
  set k := ⌊(Y : ℝ)⌋₊ with hk
  have hpsiY : psiPrime χ Y = psiChar χ (k : ℝ) := by
    unfold psiPrime; rw [if_neg hχ, sub_zero]; unfold psiChar; rw [Nat.floor_natCast]
  have hkX : (k : ℝ) ≤ X := (Nat.floor_le Y.2.1).trans Y.2.2
  have hkn : k ≤ n := (Nat.floor_mono Y.2.2).trans hXn
  have hpk : psiPrime χ (k : ℝ) = psiChar χ (k : ℝ) := by unfold psiPrime; rw [if_neg hχ, sub_zero]
  rw [hpsiY]
  by_cases hcase : Real.sqrt n ≤ k
  · have hkpos : (0 : ℝ) < k := hsn.trans_le hcase
    have h1 : (fun X' : ℝ => 1 / X') (k : ℝ) * ‖psiPrime χ (k : ℝ)‖ ≤ L6 :=
      le_ciSup hb ⟨(k : ℝ), Set.mem_Icc.2 ⟨hcase, by exact_mod_cast hkn⟩⟩
    simp only at h1
    rw [hpk] at h1
    have h3 : ‖psiChar χ (k : ℝ)‖ ≤ (k : ℝ) * L6 := by
      have := mul_le_mul_of_nonneg_left h1 hkpos.le
      rwa [← mul_assoc, mul_one_div_cancel hkpos.ne', one_mul] at this
    have h4 : (k : ℝ) * L6 ≤ X * L6 := mul_le_mul_of_nonneg_right hkX hL6nn
    have : 0 ≤ 6 * Real.sqrt n := by positivity
    linarith
  · push_neg at hcase
    have h1 : ‖psiChar χ (k : ℝ)‖ ≤ Chebyshev.psi k := by
      unfold psiChar
      rw [Nat.floor_natCast, Chebyshev.psi, Nat.floor_natCast]
      have hIcc : Finset.Icc 1 k = Ioc 0 k := by ext m; simp only [mem_Icc, mem_Ioc]; omega
      rw [hIcc]
      refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
    have h2 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have h3 : Real.log 4 + 4 ≤ 6 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    have h4 : 0 ≤ X * L6 := mul_nonneg hX hL6nn
    have h5 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith

/-- The fourth bucket: `max_{X' ≤ dx} |ψ'| ≤ dx · max_{X' ≤ Tx} |ψ'(X')| / max(X', D₀x)`. -/
private lemma sup_le_G {q : ℕ} (χ : DirichletCharacter ℂ q) (x d T D₀ : ℝ) (hx : 0 < x) (hD₀ : 0 < D₀)
    (hd : D₀ ≤ d) (hdT : d ≤ T) :
    ⨆ Y : Set.Icc (0 : ℝ) (d * x), ‖psiPrime χ Y‖ ≤
      (d * x) * ⨆ Y : Set.Icc (0 : ℝ) (T * x), (fun X' => 1 / max X' (D₀ * x)) Y * ‖psiPrime χ Y‖ := by
  have hD0x : 0 < D₀ * x := mul_pos hD₀ hx
  have hdx : 0 < d * x := mul_pos (hD₀.trans_le hd) hx
  have hb := bddW χ 0 (T * x) (1 / (D₀ * x)) le_rfl (fun X' => 1 / max X' (D₀ * x))
    (fun Y _ _ => ⟨one_div_nonneg.2 (le_max_of_le_right hD0x.le),
      one_div_le_one_div_of_le hD0x (le_max_right _ _)⟩)
  have : Nonempty (Set.Icc (0 : ℝ) (d * x)) := ⟨⟨0, Set.mem_Icc.2 ⟨le_rfl, hdx.le⟩⟩⟩
  refine ciSup_le fun Y => ?_
  have hYT : (Y : ℝ) ≤ T * x := Y.2.2.trans (mul_le_mul_of_nonneg_right hdT hx.le)
  have h1 := le_ciSup hb ⟨(Y : ℝ), Set.mem_Icc.2 ⟨Y.2.1, hYT⟩⟩
  simp only at h1
  have hmax : max (Y : ℝ) (D₀ * x) ≤ d * x := max_le Y.2.2 (mul_le_mul_of_nonneg_right hd hx.le)
  have hmaxpos : 0 < max (Y : ℝ) (D₀ * x) := lt_of_lt_of_le hD0x (le_max_right _ _)
  have h2 : 1 / (d * x) ≤ 1 / max (Y : ℝ) (D₀ * x) := one_div_le_one_div_of_le hmaxpos hmax
  calc ‖psiPrime χ Y‖ = (d * x) * (1 / (d * x) * ‖psiPrime χ Y‖) := by
        rw [← mul_assoc, mul_one_div_cancel hdx.ne', one_mul]
    _ ≤ (d * x) * (1 / max (Y : ℝ) (D₀ * x) * ‖psiPrime χ Y‖) := by
        gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hdx.le

open Classical in
private lemma sum_card_le (E : ℝ) (hE : 0 ≤ E) :
    ∑ q ∈ Finset.Icc 1 ⌊E⌋₊, ((q : ℝ) / (Nat.totient q : ℝ)) *
        (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)).card : ℝ) ≤
      E ^ 2 := by
  have hterm : ∀ q ∈ Finset.Icc 1 ⌊E⌋₊, ((q : ℝ) / (Nat.totient q : ℝ)) *
      (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)).card : ℝ) ≤
        (⌊E⌋₊ : ℝ) := by
    intro q hq
    rw [mem_Icc] at hq
    have : NeZero q := ⟨by omega⟩
    have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hcard : (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)).card : ℝ) ≤
        Nat.totient q := by
      have h1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ q)) (fun χ => χ.IsPrimitive)
      have h2 : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = Nat.totient q := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      rw [h2] at h1
      exact_mod_cast h1
    calc ((q : ℝ) / (Nat.totient q : ℝ)) *
          (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)).card : ℝ)
        ≤ ((q : ℝ) / (Nat.totient q : ℝ)) * Nat.totient q :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = q := by field_simp
      _ ≤ (⌊E⌋₊ : ℝ) := by exact_mod_cast hq.2
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have h1 : (⌊E⌋₊ : ℝ) ≤ E := Nat.floor_le hE
  have h0 : (0 : ℝ) ≤ ⌊E⌋₊ := Nat.cast_nonneg _
  nlinarith

/-- Elementary size facts for `x ≥ 16`. -/
private lemma log_gt_two (x : ℝ) (hx : 16 ≤ x) : 2 < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith


open Classical in
/-- `Σ*_{χ mod q₁} max_{X' ≤ X} |ψ'(X', χ)|`. -/
private noncomputable def Mx (q₁ : ℕ) (X : ℝ) : ℝ :=
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive),
    ⨆ Y : Set.Icc (0 : ℝ) X, ‖psiPrime χ Y‖

open Classical in
/-- `Σ*_{χ mod q₁} max_{X' ≤ Z} |ψ'(X', χ)| / max(X', W)`. -/
private noncomputable def Gx (q₁ : ℕ) (Z W : ℝ) : ℝ :=
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive),
    ⨆ Y : Set.Icc (0 : ℝ) Z, (fun X' => 1 / max X' W) Y * ‖psiPrime χ Y‖

open Classical in
/-- `Σ*_{χ mod q₁} max_{√n ≤ X' ≤ n} |ψ'(X', χ)| / X'`. -/
private noncomputable def L6x (q₁ n : ℕ) : ℝ :=
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive),
    ⨆ Y : Set.Icc (Real.sqrt n) n, (fun X' : ℝ => 1 / X') Y * ‖psiPrime χ Y‖

private lemma Mx_nonneg (q₁ : ℕ) (X : ℝ) (hX : 0 ≤ X) : 0 ≤ Mx q₁ X :=
  Finset.sum_nonneg fun χ _ => sup1_nonneg χ X hX

private lemma Gx_nonneg (q₁ : ℕ) (Z W : ℝ) (hZ : 0 ≤ Z) (hW : 0 < W) : 0 ≤ Gx q₁ Z W :=
  Finset.sum_nonneg fun χ _ => supW_nonneg χ 0 Z (1 / W) le_rfl hZ (fun X' => 1 / max X' W)
    (fun _ _ _ => ⟨one_div_nonneg.2 (le_max_of_le_right hW.le), one_div_le_one_div_of_le hW (le_max_right _ _)⟩)

private lemma sqrt_le_self' (n : ℝ) (hn : 1 ≤ n) : Real.sqrt n ≤ n :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

private lemma L6x_nonneg (q₁ n : ℕ) (hn : 1 ≤ n) : 0 ≤ L6x q₁ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsx : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by linarith)
  exact Finset.sum_nonneg fun χ _ => supW_nonneg χ (Real.sqrt n) n (1 / Real.sqrt n) hsx.le
    (sqrt_le_self' n hn1) _
    (fun Y hY _ => ⟨one_div_nonneg.2 (hsx.le.trans hY), one_div_le_one_div_of_le hsx hY⟩)

private lemma vs_Mx (Q X : ℝ) : vaughanSum Q 0 X 0 (fun _ => 1) =
    ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ((q : ℝ) / (Nat.totient q : ℝ)) * Mx q X := vs_one Q X

/-- Bucket 1 (Lemma 5). -/
private lemma bucket1 (A : ℕ) (C₅ X L : ℝ)
    (h5 : vaughanSum (Real.log X ^ (2 * (A : ℝ))) 0 X 0 (fun _ => 1) ≤ C₅ * X / Real.log X ^ (2 * (A : ℝ)))
    (hC₅ : 0 ≤ C₅) (hX : 0 ≤ X) (hLpos : 0 < L) (hLX : L ≤ Real.log X ^ (2 * (A : ℝ)))
    (I : Finset ℕ) (hI : ∀ q ∈ I, 1 ≤ q) :
    ∑ q₁ ∈ I.filter (fun q₁ : ℕ => (q₁ : ℝ) ≤ L), ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * Mx q₁ X ≤
      C₅ * X / L := by
  rw [vs_Mx] at h5
  have hsub : I.filter (fun q₁ : ℕ => (q₁ : ℝ) ≤ L) ⊆ Finset.Icc 1 ⌊Real.log X ^ (2 * (A : ℝ))⌋₊ := by
    intro q₁ hq₁
    rw [Finset.mem_filter] at hq₁
    rw [Finset.mem_Icc]
    exact ⟨hI q₁ hq₁.1, Nat.le_floor (hq₁.2.trans hLX)⟩
  have hle : ∑ q₁ ∈ I.filter (fun q₁ : ℕ => (q₁ : ℝ) ≤ L), ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * Mx q₁ X ≤
      ∑ q₁ ∈ Finset.Icc 1 ⌊Real.log X ^ (2 * (A : ℝ))⌋₊, ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * Mx q₁ X :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun q₁ _ _ => mul_nonneg (by positivity) (Mx_nonneg q₁ X hX))
  exact hle.trans (h5.trans (div_le_div_of_nonneg_left (mul_nonneg hC₅ hX) hLpos hLX))

/-- Bucket 2 (Lemma 6 at the scale `n = ⌊Tx⌋`). -/
private lemma bucket2 (n : ℕ) (hn : 1 ≤ n) (X E : ℝ) (hX : 0 ≤ X) (hXn : ⌊X⌋₊ ≤ n) (hE : 0 ≤ E) (t : ℕ)
    (h6 : vaughanSum E (Real.sqrt n) n t (fun X' => 1 / X') ≤ 1 / E) (I : Finset ℕ)
    (hI : ∀ q ∈ I, 1 ≤ q) :
    ∑ q₁ ∈ I.filter (fun q₁ : ℕ => 2 ≤ q₁ ∧ (q₁ : ℝ) ≤ E ∧ ¬ t ∣ q₁),
        ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * Mx q₁ X ≤ X / E + 6 * Real.sqrt n * E ^ 2 := by
  classical
  set F := I.filter (fun q₁ : ℕ => 2 ≤ q₁ ∧ (q₁ : ℝ) ≤ E ∧ ¬ t ∣ q₁) with hF
  have hstep : ∀ q₁ ∈ F, ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * Mx q₁ X ≤
      X * (((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * L6x q₁ n) +
        6 * Real.sqrt n * (((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) *
          (((Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive)).card : ℝ)) := by
    intro q₁ hq₁
    rw [hF, Finset.mem_filter] at hq₁
    have hq2 := hq₁.2.1
    have hcoef : 0 ≤ (q₁ : ℝ) / (Nat.totient q₁ : ℝ) := by positivity
    have hsum : Mx q₁ X ≤ X * L6x q₁ n + 6 * Real.sqrt n *
        (((Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive)).card : ℝ) := by
      unfold Mx L6x
      rw [Finset.mul_sum, mul_comm (6 * Real.sqrt n), ← nsmul_eq_mul, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun χ hχ => ?_
      rw [Finset.mem_filter] at hχ
      have hne : χ ≠ 1 := by
        intro h
        have h' := hχ.2
        have : NeZero q₁ := ⟨by omega⟩
        rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at h'
        omega
      exact sup_le_L6 χ hne n hn X hX hXn
    calc ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * Mx q₁ X
        ≤ ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * (X * L6x q₁ n + 6 * Real.sqrt n *
          (((Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum hcoef
      _ = _ := by ring
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpart1 : ∑ q₁ ∈ F, ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * L6x q₁ n ≤ 1 / E := by
    unfold vaughanSum at h6
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) h6
    · intro q₁ hq₁
      rw [hF, Finset.mem_filter] at hq₁
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hI q₁ hq₁.1, Nat.le_floor hq₁.2.2.1⟩, hq₁.2.2.2⟩
    · intro q₁ _ _
      exact mul_nonneg (by positivity) (L6x_nonneg q₁ n hn)
  have hpart2 : ∑ q₁ ∈ F, ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) *
      (((Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive)).card : ℝ) ≤ E ^ 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (sum_card_le E hE)
    · intro q₁ hq₁
      rw [hF, Finset.mem_filter] at hq₁
      rw [Finset.mem_Icc]
      exact ⟨hI q₁ hq₁.1, Nat.le_floor hq₁.2.2.1⟩
    · intro q₁ _ _; positivity
  have h1 := mul_le_mul_of_nonneg_left hpart1 hX
  have h2 := mul_le_mul_of_nonneg_left hpart2 (by positivity : (0 : ℝ) ≤ 6 * Real.sqrt n)
  rw [mul_one_div] at h1
  linarith only [h1, h2]

/-- Bucket 3 (Lemma 4 at the scale `X`). -/
private lemma bucket3 (C₄ X Q : ℝ)
    (h4 : vaughanSum (X ^ ((1 : ℝ) / 6)) 0 X 0 (fun _ => 1) ≤ C₄ * X * Real.log X ^ 4)
    (hX : 0 ≤ X) (hQX : Q ≤ X ^ ((1 : ℝ) / 6)) :
    ∑ q₁ ∈ Finset.Icc 1 ⌊Q⌋₊, ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * Mx q₁ X ≤ C₄ * X * Real.log X ^ 4 := by
  rw [← vs_Mx]
  exact (vs_mono Q _ X hX hQX).trans h4

/-- Bucket 4, for one `d`. -/
private lemma bucket4 (x d T D₀ : ℝ) (hx : 0 < x) (hD₀ : 0 < D₀) (hd : D₀ ≤ d) (hdT : d ≤ T) (S : Finset ℕ) :
    ∑ q₁ ∈ S, ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * Mx q₁ (d * x) ≤
      (d * x) * ∑ q₁ ∈ S, ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * Gx q₁ (T * x) (D₀ * x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q₁ _ => ?_
  unfold Mx Gx
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun χ _ => ?_
  have := sup_le_G χ x d T D₀ hx hD₀ hd hdT
  have hcoef : 0 ≤ (q₁ : ℝ) / (Nat.totient q₁ : ℝ) := by positivity
  calc (q₁ : ℝ) / (Nat.totient q₁ : ℝ) * ⨆ Y : Set.Icc (0 : ℝ) (d * x), ‖psiPrime χ Y‖
      ≤ (q₁ : ℝ) / (Nat.totient q₁ : ℝ) * ((d * x) *
          ⨆ Y : Set.Icc (0 : ℝ) (T * x), (fun X' => 1 / max X' (D₀ * x)) Y * ‖psiPrime χ Y‖) :=
        mul_le_mul_of_nonneg_left this hcoef
    _ = _ := by ring

/-- The scale of Lemma 6: `⌊Tx⌋`. -/
private lemma scale_facts (x T : ℝ) (hx : 16 ≤ x) (hT1 : 1 ≤ T) (hT : T ≤ Real.sqrt x) :
    1 ≤ ⌊T * x⌋₊ ∧ Real.log x - 1 ≤ Real.log (⌊T * x⌋₊ : ℝ) ∧ Real.log (⌊T * x⌋₊ : ℝ) ≤ 2 * Real.log x ∧
      Real.sqrt (⌊T * x⌋₊ : ℝ) ≤ x / x ^ ((1 : ℝ) / 4) := by
  have hx0 : 0 < x := by linarith
  have hTx1 : x ≤ T * x := le_mul_of_one_le_left hx0.le hT1
  have hTxx : T * x ≤ x * Real.sqrt x := by rw [mul_comm x]; exact mul_le_mul_of_nonneg_right hT hx0.le
  have hsxx : Real.sqrt x ≤ x := sqrt_le_self' x (by linarith)
  have hxsx : x * Real.sqrt x ≤ x * x := mul_le_mul_of_nonneg_left hsxx hx0.le
  have h1 : 1 ≤ ⌊T * x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hle : (⌊T * x⌋₊ : ℝ) ≤ T * x := Nat.floor_le (by linarith)
  have hge : x - 1 ≤ (⌊T * x⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (T * x); linarith
  refine ⟨h1, ?_, ?_, ?_⟩
  · have h2 : x / Real.exp 1 ≤ x - 1 := by
      have he := Real.exp_one_gt_d9
      rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
    have h3 : Real.log (x / Real.exp 1) = Real.log x - 1 := by
      rw [Real.log_div hx0.ne' (Real.exp_pos 1).ne', Real.log_exp]
    rw [← h3]
    exact Real.log_le_log (div_pos hx0 (Real.exp_pos 1)) (h2.trans hge)
  · have := Real.log_le_log (by exact_mod_cast h1) (hle.trans (hTxx.trans hxsx))
    rw [Real.log_mul hx0.ne' hx0.ne'] at this; linarith
  · have h1' : Real.sqrt (⌊T * x⌋₊ : ℝ) ≤ Real.sqrt (x * Real.sqrt x) :=
      Real.sqrt_le_sqrt (hle.trans hTxx)
    have h2 : Real.sqrt (x * Real.sqrt x) = x / x ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.mul_rpow hx0.le (by positivity),
        ← Real.rpow_mul hx0.le, eq_div_iff (by positivity), mul_assoc, ← Real.rpow_add hx0,
        ← Real.rpow_add hx0]
      norm_num
    linarith

/-- The error term of the reduction. -/
private lemma err_le (x d Q : ℝ) (hx : 16 ≤ x) (hd1 : 1 ≤ d) (hQ1 : 1 ≤ Q) (hlogQ : Real.log Q ≤ Real.log x)
    (hlogX : Real.log (d * x) ≤ 2 * Real.log x) :
    2 * Q / d * (Real.log Q + Real.sqrt (d * x) * Real.log (d * x)) ≤
      6 * x * (Real.log x * Q / Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have hdpos : 0 < d := by linarith
  have hsqx : 1 ≤ Real.sqrt x := Real.one_le_sqrt.2 (by linarith)
  have hs0 : 0 < Real.sqrt x := by linarith
  have hu0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsX : Real.sqrt (d * x) / d ≤ Real.sqrt x := by
    rw [Real.sqrt_mul hdpos.le, div_le_iff₀ hdpos]
    have h1 : Real.sqrt d ≤ d := sqrt_le_self' d hd1
    calc Real.sqrt d * Real.sqrt x ≤ d * Real.sqrt x := mul_le_mul_of_nonneg_right h1 hs0.le
      _ = Real.sqrt x * d := by ring
  have hlX0 : 0 ≤ Real.log (d * x) := Real.log_nonneg (by nlinarith)
  have h1 : 2 * Q / d * Real.log Q ≤ 2 * Q * Real.log x := by
    have hQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
    calc 2 * Q / d * Real.log Q ≤ 2 * Q * Real.log Q := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hdpos]
          have : 0 ≤ 2 * Q * Real.log Q := by positivity
          nlinarith
      _ ≤ 2 * Q * Real.log x := mul_le_mul_of_nonneg_left hlogQ (by positivity)
  have h2 : 2 * Q / d * (Real.sqrt (d * x) * Real.log (d * x)) ≤ 2 * Q * (Real.sqrt x * (2 * Real.log x)) := by
    have e : 2 * Q / d * (Real.sqrt (d * x) * Real.log (d * x)) =
        2 * Q * ((Real.sqrt (d * x) / d) * Real.log (d * x)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hsX hlogX hlX0 hs0.le) (by positivity)
  have h3 : 6 * x * (Real.log x * Q / Real.sqrt x) = 6 * Real.log x * Q * Real.sqrt x := by
    have hxs : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
    calc 6 * x * (Real.log x * Q / Real.sqrt x) = 6 * (Real.sqrt x * Real.sqrt x) * (Real.log x * Q / Real.sqrt x) := by
          rw [← hxs]
      _ = 6 * Real.log x * Q * Real.sqrt x := by field_simp
  rw [h3, mul_add]
  have h4 : 2 * Q * Real.log x ≤ 2 * Q * Real.log x * Real.sqrt x :=
    le_mul_of_one_le_right (by positivity) hsqx
  linarith only [h1, h2, h4]

/-- `vaughanSum` with the weight `1/max(X', W)` in terms of `Gx`. -/
private lemma vs_Gx (Q Z W : ℝ) : vaughanSum Q 0 Z 0 (fun X' => 1 / max X' W) =
    ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ((q : ℝ) / (Nat.totient q : ℝ)) * Gx q Z W := by
  classical
  unfold vaughanSum Gx
  rw [Finset.filter_true_of_mem (fun q hq => by rw [mem_Icc] at hq; rw [zero_dvd_iff]; omega)]

set_option maxHeartbeats 1000000 in
/-- The bound for one `d`: the first three buckets explicitly, the fourth as a sum to be summed over `d`. -/
private lemma per_d (A : ℕ) (c : ℝ) (hc : 0 < c) (s : ℕ → ℕ)
    (hs : ∀ X : ℕ, vaughanSum (Real.exp (c * Real.sqrt (Real.log X))) (Real.sqrt X) X (s X)
        (fun X' => 1 / X') ≤ 1 / Real.exp (c * Real.sqrt (Real.log X)))
    (C₄ C₅ x₅ : ℝ) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅)
    (hL4 : ∀ x : ℝ, 2 ≤ x → vaughanSum (x ^ ((1 : ℝ) / 6)) 0 x 0 (fun _ => 1) ≤ C₄ * x * Real.log x ^ 4)
    (hL5 : ∀ x : ℝ, x₅ ≤ x → vaughanSum (Real.log x ^ (2 * (A : ℝ))) 0 x 0 (fun _ => 1) ≤
        C₅ * x / Real.log x ^ (2 * (A : ℝ)))
    (δ x T D₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3) (hx16 : 16 ≤ x) (hx5 : x₅ ≤ x) (hD₀ : 1 ≤ D₀)
    (hT : T ≤ Real.sqrt x) (hQD : x ^ (6 * δ) ≤ D₀ * x)
    (d : ℕ) (hdD : D₀ ≤ (d : ℝ)) (hdT : (d : ℝ) ≤ T) (hdφ : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ))
    (hodd : ¬ 2 ∣ d)
    (hsd : ∀ q₁ : ℕ, 1 ≤ q₁ → s ⌊T * x⌋₊ ∣ q₁ →
      ¬ (2 * (q₁ : ℝ) / Real.log x ^ (2 * A) < (Nat.gcd q₁ (2 * d) : ℝ))) :
    ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q ≤
      x * ((24 * C₅ + 384 * C₄) * (1 + Real.log x) ^ 6 / Real.log x ^ (2 * A) +
          24 * (1 + Real.log x) ^ 2 * Real.exp (-(c * Real.sqrt (Real.log x - 1))) +
          144 * (1 + Real.log x) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * Real.log x)) / x ^ ((1 : ℝ) / 4) +
          6 * (Real.log x * x ^ δ / Real.sqrt x)) +
        24 * (1 + Real.log x) ^ 2 * x *
          ∑ q₁ ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q₁ : ℕ =>
              Real.exp (c * Real.sqrt (Real.log ⌊T * x⌋₊)) < (q₁ : ℝ) ∧
                2 * (q₁ : ℝ) / Real.log x ^ (2 * A) < (Nat.gcd q₁ (2 * d) : ℝ)),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * Gx q₁ (T * x) (D₀ * x) := by
  have hx0 : 0 < x := by linarith
  have hu2 := log_gt_two x hx16
  have hd1 : (1 : ℝ) ≤ d := hD₀.trans hdD
  have hd1n : 1 ≤ d := by exact_mod_cast hd1
  have hdpos : (0 : ℝ) < d := by linarith
  have hT1 : 1 ≤ T := hd1.trans hdT
  obtain ⟨hXs1, hXslo, hXshi, hsqXs⟩ := scale_facts x T hx16 hT1 hT
  set u := Real.log x with hu
  set Q := x ^ δ with hQdef
  set X := (d : ℝ) * x with hXdef
  set L := u ^ (2 * A) with hLdef
  set Xs := ⌊T * x⌋₊ with hXsdef
  set E := Real.exp (c * Real.sqrt (Real.log Xs)) with hEdef
  set B4s := ∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q₁ : ℕ => E < (q₁ : ℝ) ∧
      2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)), ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * Gx q₁ (T * x) (D₀ * x)
    with hB4s
  have hxX : x ≤ X := le_mul_of_one_le_left hx0.le hd1
  have hXTx : X ≤ T * x := mul_le_mul_of_nonneg_right hdT hx0.le
  have hsxx : Real.sqrt x ≤ x := sqrt_le_self' x (by linarith)
  have hTxx : T * x ≤ x * x := by
    calc T * x ≤ Real.sqrt x * x := mul_le_mul_of_nonneg_right hT hx0.le
      _ ≤ x * x := mul_le_mul_of_nonneg_right hsxx hx0.le
  have hX1 : 1 ≤ X := by linarith
  have hlogX1 : u ≤ Real.log X := Real.log_le_log hx0 hxX
  have hlogX2 : Real.log X ≤ 2 * u := by
    have := Real.log_le_log (by linarith) (hXTx.trans hTxx)
    rw [Real.log_mul hx0.ne' hx0.ne'] at this; linarith
  have hQ1 : 1 ≤ Q := Real.one_le_rpow (by linarith) hδ.le
  have hu0 : 0 < u := by linarith
  have hlogQ : Real.log Q ≤ u := by
    rw [hQdef, Real.log_rpow hx0]
    have := mul_le_mul_of_nonneg_right (hδ'.trans (by norm_num : (1 : ℝ) / 3 ≤ 1)) hu0.le
    linarith only [this]
  have hQX : Q ≤ X ^ ((1 : ℝ) / 6) := by
    have h6 : Q ^ (6 : ℝ) ≤ X := by
      rw [hQdef, ← Real.rpow_mul hx0.le]
      calc x ^ (δ * 6) = x ^ (6 * δ) := by ring_nf
        _ ≤ D₀ * x := hQD
        _ ≤ X := mul_le_mul_of_nonneg_right hdD hx0.le
    calc Q = (Q ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ X ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) h6 (by norm_num)
  have hL1 : 1 ≤ L := one_le_pow₀ (by linarith)
  have hLpos : 0 < L := by linarith
  have hLX : L ≤ Real.log X ^ (2 * (A : ℝ)) := by
    rw [show (2 * (A : ℝ)) = ((2 * A : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact pow_le_pow_left₀ hu0.le hlogX1 _
  have hEpos : 0 < E := Real.exp_pos _
  have hinvE : 1 / E ≤ Real.exp (-(c * Real.sqrt (u - 1))) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXslo) hc.le))
  have hE2 : E ^ 2 ≤ Real.exp (2 * c * Real.sqrt (2 * u)) := by
    have hE_hi : E ≤ Real.exp (c * Real.sqrt (2 * u)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXshi) hc.le)
    calc E ^ 2 ≤ Real.exp (c * Real.sqrt (2 * u)) ^ 2 := pow_le_pow_left₀ hEpos.le hE_hi 2
      _ = Real.exp (2 * c * Real.sqrt (2 * u)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  -- reduction, split, buckets
  have hred := LarsenShiftedCarmichael.p246v_reduction d hd1n Q X hQ1 hX1
  have hsplit := LarsenShiftedCarmichael.p246v_split d hd1n hodd hdφ Q L E hL1 (s Xs) hsd
    (fun q₁ => Mx q₁ X) (fun q₁ => Mx_nonneg q₁ X (by linarith))
  have hI : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, 1 ≤ q := fun q hq => (Finset.mem_Icc.1 hq).1
  have b1 := bucket1 A C₅ X L (hL5 X (hx5.trans hxX)) hC₅ (by linarith) hLpos hLX _ hI
  have b2 := bucket2 Xs hXs1 X E (by linarith) (Nat.floor_mono hXTx) hEpos.le (s Xs) (hs Xs) _ hI
  have b3 := bucket3 C₄ X Q (hL4 X (by linarith)) (by linarith) hQX
  have b4 := bucket4 x d T D₀ hx0 (by linarith) hdD hdT ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q₁ : ℕ =>
    E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)))
  rw [← hB4s] at b4
  have herr := err_le x d Q hx16 hd1 hQ1 hlogQ hlogX2
  -- algebra
  set R := ∑ q₁ ∈ Finset.Icc 1 ⌊Q⌋₊,
    ((Nat.gcd q₁ (2 * d) : ℝ) / ((Nat.totient q₁ : ℝ) * (Nat.totient (2 * d) : ℝ))) * Mx q₁ X with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun q₁ _ => mul_nonneg (by positivity) (Mx_nonneg q₁ X (by linarith))
  have hlX4 : Real.log X ^ 4 ≤ 16 * u ^ 4 := by
    have h0 : 0 ≤ Real.log X := Real.log_nonneg hX1
    calc Real.log X ^ 4 ≤ (2 * u) ^ 4 := pow_le_pow_left₀ h0 hlogX2 4
      _ = 16 * u ^ 4 := by ring
  have hB3' : 1 / L * (∑ q₁ ∈ Finset.Icc 1 ⌊Q⌋₊, ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * Mx q₁ X) ≤
      X * (16 * C₄ * u ^ 4 / L) := by
    have h := mul_le_mul_of_nonneg_left b3 (by positivity : (0 : ℝ) ≤ 1 / L)
    have h2 : 1 / L * (C₄ * X * Real.log X ^ 4) ≤ 1 / L * (C₄ * X * (16 * u ^ 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlX4 (by positivity)) (by positivity)
    have e : 1 / L * (C₄ * X * (16 * u ^ 4)) = X * (16 * C₄ * u ^ 4 / L) := by ring
    linarith only [h, h2, e]
  have hB2' : X / E + 6 * Real.sqrt Xs * E ^ 2 ≤
      X * Real.exp (-(c * Real.sqrt (u - 1))) + 6 * (x / x ^ ((1 : ℝ) / 4)) * Real.exp (2 * c * Real.sqrt (2 * u)) := by
    have h1 : X / E ≤ X * Real.exp (-(c * Real.sqrt (u - 1))) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinvE (by linarith)
    have h2 : 6 * Real.sqrt Xs * E ^ 2 ≤ 6 * (x / x ^ ((1 : ℝ) / 4)) * Real.exp (2 * c * Real.sqrt (2 * u)) := by
      gcongr
    linarith only [h1, h2]
  have hinner := add_le_add (add_le_add (add_le_add b1 (b2.trans hB2')) hB3') b4
  have hRle : R ≤ 4 * x * (C₅ / L + Real.exp (-(c * Real.sqrt (u - 1))) + 16 * C₄ * u ^ 4 / L + B4s) +
      24 * (x / x ^ ((1 : ℝ) / 4)) * Real.exp (2 * c * Real.sqrt (2 * u)) := by
    refine hsplit.trans ?_
    have h4d : (0 : ℝ) ≤ 4 / d := by positivity
    have h := mul_le_mul_of_nonneg_left hinner h4d
    have e : 4 / (d : ℝ) * (C₅ * X / L + (X * Real.exp (-(c * Real.sqrt (u - 1))) +
        6 * (x / x ^ ((1 : ℝ) / 4)) * Real.exp (2 * c * Real.sqrt (2 * u))) + X * (16 * C₄ * u ^ 4 / L) +
          X * B4s) =
        4 * x * (C₅ / L + Real.exp (-(c * Real.sqrt (u - 1))) + 16 * C₄ * u ^ 4 / L + B4s) +
          24 / d * (x / x ^ ((1 : ℝ) / 4)) * Real.exp (2 * c * Real.sqrt (2 * u)) := by
      rw [hXdef]; field_simp; ring
    have h24 : 24 / (d : ℝ) * (x / x ^ ((1 : ℝ) / 4)) * Real.exp (2 * c * Real.sqrt (2 * u)) ≤
        24 * (x / x ^ ((1 : ℝ) / 4)) * Real.exp (2 * c * Real.sqrt (2 * u)) := by
      have h1 : 24 / (d : ℝ) ≤ 24 := by rw [div_le_iff₀ hdpos]; linarith
      gcongr
    linarith only [h, e, h24]
  -- final
  have hv2 : (1 + Real.log Q) ^ 2 ≤ (1 + u) ^ 2 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hQ1]) (by linarith) 2
  have hv0 : 0 ≤ (1 + u) ^ 2 := by positivity
  have hmain : 6 * (1 + Real.log Q) ^ 2 * R ≤ 6 * (1 + u) ^ 2 *
      (4 * x * (C₅ / L + Real.exp (-(c * Real.sqrt (u - 1))) + 16 * C₄ * u ^ 4 / L + B4s) +
        24 * (x / x ^ ((1 : ℝ) / 4)) * Real.exp (2 * c * Real.sqrt (2 * u))) :=
    mul_le_mul (by linarith) hRle hR0 (by positivity)
  have hpoly : (1 + u) ^ 2 * (C₅ + 16 * C₄ * u ^ 4) ≤ (C₅ + 16 * C₄) * (1 + u) ^ 6 := by
    have h1 : (1 + u) ^ 2 ≤ (1 + u) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : (1 + u) ^ 2 * u ^ 4 ≤ (1 + u) ^ 6 := by
      calc (1 + u) ^ 2 * u ^ 4 ≤ (1 + u) ^ 2 * (1 + u) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le (by linarith) 4) hv0
        _ = (1 + u) ^ 6 := by ring
    have e : (1 + u) ^ 2 * (C₅ + 16 * C₄ * u ^ 4) = C₅ * (1 + u) ^ 2 + 16 * C₄ * ((1 + u) ^ 2 * u ^ 4) := by ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h1 hC₅
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 16 * C₄)
    have e2 : (C₅ + 16 * C₄) * (1 + u) ^ 6 = C₅ * (1 + u) ^ 6 + 16 * C₄ * (1 + u) ^ 6 := by ring
    rw [e2]
    exact add_le_add h3 h4
  have hpolyx : 24 * (1 + u) ^ 2 * x * ((C₅ + 16 * C₄ * u ^ 4) / L) ≤
      x * ((24 * C₅ + 384 * C₄) * (1 + u) ^ 6 / L) := by
    have h := mul_le_mul_of_nonneg_left hpoly (by positivity : (0 : ℝ) ≤ 24 * x / L)
    have e1 : 24 * (1 + u) ^ 2 * x * ((C₅ + 16 * C₄ * u ^ 4) / L) = 24 * x / L * ((1 + u) ^ 2 * (C₅ + 16 * C₄ * u ^ 4)) := by
      ring
    have e2 : x * ((24 * C₅ + 384 * C₄) * (1 + u) ^ 6 / L) = 24 * x / L * ((C₅ + 16 * C₄) * (1 + u) ^ 6) := by ring
    rw [e1, e2]; exact h
  have hexpand : 6 * (1 + u) ^ 2 *
      (4 * x * (C₅ / L + Real.exp (-(c * Real.sqrt (u - 1))) + 16 * C₄ * u ^ 4 / L + B4s) +
        24 * (x / x ^ ((1 : ℝ) / 4)) * Real.exp (2 * c * Real.sqrt (2 * u))) =
      24 * (1 + u) ^ 2 * x * ((C₅ + 16 * C₄ * u ^ 4) / L) +
        x * (24 * (1 + u) ^ 2 * Real.exp (-(c * Real.sqrt (u - 1))) +
          144 * (1 + u) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * u)) / x ^ ((1 : ℝ) / 4)) +
        24 * (1 + u) ^ 2 * x * B4s := by
    have hx4 : x ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    field_simp
    ring
  calc _ ≤ 6 * (1 + Real.log Q) ^ 2 * R + 2 * Q / d * (Real.log Q + Real.sqrt X * Real.log X) := hred
    _ ≤ _ := by
        have e3 : x * ((24 * C₅ + 384 * C₄) * (1 + u) ^ 6 / L +
            24 * (1 + u) ^ 2 * Real.exp (-(c * Real.sqrt (u - 1))) +
            144 * (1 + u) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * u)) / x ^ ((1 : ℝ) / 4) +
            6 * (u * Q / Real.sqrt x)) =
            x * ((24 * C₅ + 384 * C₄) * (1 + u) ^ 6 / L) +
            x * (24 * (1 + u) ^ 2 * Real.exp (-(c * Real.sqrt (u - 1))) +
              144 * (1 + u) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * u)) / x ^ ((1 : ℝ) / 4)) +
            6 * x * (u * Q / Real.sqrt x) := by ring
        rw [e3]
        linarith only [hmain, hexpand, hpolyx, herr]

end PaSum

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_perd (A : ℕ) (c : ℝ) (hc : 0 < c) (s : ℕ → ℕ)
    (hs : ∀ X : ℕ, vaughanSum (Real.exp (c * Real.sqrt (Real.log X))) (Real.sqrt X) X (s X)
        (fun X' => 1 / X') ≤ 1 / Real.exp (c * Real.sqrt (Real.log X)))
    (C₄ C₅ x₅ : ℝ) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅)
    (hL4 : ∀ x : ℝ, 2 ≤ x → vaughanSum (x ^ ((1 : ℝ) / 6)) 0 x 0 (fun _ => 1) ≤ C₄ * x * Real.log x ^ 4)
    (hL5 : ∀ x : ℝ, x₅ ≤ x → vaughanSum (Real.log x ^ (2 * (A : ℝ))) 0 x 0 (fun _ => 1) ≤
        C₅ * x / Real.log x ^ (2 * (A : ℝ)))
    (δ x T D₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3) (hx16 : 16 ≤ x) (hx5 : x₅ ≤ x) (hD₀ : 1 ≤ D₀)
    (hT : T ≤ Real.sqrt x) (hQD : x ^ (6 * δ) ≤ D₀ * x)
    (d : ℕ) (hdD : D₀ ≤ (d : ℝ)) (hdT : (d : ℝ) ≤ T) (hdφ : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ))
    (hodd : ¬ 2 ∣ d)
    (hsd : ∀ q₁ : ℕ, 1 ≤ q₁ → s ⌊T * x⌋₊ ∣ q₁ →
      ¬ (2 * (q₁ : ℝ) / Real.log x ^ (2 * A) < (Nat.gcd q₁ (2 * d) : ℝ))) :
    ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q ≤
      x * ((24 * C₅ + 384 * C₄) * (1 + Real.log x) ^ 6 / Real.log x ^ (2 * A) +
          24 * (1 + Real.log x) ^ 2 * Real.exp (-(c * Real.sqrt (Real.log x - 1))) +
          144 * (1 + Real.log x) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * Real.log x)) / x ^ ((1 : ℝ) / 4) +
          6 * (Real.log x * x ^ δ / Real.sqrt x)) +
        24 * (1 + Real.log x) ^ 2 * x *
          ∑ q₁ ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q₁ : ℕ =>
              Real.exp (c * Real.sqrt (Real.log ⌊T * x⌋₊)) < (q₁ : ℝ) ∧
                2 * (q₁ : ℝ) / Real.log x ^ (2 * A) < (Nat.gcd q₁ (2 * d) : ℝ)),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive),
                ⨆ Y : Set.Icc (0 : ℝ) (T * x), (fun X' => 1 / max X' (D₀ * x)) Y * ‖psiPrime χ Y‖ :=
  PaSum.per_d A c hc s hs C₄ C₅ x₅ hC₄ hC₅ hL4 hL5 δ x T D₀ hδ hδ' hx16 hx5 hD₀ hT hQD d hdD hdT hdφ hodd hsd
