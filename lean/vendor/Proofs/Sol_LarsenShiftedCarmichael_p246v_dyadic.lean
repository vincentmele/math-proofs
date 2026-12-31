/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246v_dyadic`, Prove2Me theorem 95104d51-8541-5930-b54e-6e530b6c6cec
  https://prove2.me/theorems/95104d51-8541-5930-b54e-6e530b6c6cec
Submission c0819459-c994-4ed4-813a-f3521520eb16 by vincentmele,
  submitted 2026-12-29 21:22 UTC, accepted 2026-12-29 21:23 UTC.
Statement by vincentmele, published 2026-12-29 21:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:23 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_dyadic`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_larsen_lemma_4

/-!
Lemma 4 with the weight `1/max(X', X₀)`: for `2 ≤ X₀ ≤ X₁` and `Q⁶ ≤ X₀`,
`Σ_{q ≤ Q} q/φ(q) Σ*_χ max_{X' ≤ X₁} |ψ'(X', χ)| / max(X', X₀) ≪ (1 + log(X₁/X₀)) log⁴ X₁`.

Split `[0, X₁]` at `X_i = 2^i X₀`, `0 ≤ i ≤ m = ⌈log₂(X₁/X₀)⌉`: on `[0, X₀]` the weight is `1/X₀`, and on
`(X_{i-1}, X_i]` it is less than `2/X_i`. So the inner maximum is at most `Σ_i (2/X_i) max_{X' ≤ X_i} |ψ'(X', χ)|`,
and Larsen's Lemma 4 at the scale `X_i` (whose moduli reach `X_i^{1/6} ≥ X₀^{1/6} ≥ Q`) bounds each term by
`2 C log⁴ X_i ≤ 32 C log⁴ X₁`.
-/

open LarsenShiftedCarmichael Finset

namespace PaDyadic

/-- `|ψ'(Y, χ)| ≤ ψ(X) + X` for `0 ≤ Y ≤ X`. -/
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

private lemma bdd {q : ℕ} (χ : DirichletCharacter ℂ q) (a X W : ℝ) (ha : 0 ≤ a) (w : ℝ → ℝ)
    (hw : ∀ Y, a ≤ Y → Y ≤ X → 0 ≤ w Y ∧ w Y ≤ W) :
    BddAbove (Set.range fun Y : Set.Icc a X => w Y * ‖psiPrime χ Y‖) := by
  refine ⟨W * ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n) + X), ?_⟩
  rintro _ ⟨Y, rfl⟩
  have h1 := hw Y Y.2.1 Y.2.2
  have h2 := norm_psiPrime_le χ (ha.trans Y.2.1) Y.2.2
  exact mul_le_mul h1.2 h2 (norm_nonneg _) (h1.1.trans h1.2)

/-- The inner supremum with weight `1` is nonnegative. -/
private lemma sup_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) (hX : 0 ≤ X) :
    0 ≤ ⨆ Y : Set.Icc (0 : ℝ) X, (fun _ => (1 : ℝ)) Y * ‖psiPrime χ Y‖ := by
  have hb := bdd χ 0 X 1 le_rfl (fun _ => (1 : ℝ)) (fun _ _ _ => ⟨zero_le_one, le_rfl⟩)
  exact le_trans (by simp only [one_mul]; exact norm_nonneg (psiPrime χ 0))
    (le_ciSup hb ⟨0, Set.mem_Icc.2 ⟨le_rfl, hX⟩⟩)

private lemma le_sup {q : ℕ} (χ : DirichletCharacter ℂ q) (X Y : ℝ) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) :
    ‖psiPrime χ Y‖ ≤ ⨆ Y : Set.Icc (0 : ℝ) X, (fun _ => (1 : ℝ)) Y * ‖psiPrime χ Y‖ := by
  have hb := bdd χ 0 X 1 le_rfl (fun _ => (1 : ℝ)) (fun _ _ _ => ⟨zero_le_one, le_rfl⟩)
  have := le_ciSup hb ⟨Y, Set.mem_Icc.2 ⟨hY0, hYX⟩⟩
  simpa only [one_mul] using this

/-- The pointwise dyadic bound. -/
private lemma pointwise {q : ℕ} (χ : DirichletCharacter ℂ q) (X₀ X₁ : ℝ) (hX₀ : 0 < X₀) (m : ℕ)
    (hm : X₁ ≤ 2 ^ m * X₀) (Y : ℝ) (hY0 : 0 ≤ Y) (hY1 : Y ≤ X₁) :
    1 / max Y X₀ * ‖psiPrime χ Y‖ ≤
      ∑ i ∈ Finset.range (m + 1), (2 / (2 ^ i * X₀)) *
        ⨆ Y : Set.Icc (0 : ℝ) (2 ^ i * X₀), (fun _ => (1 : ℝ)) Y * ‖psiPrime χ Y‖ := by
  have hterm : ∀ i ∈ Finset.range (m + 1), 0 ≤ (2 / (2 ^ i * X₀)) *
      ⨆ Y : Set.Icc (0 : ℝ) (2 ^ i * X₀), (fun _ => (1 : ℝ)) Y * ‖psiPrime χ Y‖ :=
    fun i _ => mul_nonneg (by positivity) (sup_nonneg χ _ (by positivity))
  -- the least `i` with `Y ≤ 2^i X₀`
  have hex : ∃ i : ℕ, Y ≤ 2 ^ i * X₀ := ⟨m, hY1.trans hm⟩
  classical
  set i := Nat.find hex with hi
  have hiY : Y ≤ 2 ^ i * X₀ := Nat.find_spec hex
  have him : i ≤ m := Nat.find_min' hex (hY1.trans hm)
  have hsingle := Finset.single_le_sum hterm (Finset.mem_range.2 (Nat.lt_succ_of_le him))
  refine le_trans ?_ hsingle
  have hsup := le_sup χ (2 ^ i * X₀) Y hY0 hiY
  have hnn : 0 ≤ ‖psiPrime χ Y‖ := norm_nonneg _
  have hw : 1 / max Y X₀ ≤ 2 / (2 ^ i * X₀) := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0, pow_zero, one_mul]
      rw [div_le_div_iff₀ (lt_max_of_lt_right hX₀) hX₀]
      have := le_max_right Y X₀
      linarith
    · have hprev : ¬ Y ≤ 2 ^ (i - 1) * X₀ := Nat.find_min hex (by omega)
      push_neg at hprev
      have hYpos : 0 < Y := lt_of_lt_of_le (by positivity) hprev.le
      have hmax : Y ≤ max Y X₀ := le_max_left _ _
      have h2 : (2 : ℝ) ^ i = 2 * 2 ^ (i - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [div_le_div_iff₀ (lt_of_lt_of_le hYpos hmax) (by positivity), h2]
      nlinarith
  calc 1 / max Y X₀ * ‖psiPrime χ Y‖ ≤ 2 / (2 ^ i * X₀) * ‖psiPrime χ Y‖ :=
        mul_le_mul_of_nonneg_right hw hnn
    _ ≤ _ := mul_le_mul_of_nonneg_left hsup (by positivity)

/-- `vaughanSum` with weight `1` and lower end `0` grows with `Q`. -/
private lemma vaughanSum_mono (Q Q' X : ℝ) (hX : 0 ≤ X) (hQ : Q ≤ Q') :
    vaughanSum Q 0 X 0 (fun _ => 1) ≤ vaughanSum Q' 0 X 0 (fun _ => 1) := by
  unfold vaughanSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hQ))
  · intro q _ _
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun χ _ => sup_nonneg χ X hX)

end PaDyadic

open PaDyadic in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_dyadic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q X₀ X₁ : ℝ, 2 ≤ X₀ → X₀ ≤ X₁ → Q ^ 6 ≤ X₀ →
      vaughanSum Q 0 X₁ 0 (fun X' => 1 / max X' X₀) ≤
        C * (1 + Real.log (X₁ / X₀)) * Real.log X₁ ^ 4 := by
  obtain ⟨C₄, hC₄⟩ := LarsenShiftedCarmichael.larsen_lemma_4
  set C' := max C₄ 0 with hC'
  refine ⟨64 * C', by positivity, fun Q X₀ X₁ hX₀ hX₀₁ hQ => ?_⟩
  have hX₀pos : 0 < X₀ := by linarith
  have hX₁pos : 0 < X₁ := by linarith
  have hratio : 1 ≤ X₁ / X₀ := by rw [le_div_iff₀ hX₀pos]; linarith
  set m := ⌈Real.logb 2 (X₁ / X₀)⌉₊ with hmdef
  have hlogb0 : 0 ≤ Real.logb 2 (X₁ / X₀) := Real.logb_nonneg (by norm_num) hratio
  have hm1 : X₁ ≤ 2 ^ m * X₀ := by
    have h1 : X₁ / X₀ ≤ (2 : ℝ) ^ m := by
      calc X₁ / X₀ = (2 : ℝ) ^ Real.logb 2 (X₁ / X₀) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ m := Real.rpow_natCast _ _
    rwa [div_le_iff₀ hX₀pos] at h1
  have hm2 : (2 : ℝ) ^ m * X₀ ≤ 2 * X₁ := by
    have h1 : (2 : ℝ) ^ m ≤ 2 * (X₁ / X₀) := by
      calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 (X₁ / X₀) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hlogb0).le
        _ = 2 * (X₁ / X₀) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
              Real.rpow_one]; ring
    rw [mul_div_assoc'] at h1
    rwa [le_div_iff₀ hX₀pos] at h1
  -- the scales `X_i = 2^i X₀`
  have hXi : ∀ i ∈ Finset.range (m + 1), 2 ≤ (2 : ℝ) ^ i * X₀ ∧ (2 : ℝ) ^ i * X₀ ≤ 2 * X₁ := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    constructor
    · have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      nlinarith
    · have : (2 : ℝ) ^ i ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) him
      nlinarith
  -- Step 1: the pointwise bound, summed
  have step1 : vaughanSum Q 0 X₁ 0 (fun X' => 1 / max X' X₀) ≤
      ∑ i ∈ Finset.range (m + 1), (2 / (2 ^ i * X₀)) * vaughanSum Q 0 (2 ^ i * X₀) 0 (fun _ => 1) := by
    classical
    unfold vaughanSum
    calc _ ≤ ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => ¬ 0 ∣ q), ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
            ∑ i ∈ Finset.range (m + 1), (2 / (2 ^ i * X₀)) *
              ⨆ Y : Set.Icc (0 : ℝ) (2 ^ i * X₀), (fun _ => (1 : ℝ)) Y * ‖psiPrime χ Y‖ := by
          refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun χ _ => ?_) (by positivity)
          have : Nonempty (Set.Icc (0 : ℝ) X₁) := ⟨⟨0, Set.mem_Icc.2 ⟨le_rfl, hX₁pos.le⟩⟩⟩
          refine ciSup_le fun Y => ?_
          exact pointwise χ X₀ X₁ hX₀pos m hm1 Y Y.2.1 Y.2.2
      _ = _ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          refine Finset.sum_congr rfl fun χ _ => ?_
          ring
  -- Step 2: Lemma 4 at each scale
  have hlogX₁ : 0 < Real.log X₁ := Real.log_pos (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log X₁ := Real.log_le_log (by norm_num) (by linarith)
  have step2 : ∀ i ∈ Finset.range (m + 1), (2 / (2 ^ i * X₀)) * vaughanSum Q 0 (2 ^ i * X₀) 0 (fun _ => 1) ≤
      32 * C' * Real.log X₁ ^ 4 := by
    intro i hi
    obtain ⟨hXi2, hXiX⟩ := hXi i hi
    set Xi := (2 : ℝ) ^ i * X₀ with hXidef
    have hXipos : 0 < Xi := by linarith
    have hQXi : Q ≤ Xi ^ ((1 : ℝ) / 6) := by
      rcases le_or_gt Q 0 with hQ0 | hQ0
      · exact hQ0.trans (Real.rpow_nonneg hXipos.le _)
      · have h6 : Q ^ 6 ≤ Xi := hQ.trans (by
          have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
          rw [hXidef]; nlinarith)
        calc Q = (Q ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_mul hQ0.le]; norm_num
          _ ≤ Xi ^ ((1 : ℝ) / 6) := by
              refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
              rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h6
    have hL4 := hC₄ Xi hXi2
    have hmono := vaughanSum_mono Q (Xi ^ ((1 : ℝ) / 6)) Xi hXipos.le hQXi
    have hlogXi : Real.log Xi ≤ 2 * Real.log X₁ := by
      have := Real.log_le_log hXipos hXiX
      rw [Real.log_mul (by norm_num) hX₁pos.ne'] at this
      linarith
    have hlogXi0 : 0 ≤ Real.log Xi := Real.log_nonneg (by linarith)
    have hpow : Real.log Xi ^ 4 ≤ 16 * Real.log X₁ ^ 4 := by
      calc Real.log Xi ^ 4 ≤ (2 * Real.log X₁) ^ 4 := pow_le_pow_left₀ hlogXi0 hlogXi 4
        _ = 16 * Real.log X₁ ^ 4 := by ring
    have hvs : vaughanSum Q 0 Xi 0 (fun _ => 1) ≤ C' * Xi * Real.log Xi ^ 4 := by
      refine hmono.trans (hL4.trans ?_)
      have : C₄ ≤ C' := le_max_left _ _
      have h0 : 0 ≤ Xi * Real.log Xi ^ 4 := by positivity
      nlinarith
    have hC'0 : 0 ≤ C' := le_max_right _ _
    calc 2 / Xi * vaughanSum Q 0 Xi 0 (fun _ => 1) ≤ 2 / Xi * (C' * Xi * Real.log Xi ^ 4) :=
          mul_le_mul_of_nonneg_left hvs (by positivity)
      _ = 2 * C' * Real.log Xi ^ 4 := by field_simp
      _ ≤ 2 * C' * (16 * Real.log X₁ ^ 4) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 32 * C' * Real.log X₁ ^ 4 := by ring
  -- Step 3: count the scales
  have hcount : ((m + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (X₁ / X₀)) := by
    have h1 : (m : ℝ) < Real.logb 2 (X₁ / X₀) + 1 := Nat.ceil_lt_add_one hlogb0
    have hlog2pos : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlr : 0 ≤ Real.log (X₁ / X₀) := Real.log_nonneg hratio
    have h2 : Real.logb 2 (X₁ / X₀) ≤ 2 * Real.log (X₁ / X₀) := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      nlinarith
    push_cast
    linarith
  calc vaughanSum Q 0 X₁ 0 (fun X' => 1 / max X' X₀)
      ≤ ∑ i ∈ Finset.range (m + 1), (2 / (2 ^ i * X₀)) * vaughanSum Q 0 (2 ^ i * X₀) 0 (fun _ => 1) := step1
    _ ≤ ∑ _i ∈ Finset.range (m + 1), 32 * C' * Real.log X₁ ^ 4 := Finset.sum_le_sum step2
    _ = ((m + 1 : ℕ) : ℝ) * (32 * C' * Real.log X₁ ^ 4) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 * (1 + Real.log (X₁ / X₀)) * (32 * C' * Real.log X₁ ^ 4) :=
        mul_le_mul_of_nonneg_right hcount (by have := le_max_right C₄ 0; positivity)
    _ = 64 * C' * (1 + Real.log (X₁ / X₀)) * Real.log X₁ ^ 4 := by ring
