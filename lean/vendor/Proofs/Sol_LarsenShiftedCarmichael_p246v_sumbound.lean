/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246v_sumbound`, Prove2Me theorem 30eecfad-f491-5501-9759-eedba0f5059e
  https://prove2.me/theorems/30eecfad-f491-5501-9759-eedba0f5059e
Submission 94a0b2e8-5b39-4904-aa29-54b9ee631e99 by vincentmele,
  submitted 2026-12-29 21:30 UTC, accepted 2026-12-29 21:34 UTC.
Statement by vincentmele, published 2026-12-29 21:30 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_sumbound`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_larsen_lemma_4
import Theorems.Thm_LarsenShiftedCarmichael_larsen_lemma_5
import Theorems.Thm_LarsenShiftedCarmichael_p246v_perd
import Theorems.Thm_LarsenShiftedCarmichael_p246v_badcount
import Theorems.Thm_LarsenShiftedCarmichael_p246v_dyadic

/-!
The double sum `Σ_{d ∈ 𝒟} Σ_{q ≤ x^δ, 2d | q} E(dx, q)` bounded by explicit functions of `x`.

Each `d` is handled by `p246v_perd` (Larsen's buckets 1–3, with Lemmas 4 and 5 and the Lemma 6 hypothesis); the
fourth bucket is summed over `d` first: for a fixed modulus `q₁ > E = exp(c√log⌊Tx⌋)` at most
`L |𝒟| 2^{-g}` divisors `d` have `(q₁, 2d) > 2q₁/L` (`p246v_badcount`, with `P = (log x)^γ` and
`g = (c√(log x - 1) - 2A log log x)/(γ log log x)`), and the remaining sum over `q₁` is the dyadic form of Lemma 4
(`p246v_dyadic`) on `[D₀x, Tx]`.
-/

open LarsenShiftedCarmichael Finset

namespace PaSumB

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

private lemma supW_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (a X W : ℝ) (ha : 0 ≤ a) (haX : a ≤ X) (w : ℝ → ℝ)
    (hw : ∀ Y, a ≤ Y → Y ≤ X → 0 ≤ w Y ∧ w Y ≤ W) :
    0 ≤ ⨆ Y : Set.Icc a X, w Y * ‖psiPrime χ Y‖ := by
  refine le_trans ?_ (le_ciSup (bddW χ a X W ha w hw) ⟨a, Set.mem_Icc.2 ⟨le_rfl, haX⟩⟩)
  exact mul_nonneg (hw a le_rfl haX).1 (norm_nonneg _)

private lemma sqrt_le_self' (n : ℝ) (hn : 1 ≤ n) : Real.sqrt n ≤ n :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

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

open Classical in
private lemma vs_G (Q Z W : ℝ) : vaughanSum Q 0 Z 0 (fun X' => 1 / max X' W) =
    ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ((q : ℝ) / (Nat.totient q : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ⨆ Y : Set.Icc (0 : ℝ) Z, (fun X' => 1 / max X' W) Y * ‖psiPrime χ Y‖ := by
  unfold vaughanSum
  rw [Finset.filter_true_of_mem (fun q hq => by rw [mem_Icc] at hq; rw [zero_dvd_iff]; omega)]

/-- The fourth bucket summed over `d`. -/
private lemma sumB4 (N w : ℕ) (hN : Squarefree N) (hodd : ¬ 2 ∣ N) (hw : 2 * w < N.primeFactors.card)
    (P : ℝ) (hP : 1 < P) (hNP : ∀ p ∈ N.primeFactors, (p : ℝ) ≤ P) (L : ℝ) (hL : 1 ≤ L) (E g : ℝ)
    (hg : ∀ q₁ : ℕ, E < (q₁ : ℝ) → g ≤ Real.log (q₁ / L) / Real.log P)
    (I : Finset ℕ) (hI : ∀ q ∈ I, 1 ≤ q) (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ d ∈ (Nat.divisors N).filter (fun d => d.primeFactors.card = w),
        ∑ q₁ ∈ I.filter (fun q₁ : ℕ => E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)), f q₁ ≤
      L * (((Nat.divisors N).filter (fun d => d.primeFactors.card = w)).card : ℝ) * (1 / 2 : ℝ) ^ g *
        ∑ q₁ ∈ I, f q₁ := by
  classical
  set D := (Nat.divisors N).filter (fun d => d.primeFactors.card = w) with hD
  have hswap : ∑ d ∈ D, ∑ q₁ ∈ I.filter (fun q₁ : ℕ => E < (q₁ : ℝ) ∧
      2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)), f q₁ =
      ∑ q₁ ∈ I, ∑ d ∈ D, if E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ) then f q₁ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun q₁ hq₁ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfq := hf q₁
  have hR0 : 0 ≤ L * (D.card : ℝ) * (1 / 2 : ℝ) ^ g := by
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ g := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  by_cases hEq : E < (q₁ : ℝ)
  · have hfilt : D.filter (fun d => E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)) =
        D.filter (fun d => 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)) :=
      Finset.filter_congr fun d _ => ⟨fun h => h.2, fun h => ⟨hEq, h⟩⟩
    rw [hfilt]
    have hbc := LarsenShiftedCarmichael.p246v_badcount N w hN hodd hw P hP hNP q₁ (hI q₁ hq₁) L hL
    rw [← hD] at hbc
    have hexp : (1 / 2 : ℝ) ^ (Real.log (q₁ / L) / Real.log P) ≤ (1 / 2 : ℝ) ^ g :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (hg q₁ hEq)
    have h2 : L * (D.card : ℝ) * (1 / 2 : ℝ) ^ (Real.log (q₁ / L) / Real.log P) ≤
        L * (D.card : ℝ) * (1 / 2 : ℝ) ^ g :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    exact mul_le_mul_of_nonneg_right (hbc.trans h2) hfq
  · have hfilt : D.filter (fun d => E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)) = ∅ :=
      Finset.filter_false_of_mem fun d _ h => hEq h.1
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg hR0 hfq

/-- `2 < log x` for `x ≥ 16`. -/
private lemma log_gt_two' (x : ℝ) (hx : 16 ≤ x) : 2 < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

end PaSumB

set_option maxHeartbeats 1000000 in
open PaSumB in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_sumbound (A : ℕ) (hA : 1 ≤ A) (γ : ℝ) (hγ : 1 ≤ γ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3)
    (c : ℝ) (hc : 0 < c) (s : ℕ → ℕ)
    (hs : ∀ X : ℕ, vaughanSum (Real.exp (c * Real.sqrt (Real.log X))) (Real.sqrt X) X (s X)
        (fun X' => 1 / X') ≤ 1 / Real.exp (c * Real.sqrt (Real.log X))) :
    ∃ K x₁ : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x₁ ≤ x → ∀ (T D₀ : ℝ) (N w : ℕ), Squarefree N →
      (∀ p ∈ N.primeFactors, 3 ≤ p ∧ (p : ℝ) ≤ Real.log x ^ γ) → 2 * w < N.primeFactors.card →
      1 ≤ D₀ → T ≤ Real.sqrt x → x ^ (6 * δ) ≤ D₀ * x →
      (∀ d ∈ (Nat.divisors N).filter (fun d => d.primeFactors.card = w),
          D₀ ≤ (d : ℝ) ∧ (d : ℝ) ≤ T ∧ (d : ℝ) ≤ 2 * (Nat.totient d : ℝ)) →
      (Nat.gcd (s ⌊T * x⌋₊) N : ℝ) < (s ⌊T * x⌋₊ : ℝ) / Real.log x ^ (2 * A) →
      ∑ d ∈ (Nat.divisors N).filter (fun d => d.primeFactors.card = w),
          ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q ≤
        K * (((Nat.divisors N).filter fun d => d.primeFactors.card = w).card : ℝ) * x *
          ((1 + Real.log x) ^ 6 / Real.log x ^ (2 * A) +
            (1 + Real.log x) ^ 2 * Real.exp (-(c * Real.sqrt (Real.log x - 1))) +
            (1 + Real.log x) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * Real.log x)) / x ^ ((1 : ℝ) / 4) +
            (1 + Real.log x) ^ 7 * Real.log x ^ (2 * A) *
              (1 / 2 : ℝ) ^ ((c * Real.sqrt (Real.log x - 1) - 2 * A * Real.log (Real.log x)) /
                (γ * Real.log (Real.log x))) +
            Real.log x * x ^ δ / Real.sqrt x) := by
  obtain ⟨C₄, hC₄⟩ := LarsenShiftedCarmichael.larsen_lemma_4
  obtain ⟨C₅, x₅, hC₅⟩ := LarsenShiftedCarmichael.larsen_lemma_5 (2 * (A : ℝ)) (by
    have : (1 : ℝ) ≤ A := by exact_mod_cast hA
    linarith)
  obtain ⟨Cd, hCd0, hCd⟩ := LarsenShiftedCarmichael.p246v_dyadic
  set C₄' := max C₄ 0 with hC₄'
  set C₅' := max C₅ 0 with hC₅'
  have hC₄0 : 0 ≤ C₄' := le_max_right _ _
  have hC₅0 : 0 ≤ C₅' := le_max_right _ _
  have hL4 : ∀ X : ℝ, 2 ≤ X → vaughanSum (X ^ ((1 : ℝ) / 6)) 0 X 0 (fun _ => 1) ≤ C₄' * X * Real.log X ^ 4 := by
    intro X hX
    refine (hC₄ X hX).trans ?_
    have : 0 ≤ X * Real.log X ^ 4 := mul_nonneg (by linarith) (pow_nonneg (Real.log_nonneg (by linarith)) 4)
    have h := mul_le_mul_of_nonneg_right (le_max_left C₄ 0) this
    linarith only [h]
  have hL5 : ∀ X : ℝ, max x₅ 16 ≤ X → vaughanSum (Real.log X ^ (2 * (A : ℝ))) 0 X 0 (fun _ => 1) ≤
      C₅' * X / Real.log X ^ (2 * (A : ℝ)) := by
    intro X hX
    refine (hC₅ X ((le_max_left _ _).trans hX)).trans ?_
    have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
    have hlog : 0 < Real.log X := Real.log_pos (by linarith)
    have hpos : 0 < Real.log X ^ (2 * (A : ℝ)) := Real.rpow_pos_of_pos hlog _
    rw [div_le_div_iff_of_pos_right hpos]
    exact mul_le_mul_of_nonneg_right (le_max_left C₅ 0) (by linarith)
  refine ⟨24 * C₅' + 384 * C₄' + 384 * Cd + 174, max x₅ 16, by positivity, ?_⟩
  intro x hx T D₀ N w hN hp hw hD₀ hT hQD hdprop hgcd
  classical
  set D := (Nat.divisors N).filter (fun d => d.primeFactors.card = w) with hD
  have hx16 : 16 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  by_cases hDe : D = ∅
  · rw [hDe, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
  obtain ⟨d₀, hd₀⟩ := Finset.nonempty_iff_ne_empty.2 hDe
  have hDT : D₀ ≤ T := (hdprop d₀ hd₀).1.trans (hdprop d₀ hd₀).2.1
  have hT1 : 1 ≤ T := hD₀.trans hDT
  have hoddN : ¬ 2 ∣ N := by
    intro h
    have := (hp 2 (Nat.mem_primeFactors.2 ⟨Nat.prime_two, h, hN.ne_zero⟩)).1
    omega
  have hu2 := log_gt_two' x hx16
  obtain ⟨hXs1, hXslo, hXshi, -⟩ := scale_facts x T hx16 hT1 hT
  set u := Real.log x with hu
  set L := u ^ (2 * A) with hLdef
  set Xs := ⌊T * x⌋₊ with hXsdef
  set E := Real.exp (c * Real.sqrt (Real.log Xs)) with hEdef
  set Q := x ^ δ with hQdef
  have hu0 : 0 < u := by linarith
  have hL1 : 1 ≤ L := one_le_pow₀ (by linarith)
  have hLpos : 0 < L := by linarith
  -- the exceptional modulus
  have hspos : 1 ≤ s Xs := by
    by_contra h
    push_neg at h
    have h0 : s Xs = 0 := by omega
    rw [h0, Nat.gcd_zero_left] at hgcd
    simp only [Nat.cast_zero, zero_div] at hgcd
    exact absurd hgcd (not_lt.2 (Nat.cast_nonneg N))
  have hsd : ∀ d ∈ D, ∀ q₁ : ℕ, 1 ≤ q₁ → s Xs ∣ q₁ →
      ¬ (2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)) := by
    intro d hd q₁ hq₁ hsq
    obtain ⟨m, rfl⟩ := hsq
    have hdN : d ∣ N := Nat.dvd_of_mem_divisors (Finset.mem_filter.1 hd).1
    have h1 : Nat.gcd (s Xs * m) (2 * d) ≤ 2 * Nat.gcd (s Xs * m) d := by
      have h1a : Nat.gcd (s Xs * m) (2 * d) ∣ Nat.gcd (2 * (s Xs * m)) (2 * d) :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Dvd.intro_left 2 rfl)) (Nat.gcd_dvd_right _ _)
      rw [Nat.gcd_mul_left] at h1a
      exact Nat.le_of_dvd (by have := Nat.gcd_pos_of_pos_left d (by omega : 0 < s Xs * m); omega) h1a
    have h2 : Nat.gcd (s Xs * m) d ∣ m * Nat.gcd (s Xs) N := by
      have h2a : Nat.gcd (s Xs * m) d ∣ Nat.gcd (s Xs * m) (d * m) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right d m))
      rw [Nat.gcd_mul_right] at h2a
      rw [mul_comm m]
      exact h2a.trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_gcd_of_dvd_right _ hdN) m)
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hq₁; omega
      · exact h
    have h3 : (Nat.gcd (s Xs * m) d : ℝ) ≤ m * Nat.gcd (s Xs) N := by
      exact_mod_cast Nat.le_of_dvd (by positivity) h2
    have h4 : (m : ℝ) * Nat.gcd (s Xs) N < m * (s Xs / L) := by
      have hgcd' : (Nat.gcd (s Xs) N : ℝ) < (s Xs : ℝ) / L := hgcd
      exact mul_lt_mul_of_pos_left hgcd' (by exact_mod_cast hm)
    have h5 : ((Nat.gcd (s Xs * m) (2 * d) : ℕ) : ℝ) ≤ 2 * (Nat.gcd (s Xs * m) d : ℝ) := by
      exact_mod_cast h1
    intro hbad
    push_cast at hbad
    have e : 2 * ((s Xs : ℝ) * m) / L = 2 * (m * ((s Xs : ℝ) / L)) := by ring
    rw [e] at hbad
    linarith only [hbad, h3, h4, h5]
  -- per d
  have hper : ∀ d ∈ D, ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q ≤
      x * ((24 * C₅' + 384 * C₄') * (1 + u) ^ 6 / L +
          24 * (1 + u) ^ 2 * Real.exp (-(c * Real.sqrt (u - 1))) +
          144 * (1 + u) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * u)) / x ^ ((1 : ℝ) / 4) +
          6 * (u * Q / Real.sqrt x)) +
        24 * (1 + u) ^ 2 * x *
          ∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q₁ : ℕ => E < (q₁ : ℝ) ∧
              2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive),
                ⨆ Y : Set.Icc (0 : ℝ) (T * x), (fun X' => 1 / max X' (D₀ * x)) Y * ‖psiPrime χ Y‖ := by
    intro d hd
    obtain ⟨h1, h2, h3⟩ := hdprop d hd
    have hoddd : ¬ 2 ∣ d := fun h2d => hoddN (h2d.trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.1 hd).1))
    exact LarsenShiftedCarmichael.p246v_perd A c hc s hs C₄' C₅' (max x₅ 16) hC₄0 hC₅0 hL4 hL5 δ x T D₀
      hδ hδ' hx16 hx hD₀ hT hQD d h1 h2 h3 hoddd (hsd d hd)
  -- the fourth bucket
  set Gs : ℕ → ℝ := fun q₁ => ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive),
        ⨆ Y : Set.Icc (0 : ℝ) (T * x), (fun X' => 1 / max X' (D₀ * x)) Y * ‖psiPrime χ Y‖ with hGs
  have hD0x : 0 < D₀ * x := by nlinarith
  have hGs0 : ∀ q₁, 0 ≤ Gs q₁ := fun q₁ => mul_nonneg (by positivity) (Finset.sum_nonneg fun χ _ =>
    supW_nonneg χ 0 (T * x) (1 / (D₀ * x)) le_rfl (by nlinarith) (fun X' => 1 / max X' (D₀ * x))
      (fun _ _ _ => ⟨one_div_nonneg.2 (le_max_of_le_right hD0x.le),
        one_div_le_one_div_of_le hD0x (le_max_right _ _)⟩))
  set g := (c * Real.sqrt (u - 1) - 2 * A * Real.log u) / (γ * Real.log u) with hgdef
  have hlogu : 0 < Real.log u := Real.log_pos (by linarith)
  have hP : 1 < u ^ γ := Real.one_lt_rpow (by linarith) (by linarith)
  have hNP : ∀ p ∈ N.primeFactors, (p : ℝ) ≤ u ^ γ := fun p hp' => (hp p hp').2
  have hg : ∀ q₁ : ℕ, E < (q₁ : ℝ) → g ≤ Real.log (q₁ / L) / Real.log (u ^ γ) := by
    intro q₁ hq₁
    have hEpos : 0 < E := Real.exp_pos _
    have hq0 : 0 < (q₁ : ℝ) := hEpos.trans hq₁
    rw [Real.log_rpow hu0, Real.log_div hq0.ne' hLpos.ne', hLdef, Real.log_pow, hgdef]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : Real.log E < Real.log q₁ := Real.log_lt_log hEpos hq₁
    rw [hEdef, Real.log_exp] at h1
    have h2 : c * Real.sqrt (u - 1) ≤ c * Real.sqrt (Real.log Xs) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXslo) hc.le
    push_cast
    linarith only [h1, h2]
  have hI : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, 1 ≤ q := fun q hq => (Finset.mem_Icc.1 hq).1
  have hB4 := sumB4 N w hN hoddN hw (u ^ γ) hP hNP L hL1 E g hg (Finset.Icc 1 ⌊Q⌋₊) hI Gs hGs0
  rw [← hD] at hB4
  have hvs : ∑ q₁ ∈ Finset.Icc 1 ⌊Q⌋₊, Gs q₁ ≤ 16 * Cd * (1 + u) ^ 5 := by
    have h := vs_G Q (T * x) (D₀ * x)
    have hdy := hCd Q (D₀ * x) (T * x) (by nlinarith) (mul_le_mul_of_nonneg_right hDT hx0.le) (by
      rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      calc x ^ (δ * ((6 : ℕ) : ℝ)) = x ^ (6 * δ) := by push_cast; ring_nf
        _ ≤ D₀ * x := hQD)
    rw [h] at hdy
    refine hdy.trans ?_
    have hsxx : Real.sqrt x ≤ x := sqrt_le_self' x (by linarith)
    have hTxx : T * x ≤ x * x := by
      calc T * x ≤ Real.sqrt x * x := mul_le_mul_of_nonneg_right hT hx0.le
        _ ≤ x * x := mul_le_mul_of_nonneg_right hsxx hx0.le
    have hlTx : Real.log (T * x) ≤ 2 * u := by
      have := Real.log_le_log (by nlinarith) hTxx
      rw [Real.log_mul hx0.ne' hx0.ne'] at this; linarith only [this]
    have hlTx0 : 0 ≤ Real.log (T * x) := Real.log_nonneg (by nlinarith)
    have hratio : Real.log (T * x / (D₀ * x)) ≤ u := by
      have e : T * x / (D₀ * x) = T / D₀ := by field_simp
      rw [e]
      have hT0 : 0 < T := by linarith
      have h1 : Real.log (T / D₀) ≤ Real.log T :=
        Real.log_le_log (div_pos hT0 (by linarith)) (div_le_self hT0.le hD₀)
      have h2 : Real.log T ≤ Real.log (Real.sqrt x) := Real.log_le_log hT0 hT
      have h3 : Real.log (Real.sqrt x) = u / 2 := by
        rw [Real.log_sqrt hx0.le]
      linarith only [h1, h2, h3, hu0]
    have hratio0 : 0 ≤ 1 + Real.log (T * x / (D₀ * x)) := by
      have : 1 ≤ T * x / (D₀ * x) := by rw [le_div_iff₀ hD0x]; nlinarith
      have := Real.log_nonneg this
      linarith
    have hl4 : Real.log (T * x) ^ 4 ≤ 16 * (1 + u) ^ 4 := by
      calc Real.log (T * x) ^ 4 ≤ (2 * u) ^ 4 := pow_le_pow_left₀ hlTx0 hlTx 4
        _ = 16 * u ^ 4 := by ring
        _ ≤ 16 * (1 + u) ^ 4 := by
            have := pow_le_pow_left₀ hu0.le (by linarith : u ≤ 1 + u) 4
            linarith
    calc Cd * (1 + Real.log (T * x / (D₀ * x))) * Real.log (T * x) ^ 4
        ≤ Cd * (1 + u) * (16 * (1 + u) ^ 4) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCd0) hl4 (by positivity)
            (by positivity)
      _ = 16 * Cd * (1 + u) ^ 5 := by ring
  -- assemble
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hB4' : 24 * (1 + u) ^ 2 * x * ∑ d ∈ D, ∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q₁ : ℕ =>
      E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)), Gs q₁ ≤
      (D.card : ℝ) * x * (384 * Cd * ((1 + u) ^ 7 * L * (1 / 2 : ℝ) ^ g)) := by
    have h0 : (0 : ℝ) ≤ 24 * (1 + u) ^ 2 * x := by positivity
    have hhalf : (0 : ℝ) < (1 / 2 : ℝ) ^ g := Real.rpow_pos_of_pos (by norm_num) _
    calc 24 * (1 + u) ^ 2 * x * ∑ d ∈ D, ∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q₁ : ℕ =>
          E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)), Gs q₁
        ≤ 24 * (1 + u) ^ 2 * x * (L * (D.card : ℝ) * (1 / 2 : ℝ) ^ g * (16 * Cd * (1 + u) ^ 5)) := by
          refine mul_le_mul_of_nonneg_left (hB4.trans ?_) h0
          exact mul_le_mul_of_nonneg_left hvs (by positivity)
      _ = (D.card : ℝ) * x * (384 * Cd * ((1 + u) ^ 7 * L * (1 / 2 : ℝ) ^ g)) := by ring
  -- the final comparison
  set t1 := (1 + u) ^ 6 / L
  set t2 := (1 + u) ^ 2 * Real.exp (-(c * Real.sqrt (u - 1)))
  set t3 := (1 + u) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * u)) / x ^ ((1 : ℝ) / 4)
  set t4 := (1 + u) ^ 7 * L * (1 / 2 : ℝ) ^ g
  set t5 := u * Q / Real.sqrt x
  have ht1 : 0 ≤ t1 := by positivity
  have ht2 : 0 ≤ t2 := by positivity
  have ht3 : 0 ≤ t3 := by positivity
  have ht4 : 0 ≤ t4 := by have : (0 : ℝ) < (1 / 2 : ℝ) ^ g := Real.rpow_pos_of_pos (by norm_num) _; positivity
  have ht5 : 0 ≤ t5 := by positivity
  have hDx : 0 ≤ (D.card : ℝ) * x := by positivity
  have eΨ : x * ((24 * C₅' + 384 * C₄') * (1 + u) ^ 6 / L +
          24 * (1 + u) ^ 2 * Real.exp (-(c * Real.sqrt (u - 1))) +
          144 * (1 + u) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * u)) / x ^ ((1 : ℝ) / 4) +
          6 * (u * Q / Real.sqrt x)) =
      x * ((24 * C₅' + 384 * C₄') * t1 + 24 * t2 + 144 * t3 + 6 * t5) := by ring
  rw [eΨ] at hsum
  have hK : (D.card : ℝ) * x * ((24 * C₅' + 384 * C₄') * t1 + 24 * t2 + 144 * t3 + 6 * t5 + 384 * Cd * t4) ≤
      (24 * C₅' + 384 * C₄' + 384 * Cd + 174) * (D.card : ℝ) * x * (t1 + t2 + t3 + t4 + t5) := by
    have hcoef : (24 * C₅' + 384 * C₄') * t1 + 24 * t2 + 144 * t3 + 6 * t5 + 384 * Cd * t4 ≤
        (24 * C₅' + 384 * C₄' + 384 * Cd + 174) * (t1 + t2 + t3 + t4 + t5) := by
      have k1 : (24 * C₅' + 384 * C₄') * t1 ≤ (24 * C₅' + 384 * C₄' + 384 * Cd + 174) * t1 :=
        mul_le_mul_of_nonneg_right (by linarith) ht1
      have k2 : 24 * t2 ≤ (24 * C₅' + 384 * C₄' + 384 * Cd + 174) * t2 :=
        mul_le_mul_of_nonneg_right (by linarith) ht2
      have k3 : 144 * t3 ≤ (24 * C₅' + 384 * C₄' + 384 * Cd + 174) * t3 :=
        mul_le_mul_of_nonneg_right (by linarith) ht3
      have k4 : 384 * Cd * t4 ≤ (24 * C₅' + 384 * C₄' + 384 * Cd + 174) * t4 :=
        mul_le_mul_of_nonneg_right (by linarith) ht4
      have k5 : 6 * t5 ≤ (24 * C₅' + 384 * C₄' + 384 * Cd + 174) * t5 :=
        mul_le_mul_of_nonneg_right (by linarith) ht5
      linarith only [k1, k2, k3, k4, k5]
    have := mul_le_mul_of_nonneg_left hcoef hDx
    linarith only [this]
  calc _ ≤ (D.card : ℝ) * (x * ((24 * C₅' + 384 * C₄') * t1 + 24 * t2 + 144 * t3 + 6 * t5)) +
        24 * (1 + u) ^ 2 * x * ∑ d ∈ D, ∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q₁ : ℕ =>
          E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)), Gs q₁ := hsum
    _ ≤ (D.card : ℝ) * x * ((24 * C₅' + 384 * C₄') * t1 + 24 * t2 + 144 * t3 + 6 * t5 + 384 * Cd * t4) := by
        linarith only [hB4']
    _ ≤ _ := hK
