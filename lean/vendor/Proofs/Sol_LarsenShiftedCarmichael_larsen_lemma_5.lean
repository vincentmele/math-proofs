/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.larsen_lemma_5`, Prove2Me theorem 8311ef80-59b5-5189-baed-64363111c386
  https://prove2.me/theorems/8311ef80-59b5-5189-baed-64363111c386
Submission 2c23d23c-f25b-4e54-996f-639226d89aad by vincentmele,
  submitted 2026-12-28 01:49 UTC, accepted 2026-12-28 01:52 UTC.
Statement by vincentmele, published 2026-12-26 21:54 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:52 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_5`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_ArtinPrimitiveRoots_psi_small_conductor_bound
import Theorems.Thm_ArtinPrimitiveRoots_psi_prime_number_theorem

open LarsenShiftedCarmichael

namespace Lemma5Aux

open Real Finset Filter

private lemma Icc_eq_Ioc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext n; simp only [mem_Icc, mem_Ioc]; omega

/-- Trivial bound: `‖ψ(X, χ)‖ ≤ ψ(X)`. -/
private lemma norm_psiChar_le {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) :
    ‖psiChar χ X‖ ≤ Chebyshev.psi X := by
  unfold psiChar Chebyshev.psi
  rw [Icc_eq_Ioc]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  have h1 : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have h2 : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg
  rw [h2]
  calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod q)‖
      ≤ ArithmeticFunction.vonMangoldt n * 1 :=
        mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := mul_one _

private lemma psiChar_eq_artin {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) :
    psiChar χ X = ArtinPrimitiveRoots.psiChar χ ⌊X⌋₊ := by
  unfold psiChar ArtinPrimitiveRoots.psiChar
  rw [Icc_eq_Ioc]

private lemma norm_ite_le (P : Prop) [Decidable P] (X : ℝ) (hX : 0 ≤ X) :
    ‖(if P then (X : ℂ) else 0)‖ ≤ X := by
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX]
  · simpa using hX


private lemma norm_psiPrime_le {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) (hX : 0 ≤ X) :
    ‖psiPrime χ X‖ ≤ Chebyshev.psi X + X := by
  unfold psiPrime
  split_ifs
  · calc ‖psiChar χ X - (X : ℂ)‖ ≤ ‖psiChar χ X‖ + ‖(X : ℂ)‖ := norm_sub_le _ _
      _ ≤ Chebyshev.psi X + X := by
        gcongr
        · exact norm_psiChar_le χ X
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX]
  · rw [sub_zero]
    exact (norm_psiChar_le χ X).trans (by linarith)

/-- The key estimate: for all `q ≤ (log x)^A`, primitive `χ` mod `q` and `0 ≤ X' ≤ x`,
`‖ψ'(X', χ)‖ ≤ C₁ x / (log x)^A'`. -/
private lemma key (A A' : ℝ) (hA : 0 < A) (hA' : 0 < A') :
    ∃ C₁ x₁ : ℝ, 0 ≤ C₁ ∧ 16 ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ X' : ℝ, 0 ≤ X' → X' ≤ x → ‖psiPrime χ X'‖ ≤ C₁ * x / Real.log x ^ A' := by
  obtain ⟨C₂, h₂⟩ := ArtinPrimitiveRoots.psi_small_conductor_bound A' (A + 1) hA' (by linarith)
  obtain ⟨C₃, h₃⟩ := ArtinPrimitiveRoots.psi_prime_number_theorem A' hA'
  have hlit := (isLittleO_log_rpow_rpow_atTop A' (s := 1 / 2) (by norm_num)).bound one_pos
  have hev : ∀ᶠ x : ℝ in atTop, 16 ≤ x ∧ 4 * Real.log 2 ≤ Real.log x ∧
      4 * 4 ^ A ≤ Real.log x ∧ ‖Real.log x ^ A'‖ ≤ 1 * ‖x ^ (1 / 2 : ℝ)‖ := by
    filter_upwards [eventually_ge_atTop (16 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (4 * Real.log 2),
      Real.tendsto_log_atTop.eventually_ge_atTop (4 * 4 ^ A), hlit] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨(Real.log 4 + 4 + 1) + (|C₂| + |C₃|) * 4 ^ A' + 1, max x₁ 16, ?_, le_max_right _ _, ?_⟩
  · have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  intro x hx q hq hqA χ hχ X' hX0 hXx
  obtain ⟨hx16, hlog2, h4A, hsqrt⟩ := hx₁ x (le_trans (le_max_left _ _) hx)
  have hx16 : (16 : ℝ) ≤ x := by simpa using hx16
  have hxpos : 0 < x := by linarith
  set L := Real.log x with hL
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hs2 : (2 : ℝ) ≤ Real.sqrt x := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs4 : (4 : ℝ) ≤ Real.sqrt x := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx16
  have hLA : L ^ A' ≤ Real.sqrt x := by
    have : ‖L ^ A'‖ ≤ 1 * ‖x ^ (1 / 2 : ℝ)‖ := hsqrt
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _), one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _), ← Real.sqrt_eq_rpow] at this
    exact this
  have hLApos : 0 < L ^ A' := Real.rpow_pos_of_pos hLpos _
  set R := x / L ^ A' with hR
  have hsR : Real.sqrt x ≤ R := by
    rw [hR, le_div_iff₀ hLApos]
    calc Real.sqrt x * L ^ A' ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_left hLA (Real.sqrt_nonneg _)
      _ = x := Real.mul_self_sqrt hxpos.le
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hgoal : ((Real.log 4 + 4 + 1) + (|C₂| + |C₃|) * 4 ^ A' + 1) * x / L ^ A' = ((Real.log 4 + 4 + 1) + (|C₂| + |C₃|) * 4 ^ A' + 1) * R := by rw [hR]; ring
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hKle : ∀ K : ℝ, K ≤ ((Real.log 4 + 4 + 1) + (|C₂| + |C₃|) * 4 ^ A' + 1) → K * R ≤ ((Real.log 4 + 4 + 1) + (|C₂| + |C₃|) * 4 ^ A' + 1) * R := fun K hK =>
    mul_le_mul_of_nonneg_right hK (by linarith)
  have hC2 : 0 ≤ |C₂| * 4 ^ A' := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  have hC3 : 0 ≤ |C₃| * 4 ^ A' := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  rw [hgoal]
  by_cases hsmall : X' ≤ Real.sqrt x
  · have hpsi : Chebyshev.psi X' ≤ (Real.log 4 + 4) * X' := Chebyshev.psi_le_const_mul_self hX0
    have h1 := norm_psiPrime_le χ X' hX0
    have h3 : X' ≤ R := hsmall.trans hsR
    have : ‖psiPrime χ X'‖ ≤ (Real.log 4 + 4 + 1) * R := by nlinarith
    refine this.trans (hKle _ ?_)
    nlinarith
  · rw [not_le] at hsmall
    set N : ℕ := ⌊X'⌋₊ with hN
    have hN1 : (N : ℝ) ≤ X' := Nat.floor_le hX0
    have hN2 : X' < N + 1 := Nat.lt_floor_add_one X'
    have hNs : Real.sqrt x / 2 ≤ N := by linarith
    have hN2' : (2 : ℝ) ≤ N := by linarith
    have hN2n : 2 ≤ N := by exact_mod_cast hN2'
    have hNx : (N : ℝ) ≤ x := hN1.trans hXx
    have hNpos : (0 : ℝ) < N := by linarith
    have hlogN : L / 4 ≤ Real.log N := by
      have h1 : Real.log (Real.sqrt x / 2) ≤ Real.log N :=
        Real.log_le_log (by positivity) hNs
      rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hxpos.le] at h1
      linarith
    have hLN : 0 < Real.log N := by linarith
    have hpow : Real.log N ^ (-A') ≤ 4 ^ A' / L ^ A' := by
      have h1 : Real.log N ^ (-A') ≤ (L / 4) ^ (-A') :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlogN (by linarith)
      refine h1.trans (le_of_eq ?_)
      rw [Real.rpow_neg (by positivity), Real.div_rpow hLpos.le (by norm_num), inv_div]
    have hNb : (N : ℝ) * Real.log N ^ (-A') ≤ 4 ^ A' * R := by
      have := mul_le_mul hNx hpow (Real.rpow_nonneg hLN.le _) hxpos.le
      calc (N : ℝ) * Real.log N ^ (-A') ≤ x * (4 ^ A' / L ^ A') := this
        _ = 4 ^ A' * R := by rw [hR]; ring
    have hcb : ∀ c : ℝ, c * ((N : ℝ) * Real.log N ^ (-A')) ≤ |c| * 4 ^ A' * R := by
      intro c
      calc c * ((N : ℝ) * Real.log N ^ (-A')) ≤ |c| * ((N : ℝ) * Real.log N ^ (-A')) :=
            mul_le_mul_of_nonneg_right (le_abs_self c)
              (mul_nonneg hNpos.le (Real.rpow_nonneg hLN.le _))
        _ ≤ |c| * (4 ^ A' * R) := mul_le_mul_of_nonneg_left hNb (abs_nonneg c)
        _ = |c| * 4 ^ A' * R := by ring
    by_cases hq1 : q = 1
    · subst hq1
      have hχ1 : χ = 1 := DirichletCharacter.level_one χ
      have hps : psiPrime χ X' =
          (((∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n : ℝ) - X' : ℝ) : ℂ) := by
        unfold psiPrime psiChar
        rw [if_pos hχ1, Icc_eq_Ioc]
        push_cast
        refine congrArg (· - (X' : ℂ)) (Finset.sum_congr rfl fun n _ => ?_)
        have : ((n : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
        rw [this, map_one, mul_one]
      have h3 := h₃ N hN2n
      have habs : |(∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n : ℝ) - X'| ≤
          |C₃| * 4 ^ A' * R + 1 := by
        have e : (∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n : ℝ) - X' =
            ((∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n : ℝ) - N) - (X' - N) := by ring
        rw [e]
        refine (abs_sub _ _).trans ?_
        have := hcb C₃
        have h4 : |X' - N| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
        linarith [le_trans h3 this]
      rw [hps, Complex.norm_real, Real.norm_eq_abs]
      refine habs.trans ?_
      have : |C₃| * 4 ^ A' * R + 1 ≤ (|C₃| * 4 ^ A' + 1) * R := by nlinarith
      refine this.trans (hKle _ ?_)
      nlinarith
    · have hq2 : 2 ≤ q := by omega
      have : NeZero q := ⟨by omega⟩
      have hχne : χ ≠ 1 := by
        intro h
        have h' := hχ
        rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at h'
        omega
      have hps : psiPrime χ X' = psiChar χ X' := by
        unfold psiPrime; rw [if_neg hχne, sub_zero]
      have hqlog : (q : ℝ) ≤ Real.log N ^ (A + 1) := by
        calc (q : ℝ) ≤ L ^ A := hqA
          _ ≤ (4 * Real.log N) ^ A := Real.rpow_le_rpow hLpos.le (by linarith) hA.le
          _ = 4 ^ A * Real.log N ^ A := Real.mul_rpow (by norm_num) hLN.le
          _ ≤ Real.log N * Real.log N ^ A := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLN.le _)
              linarith
          _ = Real.log N ^ (A + 1) := by rw [Real.rpow_add hLN, Real.rpow_one]; ring
      have h2' := h₂ N hN2n q hq hqlog χ hχne
      rw [hps, psiChar_eq_artin]
      refine h2'.trans ?_
      refine (hcb C₂).trans (hKle _ ?_)
      nlinarith

end Lemma5Aux

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_5 (A : ℝ) (hA : 0 < A) :
    ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      vaughanSum (Real.log x ^ A) 0 x 0 (fun _ => 1) ≤ C * x / Real.log x ^ A := by
  classical
  obtain ⟨C₁, x₁, hC₁, hx₁, hkey⟩ := Lemma5Aux.key A (3 * A) hA (by linarith)
  refine ⟨C₁, x₁, fun x hx => ?_⟩
  have hx16 : (16 : ℝ) ≤ x := hx₁.trans hx
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  unfold vaughanSum
  set L := Real.log x with hL
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hLpos _
  have hL3 : 0 < L ^ (3 * A) := Real.rpow_pos_of_pos hLpos _
  set M := C₁ * x / L ^ (3 * A) with hM
  have hM0 : 0 ≤ M := by positivity
  set K := ⌊L ^ A⌋₊ with hK
  have hKle : (K : ℝ) ≤ L ^ A := Nat.floor_le hLA.le
  have hne : Nonempty (Set.Icc (0 : ℝ) x) := ⟨⟨0, Set.mem_Icc.2 ⟨le_rfl, hxpos.le⟩⟩⟩
  have hterm : ∀ q ∈ (Finset.Icc 1 K).filter (fun q => ¬ 0 ∣ q),
      ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ⨆ X' : Set.Icc (0 : ℝ) x, (fun _ => (1 : ℝ)) X' * ‖psiPrime χ X'‖ ≤ q * M := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨hq1, hqK⟩, -⟩ := hq
    have hqL : (q : ℝ) ≤ L ^ A := (Nat.cast_le.2 hqK).trans hKle
    have : NeZero q := ⟨by omega⟩
    have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.2 (Nat.totient_pos.2 (by omega))
    have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ.IsPrimitive)).card ≤ Nat.totient q := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q).le
    have hinner : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ.IsPrimitive), ⨆ X' : Set.Icc (0 : ℝ) x, (fun _ => (1 : ℝ)) X' * ‖psiPrime χ X'‖
        ≤ (Nat.totient q : ℝ) * M := by
      calc _ ≤ ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive)).card • M := by
            refine Finset.sum_le_card_nsmul _ _ _ (fun χ hχ => ?_)
            refine ciSup_le fun X' => ?_
            simp only [one_mul]
            exact hkey x hx q hq1 hqL χ (Finset.mem_filter.1 hχ).2 X' X'.2.1 X'.2.2
        _ = (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              (fun χ => χ.IsPrimitive)).card : ℝ) * M := nsmul_eq_mul _ _
        _ ≤ (Nat.totient q : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) hM0
    calc _ ≤ ((q : ℝ) / (Nat.totient q : ℝ)) * ((Nat.totient q : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = q * M := by field_simp
  have hsum : ∑ q ∈ (Finset.Icc 1 K).filter (fun q => ¬ 0 ∣ q), (q : ℝ) * M ≤ (K : ℝ) * ((K : ℝ) * M) := by
    calc ∑ q ∈ (Finset.Icc 1 K).filter (fun q => ¬ 0 ∣ q), (q : ℝ) * M
        ≤ ∑ q ∈ (Finset.Icc 1 K).filter (fun q => ¬ 0 ∣ q), (K : ℝ) * M := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hq
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hq.1.2) hM0
      _ = (((Finset.Icc 1 K).filter (fun q => ¬ 0 ∣ q)).card : ℝ) * ((K : ℝ) * M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * ((K : ℝ) * M) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : ((Finset.Icc 1 K).filter (fun q => ¬ 0 ∣ q)).card ≤ K := by
            refine (Finset.card_filter_le _ _).trans ?_
            simp
          exact_mod_cast this
  have hfin : (K : ℝ) * ((K : ℝ) * M) ≤ C₁ * x / L ^ A := by
    have hKK : (K : ℝ) * ((K : ℝ) * M) ≤ L ^ A * (L ^ A * M) := by
      have h0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      calc (K : ℝ) * ((K : ℝ) * M) ≤ L ^ A * ((K : ℝ) * M) :=
            mul_le_mul_of_nonneg_right hKle (by positivity)
        _ ≤ L ^ A * (L ^ A * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKle hM0) hLA.le
    refine hKK.trans (le_of_eq ?_)
    have h3 : L ^ (3 * A) = L ^ A * L ^ A * L ^ A := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
    rw [hM, h3]
    field_simp
  exact (Finset.sum_le_sum hterm).trans (hsum.trans hfin)
