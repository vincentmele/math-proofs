/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244g_count`, Prove2Me theorem 7c112bc5-958a-5a6c-9573-5eb3c6c1c899
  https://prove2.me/theorems/7c112bc5-958a-5a6c-9573-5eb3c6c1c899
Submission 006bc82e-4e94-4bdd-a2f4-831f430ef1f0 by vincentmele,
  submitted 2026-12-27 13:55 UTC, accepted 2026-12-27 13:59 UTC.
Statement by vincentmele, published 2026-12-27 13:01 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:59 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244g_count`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_two_scales_count

open GP2aLowerHalf

/-- `C(n, m) ≥ (n/(2m))^m` for `1 ≤ m` and `2m ≤ n`. -/
private lemma choose_ge (n m : ℕ) (hm : 1 ≤ m) (hn : 2 * m ≤ n) :
    ((n : ℝ) / (2 * m)) ^ m ≤ (n.choose m : ℝ) := by
  have h1 := Nat.pow_le_choose (α := ℝ) m n
  have hfac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsub : (n : ℝ) / 2 ≤ ((n + 1 - m : ℕ) : ℝ) := by
    have h' : m ≤ n + 1 := by omega
    rw [Nat.cast_sub h']
    push_cast
    have : (2 * m : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hfpos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  calc ((n : ℝ) / (2 * m)) ^ m = ((n : ℝ) / 2) ^ m / (m : ℝ) ^ m := by
        rw [div_mul_eq_div_div, div_pow]
    _ ≤ ((n + 1 - m : ℕ) : ℝ) ^ m / (m.factorial : ℝ) := by
        rw [div_le_div_iff₀ (pow_pos hm0 m) hfpos]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hsub m) hfac hfpos.le (by positivity)
    _ ≤ n.choose m := h1

/-- Proposition 8.2 as a lower bound for `C♭_{m₁+R}(x; β)`: with the passengers at most `Y₁`, `Y₁^{m₁} Y^R ≤ x`,
`κ ≤ K`, `log D ≤ W ≤ β log x`, the count is at least `(n₁/(2m₁))^{m₁} / (10 e^W (K+1) √R)`. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244g_count (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ (Y η : ℝ) (P : Finset ℕ) (M R : ℕ), CtrlHyp C₁ X₀ Y η P M R →
      ∀ (P₁ : Finset ℕ) (m₁ : ℕ), (∀ p ∈ P₁, p.Prime ∧ Y < p ∧ (p - 1) ∣ M ∧ ¬ p ∣ M) →
        1 ≤ m₁ → 2 * m₁ ≤ P₁.card →
        ∀ x β Y₁ K W : ℝ, (∀ p ∈ P₁, (p : ℝ) ≤ Y₁) → Y₁ ^ m₁ * Y ^ R ≤ x →
          (ctrlKappa Y η P.card : ℝ) ≤ K → Real.log (ctrlD Y η P.card M) ≤ W → W ≤ β * Real.log x →
          Real.exp (m₁ * Real.log (P₁.card / (2 * m₁)) -
              (Real.log 10 + W + Real.log (K + 1) + Real.log R / 2)) ≤
            carmichaelCountFlat (m₁ + R) x β := by
  obtain ⟨C₁, X₀, hC₁, h⟩ := two_scales_count hGRH
  refine ⟨C₁, X₀, hC₁, ?_⟩
  intro Y η P M R hc P₁ m₁ hP₁ hm₁ hm₁' x β Y₁ K W hY₁ hx hκK hDW hWx
  obtain ⟨S, L', hL1, hLD, hcard, hS⟩ := h Y η P M R hc P₁ m₁ hP₁ hm₁ (by omega)
  obtain ⟨⟨hYX, hη0, hη14, -, -, hM1, -⟩, -, -, ⟨hR2κ, hRn', -, -⟩, -⟩ := hc
  have hY16 : (16 : ℝ) ≤ Y := le_trans (le_max_right _ _) hYX
  have hY0 : 0 < Y := by linarith
  have hP₁ne : P₁.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨p₀, hp₀⟩ := hP₁ne
  have hY₁0 : 0 < Y₁ := lt_of_lt_of_le (by exact_mod_cast (hP₁ p₀ hp₀).1.pos) (hY₁ p₀ hp₀)
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hDpos : 0 < ctrlD Y η P.card M := by
    unfold ctrlD
    exact mul_pos (by linarith) (pow_pos hY0 _)
  have hDe : ctrlD Y η P.card M ≤ Real.exp W := by
    rw [← Real.exp_log hDpos]
    exact Real.exp_le_exp.2 hDW
  have hDx : ctrlD Y η P.card M ≤ x ^ β := by
    rw [Real.rpow_def_of_pos hx0]
    refine le_trans hDe (Real.exp_le_exp.2 ?_)
    linarith [mul_comm β (Real.log x)]
  -- the integers of `S` are counted by `C♭_{m₁+R}(x; β)`
  have hsub : (↑S : Set ℕ) ⊆ {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = m₁ + R ∧
      (n : ℝ) ≤ x ∧ (carmLambda n : ℝ) ≤ x ^ β} := by
    intro n hn
    obtain ⟨hA, hω, -, -, hn_le, hldvd⟩ := hS n hn
    refine ⟨hA, hω, ?_, ?_⟩
    · obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup P₁ ⟨p₀, hp₀⟩ id
      have hsup : ((P₁.sup id : ℕ) : ℝ) ≤ Y₁ := by rw [hqe]; exact hY₁ q hq
      calc (n : ℝ) ≤ ((P₁.sup id : ℕ) : ℝ) ^ m₁ * Y ^ R := hn_le
        _ ≤ Y₁ ^ m₁ * Y ^ R :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsup m₁) (by positivity)
        _ ≤ x := hx
    · have h1 : carmLambda n ≤ L' := Nat.le_of_dvd hL1 hldvd
      have h2 : (carmLambda n : ℝ) ≤ L' := by exact_mod_cast h1
      linarith
  have hfin : Set.Finite {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = m₁ + R ∧
      (n : ℝ) ≤ x ∧ (carmLambda n : ℝ) ≤ x ^ β} :=
    (Set.finite_Iic ⌊x⌋₊).subset fun n hn => Set.mem_Iic.2 (Nat.le_floor hn.2.2.1)
  have hScard : (S.card : ℝ) ≤ carmichaelCountFlat (m₁ + R) x β := by
    unfold carmichaelCountFlat
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  -- `κ ≥ 1`, `R > 0`, `n' ≥ R`, so `ctrlBound ≥ 1/(10D(κ+1)√R)`
  have hκ1 : 1 ≤ ctrlKappa Y η P.card := by
    unfold ctrlKappa
    rw [Nat.one_le_ceil_iff]
    have : (1 : ℝ) < 300 * max (ctrlK Y η P.card) 1 := by
      nlinarith [le_max_right (ctrlK Y η P.card) 1]
    have := Real.log_pos this
    linarith
  have hRpos : 0 < R := by omega
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hRpos
  have hn'0 : (0 : ℝ) ≤ ctrlNPrime Y η P.card M := Nat.cast_nonneg _
  have hn'R : (R : ℝ) ≤ ctrlNPrime Y η P.card M := by nlinarith
  have hpow1 : 1 ≤ ((ctrlNPrime Y η P.card M : ℝ) / R) ^ (R - ctrlKappa Y η P.card) :=
    one_le_pow₀ (by rw [le_div_iff₀ hR0]; linarith)
  have hκ0 : (0 : ℝ) ≤ ctrlKappa Y η P.card := Nat.cast_nonneg _
  have hden0 : 0 < 10 * ctrlD Y η P.card M * ((ctrlKappa Y η P.card : ℝ) + 1) * Real.sqrt R :=
    mul_pos (mul_pos (mul_pos (by norm_num) hDpos) (by linarith)) (Real.sqrt_pos.2 hR0)
  have hB : 1 / (10 * ctrlD Y η P.card M * ((ctrlKappa Y η P.card : ℝ) + 1) * Real.sqrt R) ≤
      ctrlBound Y η P.card M R := by
    unfold ctrlBound
    exact div_le_div_of_nonneg_right hpow1 hden0.le
  have hK1 : 0 < K + 1 := by
    have : (1 : ℝ) ≤ ctrlKappa Y η P.card := by exact_mod_cast hκ1
    linarith
  have hden : 10 * ctrlD Y η P.card M * ((ctrlKappa Y η P.card : ℝ) + 1) * Real.sqrt R ≤
      Real.exp (Real.log 10 + W + Real.log (K + 1) + Real.log R / 2) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hK1]
    have hsq : Real.exp (Real.log R / 2) = Real.sqrt R := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hR0]
      ring_nf
    rw [hsq]
    have hs0 : 0 ≤ Real.sqrt R := Real.sqrt_nonneg _
    have h1 : 10 * ctrlD Y η P.card M ≤ 10 * Real.exp W := by linarith
    have h2 : 10 * ctrlD Y η P.card M * ((ctrlKappa Y η P.card : ℝ) + 1) ≤ 10 * Real.exp W * (K + 1) :=
      mul_le_mul h1 (by linarith) (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right h2 hs0
  have hm0 : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
  have hn0 : (0 : ℝ) < (P₁.card : ℝ) / (2 * m₁) := by
    have : (0 : ℝ) < P₁.card := by exact_mod_cast (show 0 < P₁.card by omega)
    positivity
  calc Real.exp (m₁ * Real.log (P₁.card / (2 * m₁)) - (Real.log 10 + W + Real.log (K + 1) + Real.log R / 2))
      = ((P₁.card : ℝ) / (2 * m₁)) ^ m₁ /
          Real.exp (Real.log 10 + W + Real.log (K + 1) + Real.log R / 2) := by
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hn0]
    _ ≤ (P₁.card.choose m₁ : ℝ) *
          (1 / (10 * ctrlD Y η P.card M * ((ctrlKappa Y η P.card : ℝ) + 1) * Real.sqrt R)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul (choose_ge _ _ hm₁ hm₁') (one_div_le_one_div_of_le hden0 hden)
          (by positivity) (Nat.cast_nonneg _)
    _ ≤ (P₁.card.choose m₁ : ℝ) * ctrlBound Y η P.card M R :=
        mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
    _ ≤ S.card := hcard
    _ ≤ carmichaelCountFlat (m₁ + R) x β := hScard
