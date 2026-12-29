/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.t12_prime_char_interval`, Prove2Me theorem a641835e-994e-5a21-a0bb-d02ccf3e4d4f
  https://prove2.me/theorems/a641835e-994e-5a21-a0bb-d02ccf3e4d4f
Submission c995289e-7927-4ef7-a65b-d5c9adc1bca7 by vincentmele,
  submitted 2026-12-23 05:08 UTC, accepted 2026-12-23 05:09 UTC.
Statement by vincentmele, published 2026-12-23 04:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:09 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_t12_prime_char_interval`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_NearCubicPrimality_uniform_character_prime_count
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



/-- `NearCubicPrimality.uniform_character_prime_count` (3faa251d, Proved, public), with `GRHStatement`
in place of the identical `DirichletGRH`. -/
private def UCPCStatement : Prop :=
  ABCarmichael.GRHStatement →
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (x : ℝ), 4 ≤ x →
      ‖(∑ r ∈ (Finset.range (⌊x⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ x/2 < (r:ℝ) ∧ (r:ℝ) ≤ x),
            χ (r : ZMod M)) -
          (if χ = 1 then ((∫ v in x/2..x, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt x * Real.log ((M:ℝ)*x)

private lemma t12_norm_sum_chi_le (M : ℕ) (χ : DirichletCharacter ℂ M) (S : Finset ℕ) :
    ‖∑ r ∈ S, χ (r : ZMod M)‖ ≤ S.card := by
  calc ‖∑ r ∈ S, χ (r : ZMod M)‖ ≤ ∑ r ∈ S, ‖χ (r : ZMod M)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ S, (1:ℝ) := Finset.sum_le_sum (fun r _ => DirichletCharacter.norm_le_one χ _)
    _ = S.card := by simp

private lemma t12_block_split (M : ℕ) (χ : DirichletCharacter ℂ M) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod M)
      = ∑ p ∈ (Finset.range (⌊a⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod M)
        + ∑ r ∈ (Finset.range (⌊b⌋₊+1)).filter
            (fun r : ℕ => Nat.Prime r ∧ a < (r:ℝ) ∧ (r:ℝ) ≤ b), χ (r : ZMod M) := by
  have hb : 0 ≤ b := ha.trans hab
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (⌊b⌋₊ + 1)).filter Nat.Prime)
    (fun r : ℕ => (r:ℝ) ≤ a)]
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have := (Nat.le_floor_iff ha).2 h3
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      have : (r:ℝ) ≤ a := (Nat.le_floor_iff ha).1 (by omega)
      exact ⟨⟨by omega, h2⟩, this⟩
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, not_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3, (Nat.le_floor_iff hb).1 (by omega)⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2⟩, h3⟩

private lemma t12_part2_block (hU : UCPCStatement) (hGRH : ABCarmichael.GRHStatement) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 →
    ∀ y : ℝ, 4 ≤ y →
    ‖∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod M)‖ ≤
      ‖∑ p ∈ (Finset.range (⌊y/2⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod M)‖ +
      C1 * Real.sqrt y * Real.log ((M:ℝ) * y) := by
  obtain ⟨C1, hC1, h⟩ := hU hGRH
  refine ⟨C1, hC1, ?_⟩
  intro M _ χ hχ y hy
  rw [t12_block_split M χ (y/2) y (by linarith) (by linarith)]
  have := h M χ y hy
  simp only [hχ, if_false, sub_zero] at this
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

private lemma t12_part2_main (hU : UCPCStatement) (hGRH : ABCarmichael.GRHStatement) :
    ∃ K : ℝ, ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 →
    ∀ y : ℝ, 2 ≤ y →
    ‖∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod M)‖ ≤
      K * Real.sqrt y * Real.log ((M:ℝ) * y) := by
  obtain ⟨C1, hC1, hb⟩ := t12_part2_block hU hGRH
  refine ⟨max 3 (4 * C1), ?_⟩
  intro M _ χ hχ
  have hM : (1:ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have key : ∀ n : ℕ, ∀ y : ℝ, 2 ≤ y → y < 4 * 2 ^ n →
      ‖∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod M)‖ ≤
        max 3 (4 * C1) * Real.sqrt y * Real.log ((M:ℝ) * y) := by
    intro n
    induction n with
    | zero =>
      intro y hy2 hy4
      have hy4' : y < 4 := by simpa using hy4
      have hfl : ⌊y⌋₊ ≤ 3 := by
        have : ⌊y⌋₊ < 4 := (Nat.floor_lt (by linarith)).2 (by exact_mod_cast hy4')
        omega
      have hsub : (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime ⊆ ({2, 3} : Finset ℕ) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        have hr2 := hr.2.two_le
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hcard : ((Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime).card ≤ 2 :=
        (Finset.card_le_card hsub).trans (by decide)
      have h1 := t12_norm_sum_chi_le M χ ((Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime)
      have h2 : (((Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime).card : ℝ) ≤ 2 := by exact_mod_cast hcard
      have hsq : 1 ≤ Real.sqrt y := by
        rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
      have hlog : (2:ℝ) / 3 ≤ Real.log ((M:ℝ) * y) := by
        have : Real.log 2 ≤ Real.log ((M:ℝ) * y) :=
          Real.log_le_log (by norm_num) (by nlinarith)
        have := Real.log_two_gt_d9
        linarith
      have h3 : (3:ℝ) ≤ max 3 (4 * C1) := le_max_left _ _
      have : (2:ℝ) ≤ max 3 (4 * C1) * Real.sqrt y * Real.log ((M:ℝ) * y) := by
        have h4 : 0 ≤ Real.log ((M:ℝ) * y) := by linarith
        calc (2:ℝ) = 3 * 1 * (2/3) := by norm_num
          _ ≤ max 3 (4 * C1) * Real.sqrt y * Real.log ((M:ℝ) * y) := by
            apply mul_le_mul (mul_le_mul h3 hsq (by norm_num) (by linarith)) hlog (by norm_num)
              (by positivity)
      linarith
    | succ n ih =>
      intro y hy2 hy4
      by_cases hy : y < 4 * 2 ^ n
      · exact ih y hy2 hy
      · push_neg at hy
        have h4 : 4 ≤ y := by
          have : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
          linarith
        have hy2' : 2 ≤ y / 2 := by linarith
        have hy4' : y / 2 < 4 * 2 ^ n := by
          rw [pow_succ] at hy4; linarith
        have h1 := hb M χ hχ y h4
        have h2 := ih (y/2) hy2' hy4'
        set K := max 3 (4 * C1) with hK
        have hK4 : 4 * C1 ≤ K := le_max_right _ _
        have hK0 : 0 ≤ K := by linarith [le_max_left (3:ℝ) (4 * C1)]
        have hsq : Real.sqrt (y/2) ≤ 3/4 * Real.sqrt y := by
          rw [show y / 2 = (1/2) * y by ring, Real.sqrt_mul (by norm_num)]
          have : Real.sqrt (1/2) ≤ 3/4 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
        have hL0 : 0 ≤ Real.log ((M:ℝ) * (y/2)) := Real.log_nonneg (by nlinarith)
        have hLm : Real.log ((M:ℝ) * (y/2)) ≤ Real.log ((M:ℝ) * y) :=
          Real.log_le_log (by positivity) (by nlinarith)
        have hs0 := Real.sqrt_nonneg y
        have h3 : K * Real.sqrt (y/2) * Real.log ((M:ℝ) * (y/2)) ≤
            K * (3/4 * Real.sqrt y) * Real.log ((M:ℝ) * y) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsq hK0) hLm hL0 (by positivity)
        have hLy : 0 ≤ Real.log ((M:ℝ) * y) := by linarith
        have h5 : C1 * Real.sqrt y * Real.log ((M:ℝ) * y) ≤ K / 4 * Real.sqrt y * Real.log ((M:ℝ) * y) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hs0) hLy
        nlinarith [h1, h2, h3, h5]
  intro y hy
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (y / 4) (by norm_num : (1:ℝ) < 2)
  exact key n y hy (by linarith)

private theorem t12_prime_char_interval (hU : UCPCStatement) (hGRH : ABCarmichael.GRHStatement) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 →
      ∀ a b : ℝ, 2 ≤ a → a ≤ b →
        ‖∑ r ∈ (Finset.range (⌊b⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ a < (r:ℝ) ∧ (r:ℝ) ≤ b),
            χ (r : ZMod M)‖ ≤ K * Real.sqrt b * Real.log ((M:ℝ) * b) := by
  obtain ⟨K0, hK0⟩ := t12_part2_main hU hGRH
  set K1 : ℝ := max K0 1 with hK1
  have hK1pos : 0 < K1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨2 * K1, by positivity, ?_⟩
  intro M _ χ hχ a b ha hab
  have hM : (1:ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have hsplit := t12_block_split M χ a b (by linarith) hab
  have hb2 : 2 ≤ b := by linarith
  have e1 := hK0 M χ hχ b hb2
  have e2 := hK0 M χ hχ a ha
  have hsa : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hla : Real.log ((M:ℝ) * a) ≤ Real.log ((M:ℝ) * b) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hla0 : 0 ≤ Real.log ((M:ℝ) * a) := Real.log_nonneg (by nlinarith)
  have hlb0 : 0 ≤ Real.log ((M:ℝ) * b) := Real.log_nonneg (by nlinarith)
  have hsa0 := Real.sqrt_nonneg a
  have hsb0 := Real.sqrt_nonneg b
  have hKle : K0 ≤ K1 := le_max_left _ _
  have f1 : K0 * Real.sqrt b * Real.log ((M:ℝ) * b) ≤ K1 * Real.sqrt b * Real.log ((M:ℝ) * b) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKle hsb0) hlb0
  have f2 : K0 * Real.sqrt a * Real.log ((M:ℝ) * a) ≤ K1 * Real.sqrt b * Real.log ((M:ℝ) * b) :=
    calc K0 * Real.sqrt a * Real.log ((M:ℝ) * a) ≤ K1 * Real.sqrt a * Real.log ((M:ℝ) * a) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKle hsa0) hla0
      _ ≤ K1 * Real.sqrt b * Real.log ((M:ℝ) * b) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsa hK1pos.le) hla hla0 (by positivity)
  have hdiff : ∑ r ∈ (Finset.range (⌊b⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ a < (r:ℝ) ∧ (r:ℝ) ≤ b),
            χ (r : ZMod M)
      = ∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod M)
        - ∑ p ∈ (Finset.range (⌊a⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod M) := by
    rw [hsplit]; ring
  rw [hdiff]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ 2 * K1 * Real.sqrt b * Real.log ((M:ℝ) * b) := by nlinarith

private theorem solution_local (hU : UCPCStatement) (hGRH : ABCarmichael.GRHStatement) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 →
      ∀ a b : ℝ, 2 ≤ a → a ≤ b →
        ‖∑ r ∈ (Finset.range (⌊b⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ a < (r:ℝ) ∧ (r:ℝ) ≤ b),
            χ (r : ZMod M)‖ ≤ K * Real.sqrt b * Real.log ((M:ℝ) * b) :=
  t12_prime_char_interval hU hGRH


theorem _root_.P2MRelease.sol_CarmichaelShort_t12_prime_char_interval (hGRH : ABCarmichael.GRHStatement) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 →
      ∀ a b : ℝ, 2 ≤ a → a ≤ b →
        ‖∑ r ∈ (Finset.range (⌊b⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ a < (r:ℝ) ∧ (r:ℝ) ≤ b),
            χ (r : ZMod M)‖ ≤ K * Real.sqrt b * Real.log ((M:ℝ) * b) :=
  t12_prime_char_interval (fun h => NearCubicPrimality.uniform_character_prime_count h) hGRH
