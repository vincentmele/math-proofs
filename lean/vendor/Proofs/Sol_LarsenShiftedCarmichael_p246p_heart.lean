/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246p_heart`, Prove2Me theorem 9480a400-ad98-58c6-8c4a-cadb20d1e256
  https://prove2.me/theorems/9480a400-ad98-58c6-8c4a-cadb20d1e256
Submission 08424107-26ce-4ad4-88d8-d7c6e1a23584 by vincentmele,
  submitted 2026-12-29 18:38 UTC, accepted 2026-12-29 18:39 UTC.
Statement by vincentmele, published 2026-12-29 18:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_heart`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246p_lower
import Theorems.Thm_LarsenShiftedCarmichael_p246p_bad

/-!
The heart of the sieve counts: the rough primes of `p246p_lower` minus the bad ones of `p246p_bad`, with
`T₀` chosen so that `C₂ 2^{-T₀} ≤ c₁/2`; then `(c₁/2) n/(φ(N) log² n) ≥ n^{1-ε}` for large `n`.
-/

open Finset Real Filter

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_heart :
    ∃ (T₀ : ℕ) (Y₀ : ℝ), ∀ T : ℕ, T₀ ≤ T → ∀ a : ℤ, (a = 1 ∨ a = -1) →
      ∀ (N : ℕ) (c : ℤ) (y : ℝ), 0 < N → Y₀ ≤ y → Int.gcd c N = 1 → Int.gcd (c - a) N = 1 →
      (∀ q ∈ N.primeFactors, y ^ ((1 : ℝ) / 100) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) ^ (1 - ε) ≤
          ({p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧ InTT T (halfShift a p) ∧
              (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧
              (p : ℤ) ≡ c [ZMOD N]}.ncard : ℝ) := by
  obtain ⟨c₁, hc₁, hlow⟩ := LarsenShiftedCarmichael.p246p_lower
  obtain ⟨C₂, hC₂, Y₀, hbad⟩ := LarsenShiftedCarmichael.p246p_bad
  obtain ⟨T₁, hT₁⟩ := pow_unbounded_of_one_lt (2 * C₂ / c₁) (by norm_num : (1 : ℝ) < 2)
  refine ⟨max T₁ 1, Y₀, ?_⟩
  intro T hT a ha N c y hN hy hc hca hNq ε hε
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hTT : (2 : ℝ) ^ T₁ ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) (le_trans (le_max_left _ _) hT)
  have hCT : C₂ / 2 ^ T ≤ c₁ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * C₂ / c₁ < 2 ^ T := lt_of_lt_of_le hT₁ hTT
    rw [div_lt_iff₀ hc₁] at this
    linarith
  have hφN : (0 : ℝ) < Nat.totient N := by exact_mod_cast Nat.totient_pos.2 hN
  have hφle : (Nat.totient N : ℝ) ≤ N := by exact_mod_cast Nat.totient_le N
  -- `log² n ≤ (c₁/(2φ(N))) n^ε` eventually
  have hlo := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hε).bound
    (show 0 < c₁ / (2 * Nat.totient N) by positivity)
  have hlo' := tendsto_natCast_atTop_atTop.eventually hlo
  have hge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 3
  filter_upwards [hlow a ha N c hN hc hca, hbad T hT1 a ha N c y hN hy hc hca hNq, hlo', hge]
    with n hl hb hlog hn3
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  -- the three sets
  set G := {p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧ InTT T (halfShift a p) ∧
      (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧ (p : ℤ) ≡ c [ZMOD N]} with hG
  set S0 := {p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧
      (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧ (p : ℤ) ≡ c [ZMOD N]} with hS0
  set Bd := {p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧ ¬ InTT T (halfShift a p) ∧
      (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧ (p : ℤ) ≡ c [ZMOD N]} with hBd
  have hsub : S0 ⊆ G ∪ Bd := by
    intro p hp
    by_cases h : InTT T (halfShift a p)
    · exact Or.inl ⟨hp.1, hp.2.1, hp.2.2.1, h, hp.2.2.2⟩
    · exact Or.inr ⟨hp.1, hp.2.1, hp.2.2.1, h, hp.2.2.2⟩
  have hfin : (G ∪ Bd).Finite := by
    apply (Set.finite_Iio (2 * n)).subset
    intro p hp
    rcases hp with hp | hp
    · exact hp.2.1
    · exact hp.2.1
  have hcard : (S0.ncard : ℝ) ≤ G.ncard + Bd.ncard := by
    have := le_trans (Set.ncard_le_ncard hsub hfin) (Set.ncard_union_le G Bd)
    exact_mod_cast this
  set Y : ℝ := (n : ℝ) / (Nat.totient N * Real.log n ^ 2) with hY
  have hY0 : 0 < Y := by positivity
  have hbad' : (Bd.ncard : ℝ) ≤ c₁ / 2 * Y := by
    refine le_trans hb ?_
    have h1 : (n : ℝ) / (N * Real.log n ^ 2) ≤ Y := by
      rw [hY]; apply div_le_div_of_nonneg_left hn0.le (by positivity)
      exact mul_le_mul_of_nonneg_right hφle (by positivity)
    have h2 : 0 ≤ (n : ℝ) / (N * Real.log n ^ 2) := by positivity
    calc C₂ / 2 ^ T * ((n : ℝ) / (N * Real.log n ^ 2)) ≤ c₁ / 2 * ((n : ℝ) / (N * Real.log n ^ 2)) :=
          mul_le_mul_of_nonneg_right hCT h2
      _ ≤ c₁ / 2 * Y := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hG : c₁ / 2 * Y ≤ (G.ncard : ℝ) := by
    have hl' : c₁ * Y ≤ (S0.ncard : ℝ) := hl
    linarith
  -- `n^{1-ε} ≤ (c₁/2) Y`
  have hpow : (n : ℝ) ^ (1 - ε) ≤ c₁ / 2 * Y := by
    have hlog2 : Real.log n ^ 2 ≤ c₁ / (2 * Nat.totient N) * (n : ℝ) ^ ε := by
      have h := hlog
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogn.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at h
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      exact h
    have hne : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hn0 ε
    have e1 : (n : ℝ) ^ (1 - ε) = n / (n : ℝ) ^ ε := by
      rw [Real.rpow_sub hn0, Real.rpow_one]
    rw [e1, hY, div_le_iff₀ hne]
    have e2 : c₁ / 2 * ((n : ℝ) / (Nat.totient N * Real.log n ^ 2)) * (n : ℝ) ^ ε =
        (n : ℝ) * (c₁ / (2 * Nat.totient N) * (n : ℝ) ^ ε) / Real.log n ^ 2 := by
      field_simp
    rw [e2, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hlog2 hn0.le
  linarith
