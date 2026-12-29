/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217c_upper_exponent`, Prove2Me theorem e0f3c1c1-f41c-5618-bdc0-b33d67a36715
  https://prove2.me/theorems/e0f3c1c1-f41c-5618-bdc0-b33d67a36715
Submission f4bc9c8c-66f7-4e92-95fa-1a2cdc2c8e4d by vincentmele,
  submitted 2026-12-25 04:39 UTC, accepted 2026-12-25 04:40 UTC.
Statement by vincentmele, published 2026-12-25 04:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217c_upper_exponent`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_Erdos1210_mertens_reciprocal_prime_upper
import Theorems.Thm_ABCarmichaelOmega_p217c_omega_upper
open ABCarmichael

/-- The sum of `1/p` over the primes `p ≤ X` is at most `2 log log X` once `log log X` is large. -/
private lemma p217c_mertens_two (C : ℝ)
    (hC : ∀ n : ℕ, 2 ≤ n →
      Finset.sum (Finset.filter Nat.Prime (Finset.range n)) (fun p => 1 / (p : ℝ)) ≤
        Real.log (Real.log (n : ℝ)) + C)
    (X : ℝ) (hX : 2 ≤ X) (hΛ : Real.log 2 + C ≤ Real.log (Real.log X)) :
    ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 2 * Real.log (Real.log X) := by
  have hX1 : 1 ≤ X := by linarith
  have hN : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX1)
  have hNX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have h1 := hC (⌊X⌋₊ + 1) (by omega)
  have hc : (((⌊X⌋₊ + 1 : ℕ)) : ℝ) ≤ 2 * X := by push_cast; linarith
  have hc2 : (2 : ℝ) ≤ (((⌊X⌋₊ + 1 : ℕ)) : ℝ) := by
    have : (1 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hN
    push_cast; linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlogN : 0 < Real.log (((⌊X⌋₊ + 1 : ℕ)) : ℝ) := Real.log_pos (by linarith)
  have hA : Real.log (((⌊X⌋₊ + 1 : ℕ)) : ℝ) ≤ 2 * Real.log X := by
    calc Real.log (((⌊X⌋₊ + 1 : ℕ)) : ℝ) ≤ Real.log (2 * X) := Real.log_le_log (by linarith) hc
      _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log X := by linarith
  have hB : Real.log (Real.log (((⌊X⌋₊ + 1 : ℕ)) : ℝ)) ≤ Real.log 2 + Real.log (Real.log X) := by
    calc Real.log (Real.log (((⌊X⌋₊ + 1 : ℕ)) : ℝ)) ≤ Real.log (2 * Real.log X) :=
          Real.log_le_log hlogN hA
      _ = Real.log 2 + Real.log (Real.log X) := Real.log_mul (by norm_num) hL.ne'
  calc _ ≤ Real.log (Real.log (((⌊X⌋₊ + 1 : ℕ)) : ℝ)) + C := h1
    _ ≤ Real.log 2 + Real.log (Real.log X) + C := by linarith
    _ ≤ 2 * Real.log (Real.log X) := by linarith

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217c_upper_exponent (m : ℝ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ,
      m ≤ (k : ℝ) * Real.log (Real.log X) / Real.log X →
      (k : ℝ) * Real.log (Real.log X) / Real.log X ≤ 1 →
        ({n : ℕ | (n : ℝ) ≤ X ∧ k ≤ n.primeFactors.card}.ncard : ℝ) ≤
          X ^ (1 - (k : ℝ) * Real.log (Real.log X) / Real.log X + ε) := by
  obtain ⟨C, hC⟩ := Erdos1210.mertens_reciprocal_prime_upper
  set Λ₀ : ℝ := max 1 (max (Real.log 2 + C) (12 * Real.exp 1 / (m * ε ^ 3))) with hΛ₀
  refine ⟨Real.exp (Real.exp Λ₀), fun X hX k hk1 hk2 => ?_⟩
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  set L := Real.log X with hLdef
  set Λ := Real.log L with hΛdef
  have hL1 : Real.exp Λ₀ ≤ L := (Real.le_log_iff_exp_le hX0).2 hX
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL1
  have hΛ : Λ₀ ≤ Λ := (Real.le_log_iff_exp_le hLpos).2 hL1
  have hΛ1 : 1 ≤ Λ := le_trans (le_max_left _ _) hΛ
  have hΛ2 : Real.log 2 + C ≤ Λ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hΛ
  have hΛ3 : 12 * Real.exp 1 / (m * ε ^ 3) ≤ Λ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hΛ
  have hΛpos : 0 < Λ := by linarith
  have hX2 : 2 ≤ X := by
    have h1 : (1 : ℝ) ≤ Λ₀ := le_max_left _ _
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h3 : Real.exp 1 ≤ Real.exp Λ₀ := Real.exp_le_exp.2 h1
    have h4 : Real.exp Λ₀ ≤ Real.log X := hL1
    have h5 : Real.log X ≤ X := Real.log_le_self hX0.le
    linarith
  -- the constraints on k
  have hkpos : (0 : ℝ) < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hk1; linarith
    · exact_mod_cast h
  have hk : 1 ≤ k := by exact_mod_cast hkpos
  have hkL : (k : ℝ) * Λ ≤ L := by
    rw [div_le_one hLpos] at hk2; exact hk2
  have hkm : m * L ≤ (k : ℝ) * Λ := by
    rw [le_div_iff₀ hLpos] at hk1; exact hk1
  have hkge : m * L / Λ ≤ k := by
    rw [div_le_iff₀ hΛpos]; exact hkm
  -- the counting bound and Mertens
  have H1 := ABCarmichaelOmega.p217c_omega_upper X hX0.le k hk
  have hSig := p217c_mertens_two C hC X hX2 hΛ2
  have hSig0 : 0 ≤ ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p :=
    Finset.sum_nonneg (fun p _ => by positivity)
  set cnt : ℝ := ({n : ℕ | (n : ℝ) ≤ X ∧ k ≤ n.primeFactors.card}.ncard : ℝ) with hcnt
  have hcnt0 : 0 ≤ cnt := by positivity
  have hfac : (k : ℝ) ^ k ≤ Real.exp k * (k.factorial : ℝ) := by
    have := Real.pow_div_factorial_le_exp (x := (k : ℝ)) hkpos.le k
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hf] at this
    linarith
  -- (A)
  have hA : cnt * (k : ℝ) ^ k ≤ Real.exp k * (X * (2 * Λ) ^ k) := by
    calc cnt * (k : ℝ) ^ k ≤ cnt * (Real.exp k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac hcnt0
      _ = Real.exp k * (cnt * (k.factorial : ℝ)) := by ring
      _ ≤ Real.exp k * (X * (∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p) ^ k) :=
          mul_le_mul_of_nonneg_left H1 (Real.exp_pos _).le
      _ ≤ Real.exp k * (X * (2 * Λ) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSig0 hSig k) hX0.le
  -- (B): the numerical inequality
  have hexpL : Real.exp Λ = L := Real.exp_log hLpos
  have hexp3 : (ε * Λ) ^ 3 / 6 ≤ Real.exp (ε * Λ) := by
    have := Real.pow_div_factorial_le_exp (x := ε * Λ) (by positivity) 3
    simpa [Nat.factorial] using this
  have hkey : Real.exp 1 * (2 * Λ) * L ≤ (m * L / Λ) * Real.exp (ε * Λ) := by
    have h1 : 12 * Real.exp 1 ≤ Λ * (m * ε ^ 3) := by
      have := (div_le_iff₀ (by positivity : 0 < m * ε ^ 3)).1 hΛ3
      linarith
    have h2 : 2 * Real.exp 1 * Λ ^ 2 ≤ m * ((ε * Λ) ^ 3 / 6) := by
      have : 0 ≤ Λ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 this]
    have h3 : 2 * Real.exp 1 * Λ ^ 2 ≤ m * Real.exp (ε * Λ) :=
      h2.trans (mul_le_mul_of_nonneg_left hexp3 hm.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ hΛpos]
    nlinarith [mul_le_mul_of_nonneg_left h3 hLpos.le]
  have hB : Real.exp k * (2 * Λ) ^ k * L ^ k ≤ (k : ℝ) ^ k * Real.exp (ε * L) := by
    have hexpk : Real.exp k = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul]; simp
    have hb1 : Real.exp k * (2 * Λ) ^ k * L ^ k = (Real.exp 1 * (2 * Λ) * L) ^ k := by
      rw [hexpk]; ring
    have hb2 : (Real.exp 1 * (2 * Λ) * L) ^ k ≤ ((m * L / Λ) * Real.exp (ε * Λ)) ^ k :=
      pow_le_pow_left₀ (by positivity) hkey k
    have hb3 : ((m * L / Λ) * Real.exp (ε * Λ)) ^ k = (m * L / Λ) ^ k * Real.exp (k * (ε * Λ)) := by
      rw [mul_pow, Real.exp_nat_mul]
    have hb4 : Real.exp (k * (ε * Λ)) ≤ Real.exp (ε * L) := by
      apply Real.exp_le_exp.2; nlinarith
    have hb5 : (m * L / Λ) ^ k ≤ (k : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hkge k
    rw [hb1]
    calc _ ≤ (m * L / Λ) ^ k * Real.exp (k * (ε * Λ)) := hb3 ▸ hb2
      _ ≤ (k : ℝ) ^ k * Real.exp (ε * L) :=
          mul_le_mul hb5 hb4 (Real.exp_pos _).le (by positivity)
  -- (C): the target
  have hexpk' : Real.exp (k * Λ) = L ^ k := by rw [Real.exp_nat_mul, hexpL]
  have hXexp : X = Real.exp L := (Real.exp_log hX0).symm
  have hR : X ^ (1 - (k : ℝ) * Λ / L + ε) = X * Real.exp (ε * L) / L ^ k := by
    rw [Real.rpow_def_of_pos hX0, ← hLdef]
    have : L * (1 - (k : ℝ) * Λ / L + ε) = L - k * Λ + ε * L := by field_simp
    rw [this, Real.exp_add, Real.exp_sub, ← hXexp, hexpk']
    ring
  rw [hR, le_div_iff₀ (by positivity)]
  have hkk : 0 < (k : ℝ) ^ k := by positivity
  have hLk : 0 < L ^ k := by positivity
  refine le_of_mul_le_mul_right ?_ hkk
  calc cnt * L ^ k * (k : ℝ) ^ k = (cnt * (k : ℝ) ^ k) * L ^ k := by ring
    _ ≤ (Real.exp k * (X * (2 * Λ) ^ k)) * L ^ k := mul_le_mul_of_nonneg_right hA hLk.le
    _ = X * (Real.exp k * (2 * Λ) ^ k * L ^ k) := by ring
    _ ≤ X * ((k : ℝ) ^ k * Real.exp (ε * L)) := mul_le_mul_of_nonneg_left hB hX0.le
    _ = X * Real.exp (ε * L) * (k : ℝ) ^ k := by ring
