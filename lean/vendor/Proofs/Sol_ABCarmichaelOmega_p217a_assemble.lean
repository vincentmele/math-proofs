/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217a_assemble`, Prove2Me theorem e1c6196a-8d89-539e-be67-d34d979ec279
  https://prove2.me/theorems/e1c6196a-8d89-539e-be67-d34d979ec279
Submission 343caec7-a554-4f87-b40e-b5c1644e784d by vincentmele,
  submitted 2026-12-25 04:43 UTC, accepted 2026-12-25 04:44 UTC.
Statement by vincentmele, published 2026-12-25 04:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:44 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217a_assemble`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_p212e_pairs
import Theorems.Thm_ABCarmichaelOmega_p212e_count
import Theorems.Thm_ABCarmichaelOmega_p217a_final
open ABCarmichael

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217a_assemble (c : ℕ) (a u v : ℤ) (M₀ : ℕ) (α η ε e₁ CL x : ℝ) (R k m n' : ℕ)
    (hη₀ : 0 < η) (hCL : 0 ≤ CL) (hx : 1 < x) (hy : 1 < x ^ α)
    (hR1 : x ^ α * Real.log x ≤ R) (hR2 : (R : ℝ) ≤ x ^ (1 - η))
    (hk : (k : ℝ) ≤ Real.log x) (hk2 : 2 * (k : ℝ) ≤ x ^ α * Real.log x)
    (hm : m = R - k / 2) (hn0 : x ^ (1 - e₁) / 2 ≤ n') (hn1 : 4 * x ^ (1 - η) ≤ n')
    (hn2 : (n' : ℝ) ≤ x)
    (hB1 : 1 / x ^ α + (Real.log 2 + e₁ * Real.log x) / (η * Real.log x) +
      (CL + 2) / (η * (Real.log x) ^ 2) ≤ ε)
    (hB2 : Real.log (10 * ((k : ℝ) + 1)) + Real.log x / 2 ≤ x ^ α)
    (P' : Finset ℕ) (qs : Fin k → ℕ) (L' : ℕ) (g : ℤ) (hP'c : P'.card = n')
    (hqinj : Function.Injective qs) (hP'p : ∀ p ∈ P', p.Prime) (hqp : ∀ j, (qs j).Prime)
    (hqP' : ∀ j, qs j ∉ P')
    (hr : ∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) →
      Real.sqrt x < r ∧ (r : ℝ) ≤ x ∧ Int.gcd ((c : ℤ) * r - a) (u * v) = 1 ∧
        ((c : ℤ) * r - a) ∣ (L' : ℤ))
    (hML : M₀ ∣ L') (hLg : (L' : ℤ) ∣ v * g - u) (hL1 : 1 ≤ L')
    (hLlog : Real.log L' ≤ (CL + 1) * x ^ α)
    (hprob : 1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) ≤
      subsetProductSizeProb P' qs ((m : ℝ) / n') L' g (m + k / 2)) :
    Real.exp ((1 - ε) * R * Real.log (x / R)) ≤ ((exactOmegaSet c a u v M₀ x R).ncard : ℝ) := by
  classical
  have hlam : 0 < Real.log x := Real.log_pos hx
  have hy0 : 0 < x ^ α := by linarith
  have hx0 : 0 < x := by linarith
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le (mul_pos hy0 hlam) hR1
  have hRpos : 0 < R := by exact_mod_cast hR0
  have h2kR : 2 * k ≤ R := by
    have : (2 * (k : ℝ)) ≤ R := hk2.trans hR1
    exact_mod_cast this
  have hRk : k ≤ R := by omega
  have hm' : m + k / 2 = R := by omega
  have hm1 : 1 ≤ m := by omega
  have hmR : m ≤ R := by omega
  have hmR' : (m : ℝ) ≤ R := by exact_mod_cast hmR
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hxa : 0 < x ^ (1 - η) := Real.rpow_pos_of_pos hx0 _
  have hn'pos : (0 : ℝ) < n' := by linarith
  have hRn : (R : ℝ) ≤ n' := by linarith
  set ρ : ℝ := (m : ℝ) / n' with hρ
  have hρ0 : 0 < ρ := div_pos hmpos hn'pos
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one hn'pos]; linarith
  rw [hm'] at hprob
  have hcount := p212e_count P' qs ρ hρ0 hρ1 L' g R hRk _ hprob
  have hpairs := p212e_pairs c a u v M₀ x R P' qs hqinj L' g hP'p hqp hqP' hr hML hLg
  have hB1' : 1 / x ^ α + Real.log (x / n') / (η * Real.log x) +
      (CL + 2) / (η * (Real.log x) ^ 2) ≤ ε := by
    have hxn : Real.log (x / n') ≤ Real.log 2 + e₁ * Real.log x := by
      have h1 : x / n' ≤ x / (x ^ (1 - e₁) / 2) :=
        div_le_div_of_nonneg_left hx0.le (by positivity) hn0
      calc Real.log (x / n') ≤ Real.log (x / (x ^ (1 - e₁) / 2)) :=
            Real.log_le_log (by positivity) h1
        _ = Real.log 2 + e₁ * Real.log x := by
            rw [div_div_eq_mul_div, Real.log_div (by positivity) (by positivity),
              Real.log_mul hx0.ne' (by norm_num), Real.log_rpow hx0]
            ring
    have := div_le_div_of_nonneg_right hxn (by positivity : 0 ≤ η * Real.log x)
    linarith
  have hL1' : (1 : ℝ) ≤ L' := by exact_mod_cast hL1
  have hfin := p217a_final x α η ε CL (L' : ℝ) n' R k hx hη₀ hCL hy hR1 hR2 hk hn1 hn2 hL1'
    hLlog hB1' hB2
  have hφ0 : (0 : ℝ) < Nat.totient L' := by exact_mod_cast Nat.totient_pos.2 hL1
  have hφL : (Nat.totient L' : ℝ) ≤ L' := by exact_mod_cast Nat.totient_le L'
  have hsm : Real.sqrt m ≤ Real.sqrt R := Real.sqrt_le_sqrt hmR'
  have hsm0 : 0 < Real.sqrt m := Real.sqrt_pos.2 hmpos
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hD1 : 0 < 10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m := by positivity
  have hD2 : 10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m ≤
      10 * (L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt R := by
    have h := mul_le_mul hφL hsm hsm0.le (by linarith)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 10 * ((k : ℝ) + 1))
    nlinarith [h']
  have hρinv : (n' : ℝ) / R ≤ ρ⁻¹ := by
    rw [hρ, inv_div]
    exact div_le_div_of_nonneg_left hn'pos.le hmpos hmR'
  have hpow : ((n' : ℝ) / R) ^ (R - k) ≤ (ρ⁻¹) ^ (R - k) :=
    pow_le_pow_left₀ (by positivity) hρinv _
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hmain : ((n' : ℝ) / R) ^ (R - k) / (10 * (L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt R) ≤
      1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) * 2 ^ k * (ρ⁻¹) ^ (R - k) := by
    have h1 : 1 / (10 * (L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt R) ≤
        1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) :=
      one_div_le_one_div_of_le hD1 hD2
    have hp0 : 0 ≤ 1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) := by positivity
    calc ((n' : ℝ) / R) ^ (R - k) / (10 * (L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt R)
        = ((n' : ℝ) / R) ^ (R - k) * (1 / (10 * (L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt R)) := by
          rw [div_eq_mul_one_div]
      _ ≤ (ρ⁻¹) ^ (R - k) * (1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m)) :=
          mul_le_mul hpow h1 (by positivity) (by positivity)
      _ ≤ (ρ⁻¹) ^ (R - k) * (1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) * 2 ^ k) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp0 h2k) (by positivity)
      _ = _ := by ring
  have hpr : ρ⁻¹ ^ (R - k) = (ρ⁻¹) ^ (R - k) := rfl
  calc Real.exp ((1 - ε) * R * Real.log (x / R))
      ≤ ((n' : ℝ) / R) ^ (R - k) / (10 * (L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt R) := hfin
    _ ≤ _ := hmain
    _ ≤ _ := hcount
    _ ≤ _ := hpairs
