/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_1_7`, Prove2Me theorem e403ee1b-6151-5805-9a7b-eecd061ece7f
  https://prove2.me/theorems/e403ee1b-6151-5805-9a7b-eecd061ece7f
Submission 963e68d7-086c-4d22-aec8-ea3ab6e5cbf3 by vincentmele,
  submitted 2026-12-30 05:51 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-29 18:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_7`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246f_general

/-! Theorem 1.7: `p246f_general` at `a = 1`, `b = 1`, `m = m₀`. Its hypotheses hold: `1` is odd, `(1, m₀) = 1`,
`1 · m₀ ∉ E` because every element of `E` is negative and `m₀ > 0`, `q₀` is even because `2 = (a₀ − 1, q₀)`
divides `q₀`, and the parity hypothesis for `a = −1` is vacuous. The seeds counted by `seedCount 1 1 m₀ q₀ a₀ ℓ₀ x`
(prime to `2 · |1| · m₀ · q₀`) form a subset of the set of the theorem (prime to `2m₀`, the other conditions the
same), which is finite because it lies in `{N ≤ ⌊x⌋₊}`. -/

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_7 (m₀ : ℕ) (hm₀ : 0 < m₀) (hodd : Odd m₀) (hsq : Squarefree m₀)
    (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (q₀ : ℕ) (hq₀ : 0 < q₀) (a₀ : ℤ)
    (hcop : Int.gcd a₀ q₀ = 1) (h2 : Int.gcd (a₀ - 1) q₀ = 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * m₀) ∧
          N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
          ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((m₀ : ℤ) * N - 1)}.ncard : ℝ) := by
  have hm₀z : (0 : ℤ) < m₀ := by exact_mod_cast hm₀
  have hE : ¬ InE ((1 : ℤ) * (m₀ : ℤ)) := by
    rintro ⟨s, _, hs | hs⟩
    · nlinarith [sq_nonneg s]
    · nlinarith [sq_nonneg s]
  have hq₀e : Even q₀ := by
    have hd : ((Int.gcd (a₀ - 1) q₀ : ℕ) : ℤ) ∣ (q₀ : ℤ) := Int.gcd_dvd_right _ _
    rw [h2] at hd
    have hd' : (2 : ℕ) ∣ q₀ := by exact_mod_cast hd
    exact even_iff_two_dvd.mpr hd'
  obtain ⟨x₀, hx₀⟩ := LarsenShiftedCarmichael.p246f_general 1 1 m₀ q₀ a₀ ℓ₀ (Or.inl rfl) odd_one hm₀ hodd hsq
    (Int.gcd_one_left _) hE hq₀ hq₀e hcop h2 hℓ₀ (fun h => absurd h (by norm_num)) ε hε
  refine ⟨x₀, fun x hx => lt_of_lt_of_le (hx₀ x hx) ?_⟩
  have hfin : Set.Finite {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * m₀) ∧
      N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
      ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((m₀ : ℤ) * N - 1)} := by
    apply (Set.finite_Iic ⌊x⌋₊).subset
    intro N hN
    simp only [Set.mem_ofPred_eq] at hN
    exact Set.mem_Iic.mpr (Nat.le_floor hN.2.1)
  have hle : (seedCount 1 1 m₀ q₀ a₀ ℓ₀ x) ≤ {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * m₀) ∧
      N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
      ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((m₀ : ℤ) * N - 1)}.ncard := by
    unfold seedCount
    apply Set.ncard_le_ncard _ hfin
    intro N hN
    simp only [Set.mem_ofPred_eq] at hN ⊢
    obtain ⟨g1, g2, g3, g4, g5⟩ := hN
    refine ⟨g1, g2, ?_, g4, g5⟩
    refine Nat.Coprime.coprime_dvd_right ⟨q₀, ?_⟩ g3
    rw [Int.natAbs_one]
  exact_mod_cast hle
