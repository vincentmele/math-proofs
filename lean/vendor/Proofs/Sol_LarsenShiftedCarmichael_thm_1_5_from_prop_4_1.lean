/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_1_5_from_prop_4_1`, Prove2Me theorem b86a988c-b6b2-506f-a493-cc49f8b4249d
  https://prove2.me/theorems/b86a988c-b6b2-506f-a493-cc49f8b4249d
Submission 5d4fae39-6d02-4e84-8773-ad86eb9bba18 by vincentmele,
  submitted 2026-12-28 01:26 UTC, accepted 2026-12-28 01:27 UTC.
Statement by vincentmele, published 2026-12-27 19:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_5_from_prop_4_1`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_5_from_prop_4_1 (hseed : SeedProperty (1 / 108)) (m₀ : ℕ) (hm₀ : 0 < m₀)
    (hodd : Odd m₀) (hsq : Squarefree m₀) (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (h4 : ¬ 4 ∣ ℓ₀) (q₀ : ℕ)
    (hq₀ : 0 < q₀) (a₀ : ℤ) (hcop : Int.gcd a₀ q₀ = 1) (h2 : Int.gcd (a₀ - 1) q₀ = 2) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * m₀) ∧
          N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
          ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((m₀ : ℤ) * N - 1)}.ncard : ℝ) := by
  have hq2 : Even q₀ := by
    have h1 : ((Int.gcd (a₀ - 1) q₀ : ℕ) : ℤ) ∣ (q₀ : ℤ) := Int.gcd_dvd_right _ _
    rw [h2] at h1
    exact even_iff_two_dvd.2 (by exact_mod_cast h1)
  have hnotE : ¬ InE (1 * (m₀ : ℤ)) := by
    rintro ⟨s, -, h | h⟩ <;> nlinarith [sq_nonneg s, (by exact_mod_cast hm₀ : (0 : ℤ) < m₀)]
  obtain ⟨x₀, hx⟩ := hseed 1 1 m₀ q₀ a₀ ℓ₀ (Or.inl rfl) odd_one hm₀ hodd hsq (by simp) hnotE hq₀ hq2
    hcop h2 hℓ₀ h4 (by intro h; norm_num at h) ε hε
  refine ⟨x₀, fun x hx' => lt_of_lt_of_le (hx x hx') ?_⟩
  unfold seedCount
  refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ ?_)
  · rintro N ⟨hNsq, hNx, hNc, hNω, hNp⟩
    refine ⟨hNsq, hNx, ?_, hNω, hNp⟩
    exact Nat.Coprime.coprime_dvd_right ⟨q₀, by simp⟩ hNc
  · exact (Set.finite_Iic ⌊x⌋₊).subset fun N hN => Nat.le_floor hN.2.1
