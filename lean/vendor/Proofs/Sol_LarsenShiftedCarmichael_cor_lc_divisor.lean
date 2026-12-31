/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.cor_lc_divisor`, Prove2Me theorem 0ab3e862-fd9c-52cf-a207-8bb819181f1b
  https://prove2.me/theorems/0ab3e862-fd9c-52cf-a207-8bb819181f1b
Submission 0b3bfcd9-294e-4818-a794-318d361231ab by vincentmele,
  submitted 2026-12-30 20:05 UTC, accepted 2026-12-30 20:07 UTC.
Statement by vincentmele, published 2026-12-30 19:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 20:07 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_divisor`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Theorems.Thm_LarsenShiftedCarmichael_thm_lc_compat

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_divisor (d : ℕ) (hd : 0 < d) (hsq : Squarefree d)
    (hcop : Nat.Coprime d (2 * lambdaA (-1) d)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP 0 d x : ℝ) := by
  have hg : Int.gcd 0 (d : ℤ) = d := by simp
  have hc : IsLCCompatible 0 d := by
    unfold IsLCCompatible
    rw [hg]
    refine ⟨hsq, hcop, ?_, ?_⟩
    · have h1 : Nat.Coprime d (lambdaA (-1) d) := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) hcop
      have : Nat.gcd (lambdaA (-1) d) d = 1 := Nat.Coprime.symm h1
      rw [this]; simp
    · intro h3 h9
      exfalso
      have : 3 * 3 ∣ d := by simpa using h9
      exact absurd (hsq 3 this) (by norm_num)
  exact thm_lc_compat d hd 0 hc ε hε
