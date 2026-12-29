/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245j_qw_bounds`, Prove2Me theorem 5a312c71-cdbe-572c-ab7b-21eedd06b907
  https://prove2.me/theorems/5a312c71-cdbe-572c-ab7b-21eedd06b907
Submission 56980cbf-fd04-45cb-8afe-2d30617bfa41 by vincentmele,
  submitted 2026-12-27 03:24 UTC, accepted 2026-12-27 03:26 UTC.
Statement by vincentmele, published 2026-12-27 03:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245j_qw_bounds`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_p245j_ap_window

open L2MinusVanishing

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245j_qw_bounds :
    ∃ w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w →
      (qw w).Prime ∧ qw w % 40 = 21 ∧ w < (qw w : ℝ) ∧ (qw w : ℝ) ≤ 2 * w := by
  obtain ⟨w₁, hw₁⟩ := p245j_ap_window 40 21 (by norm_num) (by
    rw [Int.isCoprime_iff_gcd_eq_one]; norm_num)
  refine ⟨w₁, fun w hw => ?_⟩
  obtain ⟨p, hp, hpm, hpw1, hpw2⟩ := hw₁ w hw
  have hp40 : p % 40 = 21 := by
    have := Int.natCast_modEq_iff.1 (show ((p : ℕ) : ℤ) ≡ ((21 : ℕ) : ℤ) [ZMOD ((40 : ℕ) : ℤ)] by exact_mod_cast hpm)
    simpa [Nat.ModEq] using this
  have hne : {p : ℕ | p.Prime ∧ p % 40 = 21 ∧ w < (p : ℝ)}.Nonempty := ⟨p, hp, hp40, hpw1⟩
  have hmem := Nat.sInf_mem hne
  have hle : qw w ≤ p := Nat.sInf_le ⟨hp, hp40, hpw1⟩
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, ?_⟩
  have h1 : (qw w : ℝ) ≤ p := by exact_mod_cast hle
  linarith
