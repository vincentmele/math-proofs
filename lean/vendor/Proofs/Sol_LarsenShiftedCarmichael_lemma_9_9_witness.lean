/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_9_9_witness`, Prove2Me theorem b9b2cbc4-c7f9-57e3-b5e6-ef612d3a1722
  https://prove2.me/theorems/b9b2cbc4-c7f9-57e3-b5e6-ef612d3a1722
Submission b7fed4f1-14ac-49bb-9553-464e62822738 by vincentmele,
  submitted 2026-12-30 05:52 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-29 18:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_9_witness`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_5
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_7
import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_9_from_prop1

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_9_witness (m : ℕ) (hm : 0 < m) (r : ℤ) (M : ℕ) :
    (OddOrderWitness r m M →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ)) ∧
    (SquareWitness r m M →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ)) :=
  ⟨fun hw => (lemma_9_9_from_prop1 m hm r M).1
      (fun m₀ hm₀ hodd hsq ℓ₀ hℓ₀ h4 q₀ hq₀ a₀ hcop h2 ε hε =>
        LarsenShiftedCarmichael.thm_1_5 m₀ hm₀ hodd hsq ℓ₀ hℓ₀ h4 q₀ hq₀ a₀ hcop h2 ε hε) hw,
   fun hw => (lemma_9_9_from_prop1 m hm r M).2
      (fun m₀ hm₀ hodd hsq ℓ₀ hℓ₀ q₀ hq₀ a₀ hcop h2 ε hε =>
        LarsenShiftedCarmichael.thm_1_7 m₀ hm₀ hodd hsq ℓ₀ hℓ₀ q₀ hq₀ a₀ hcop h2 ε hε) hw⟩
