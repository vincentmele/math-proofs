/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_ncgap`, Prove2Me theorem 851a6b7b-6192-5994-a37a-426ccfefaab6
  https://prove2.me/theorems/851a6b7b-6192-5994-a37a-426ccfefaab6
Statement by vincentmele, published 2026-12-30 04:57 UTC.
Proof used: accepted submission c5f33c25-2605-4a04-b20d-528c9b2ce629 by vincentmele,
  submitted 2026-12-30 05:10 UTC, accepted 2026-12-30 05:12 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_ncgap.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_ncgap`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_ncgap

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_ncgap (k : ℕ) (hk : 0 < k) (hk4 : k % 4 = 2) (R₁ R₂ : ℝ)
    (hbig : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → R₂ ≤ (ℓ : ℝ))
    (hgap : ∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 → ∀ r : ℕ, r.Prime → R₁ ≤ (r : ℝ) → (r : ℝ) ≤ R₂ → ¬ r ∣ ℓ - 1)
    (C : Finset ℕ) (D : ℝ)
    (hNC : ∀ r : ℕ, r.Prime → 3 ≤ r → (r : ℝ) < R₁ → ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 → χ ^ r = 1 →
      ∀ z : ℂ, (C.card : ℝ) ≤ D * ((C.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ)) :
    ∀ s : ℕ, s.Prime → 3 ≤ s → (s : ℝ) < R₂ → ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 → χ ^ s = 1 →
      ∀ z : ℂ, (C.card : ℝ) ≤ D * ((C.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_ncgap

end LarsenShiftedCarmichael
