/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_4_2_minus`, Prove2Me theorem fa581554-6d32-5f23-a1e0-9349cdd5f9bb
  https://prove2.me/theorems/fa581554-6d32-5f23-a1e0-9349cdd5f9bb
Statement by vincentmele, published 2026-12-29 18:19 UTC.
Proof used: accepted submission 5af497a0-3085-410e-a415-0bfd25b4d335 by vincentmele,
  submitted 2026-12-29 21:14 UTC, accepted 2026-12-29 21:15 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_4_2_minus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_2_minus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_4_2_minus

namespace LarsenShiftedCarmichael

theorem lemma_4_2_minus (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 10) (δ : ℝ) (hδ : 0 < δ)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 5) (C_r c_d : ℝ) (hc_d : 0 < c_d) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (d r : ℕ) (b : ℤ),
      0 < d → Even d → (d : ℝ) ≤ x ^ δ → c_d * d ≤ (Nat.totient d : ℝ) →
      1 ≤ r → (r : ℝ) ≤ C_r * Real.log x → Int.gcd (b * d - 1) r = 1 → Int.gcd b r = 1 →
      (∑ q ∈ (Finset.Icc 1 ⌊x ^ (δ + 2 * (1 + ι) * ε)⌋₊).filter (fun q => d ∣ q),
          apError (d * x) q) ≤ x / Real.log x ^ 5 →
      c * x / ((Nat.totient r : ℝ) * Real.log x ^ 2) ≤
        ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (d * k - 1).Prime ∧
          x ^ ε ≤ (k.minFac : ℝ)}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_2_minus

end LarsenShiftedCarmichael
