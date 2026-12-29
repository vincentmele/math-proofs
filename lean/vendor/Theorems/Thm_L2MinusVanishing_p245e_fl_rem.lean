/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_fl_rem`, Prove2Me theorem 1da9425f-4517-5a99-a91a-7219635eac32
  https://prove2.me/theorems/1da9425f-4517-5a99-a91a-7219635eac32
Statement by vincentmele, published 2026-12-27 01:40 UTC.
Proof used: accepted submission a44c1f75-2f5b-4da3-86ef-20104c7fbaff by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_fl_rem.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_rem`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_fl_rem

namespace L2MinusVanishing

theorem p245e_fl_rem (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L κ α A₀' U' C₀ K y : ℝ) (m : ℕ) (Mc : ℝ)
    (hX : 1 ≤ Real.log X) (hy2 : 2 ≤ y) (hyX : y ≤ X)
    (hyr : y < X ^ α * Real.log X ^ (-C₀)) (hL : 1 ≤ L) (hm : 9 * A₀' ≤ m) (hA₀' : 1 ≤ A₀')
    (hMc : ∀ y' : ℝ, 2 ≤ y' → ∀ D : Finset ℕ, (∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ y') →
      ∑ d ∈ D, (m : ℝ) ^ d.primeFactors.card / d ≤ Mc * Real.log y' ^ m) (hMc0 : 0 < Mc)
    (hR0 : CondR0 A P ω X L A₀') (hR1 : CondR1 A P ω X κ α U' C₀ K)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ p ∈ P) :
    ∑ d ∈ (∏ p ∈ Q, p).divisors,
        (if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d| else 0) ≤
      Real.sqrt (K * X / Real.log X ^ (κ + U')) * Real.sqrt (2 * L * Mc * X * Real.log X ^ (m + 1)) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_rem

end L2MinusVanishing
