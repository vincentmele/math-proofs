/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.exact_size_fourier`, Prove2Me theorem 48de7513-c598-52e1-b3eb-deff23c422de
  https://prove2.me/theorems/48de7513-c598-52e1-b3eb-deff23c422de
Statement by vincentmele, published 2026-12-25 00:27 UTC.
Proof used: accepted submission 51396ab5-a661-4535-914d-7a37446e0ce0 by vincentmele,
  submitted 2026-12-25 00:49 UTC, accepted 2026-12-25 00:50 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_exact_size_fourier.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_exact_size_fourier`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_exact_size_fourier
open ABCarmichael

namespace ABCarmichaelOmega

theorem exact_size_fourier {k : ℕ} (P P' : Finset ℕ) (hPne : P.Nonempty) (hPp : ∀ p ∈ P, p.Prime)
    (hP' : P' ⊆ P) (qs : Fin k → ℕ) (hqp : ∀ j, (qs j).Prime) (hqinj : Function.Injective qs)
    (hqP' : ∀ j, qs j ∉ P') (L' : ℕ) (hL' : 1 ≤ L')
    (hcopP' : ∀ p ∈ P', Nat.Coprime p L') (hcopq : ∀ j, Nat.Coprime (qs j) L')
    (D : ℝ) (hD : (L' : ℝ) ≤ D) (η : ℝ) (hη : 0 < η)
    (m : ℕ) (hm : 1 ≤ m) (hmn : m < P'.card)
    (ρ : ℝ) (hρ : ρ = (m : ℝ) / P'.card) (hρ2 : ρ < 1 / 2)
    (g : ℤ) (hg : IsCoprime g (L' : ℤ)) :
    (Nat.totient L' : ℝ)⁻¹ *
      (3 / (20 * ((k : ℝ) + 1) * Real.sqrt m) -
        ((1 - 2 * ρ) ^ (P \ P').card)⁻¹ *
          ∑ᶠ x ∈ {x | x ∈ exceptionalChars P D η ∧ x.2 ≠ 1 ∧ x.1 ∣ L'},
            (∫ θ in (0 : ℝ)..1,
              poolWeight P ρ x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖) -
        (Nat.totient L' : ℝ) *
          Real.exp (-(ρ * (1 - ρ) * ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ))))) ≤
      subsetProductSizeProb P' qs ρ L' g (m + k / 2) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_exact_size_fourier

end ABCarmichaelOmega
