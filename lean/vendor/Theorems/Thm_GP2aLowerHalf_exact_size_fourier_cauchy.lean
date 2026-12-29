/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.exact_size_fourier_cauchy`, Prove2Me theorem ad9c5a3d-8ab1-5785-a170-bbf7c9b3a08a
  https://prove2.me/theorems/ad9c5a3d-8ab1-5785-a170-bbf7c9b3a08a
Statement by vincentmele, published 2026-12-26 21:05 UTC.
Proof used: accepted submission 41084a64-1393-4343-bbf0-3afb47e0c5ec by vincentmele,
  submitted 2026-12-27 02:09 UTC, accepted 2026-12-27 02:11 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_exact_size_fourier_cauchy.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:05 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_exact_size_fourier_cauchy`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_exact_size_fourier_cauchy

namespace GP2aLowerHalf

theorem exact_size_fourier_cauchy {κ : ℕ} (P P' : Finset ℕ) (hPne : P.Nonempty)
    (hPp : ∀ p ∈ P, p.Prime) (hP' : P' ⊆ P) (qs : Fin κ → ℕ) (hqp : ∀ j, (qs j).Prime)
    (hqinj : Function.Injective qs) (hqP' : ∀ j, qs j ∉ P') (L' : ℕ) (hL' : 1 ≤ L')
    (hcopP' : ∀ p ∈ P', Nat.Coprime p L') (hcopq : ∀ j, Nat.Coprime (qs j) L')
    (D : ℝ) (hD : (L' : ℝ) ≤ D) (η : ℝ) (hη : 0 < η)
    (m : ℕ) (hm : 1 ≤ m) (hmn : m < P'.card) (ρ : ℝ) (hρ : ρ = (m : ℝ) / P'.card)
    (hη3 : η ≤ 1 / 3) (hρη : ρ ≤ η) (hρ4 : ρ ≤ 1 / 4)
    (hsum : η * P.card + ((P \ P').card : ℝ) ≤ 3 * η * P'.card)
    (g : ℤ) (hg : IsCoprime g (L' : ℤ)) :
    (Nat.totient L' : ℝ)⁻¹ *
      (3 / (20 * ((κ : ℝ) + 1) * Real.sqrt m) -
        ((1 - 2 * ρ) ^ (P \ P').card)⁻¹ *
          ∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ x.2 ≠ 1 ∧ x.1 ∣ L'},
            (∫ θ in (0 : ℝ)..1,
              ABCarmichaelOmega.poolWeight P ρ x θ *
                ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * ABCarmichaelOmega.phase θ) / 2‖) -
        (Nat.totient L' : ℝ) *
          ((3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
            Real.exp (4 / 3 * ρ * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * P'.card)))) ≤
      ABCarmichaelOmega.subsetProductSizeProb P' qs ρ L' g (m + κ / 2) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_exact_size_fourier_cauchy

end GP2aLowerHalf
