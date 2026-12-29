/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212e_sums`, Prove2Me theorem 54750d55-037d-5d1e-a075-d35360855d06
  https://prove2.me/theorems/54750d55-037d-5d1e-a075-d35360855d06
Statement by vincentmele, published 2026-12-25 00:36 UTC.
Proof used: accepted submission 54f2f762-81ae-4266-8b24-e5f8b661feb2 by vincentmele,
  submitted 2026-12-25 00:53 UTC, accepted 2026-12-25 00:54 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212e_sums.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:36 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_sums`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_sums
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_sums {k : ℕ} (P : Finset ℕ) (hP : P.Nonempty) (D : ℝ) (k₀ L' : ℕ)
    (hcop : Nat.gcd L' k₀ = 1) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (qs : Fin k → ℕ) (K B : ℝ)
    (hK : ((exceptionalChars P D (1 / 3 : ℝ)).ncard : ℝ) ≤ K)
    (hB : Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * P.card)) ≤ B) :
    (∑ᶠ x ∈ {x | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧ x.2 ≠ 1 ∧ x.1 ∣ L'},
        (∫ θ in (0 : ℝ)..1,
          poolWeight P ρ x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖) ≤
      ∑ᶠ x ∈ {x | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧ ¬ x.1 ∣ k₀},
        (∫ θ in (0 : ℝ)..1,
          poolWeight P ρ x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖)) ∧
    (∑ᶠ x ∈ {x | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧ ¬ x.1 ∣ k₀},
        (∫ θ in (0 : ℝ)..1, poolWeight P ρ x θ)) ≤ K * B := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_sums

end ABCarmichaelOmega
