/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.SS4SelbergSieve.selbergWeights_diagonalisation`, Prove2Me theorem 26c75d97-6984-5a2f-8562-9432cf3217dc
  https://prove2.me/theorems/26c75d97-6984-5a2f-8562-9432cf3217dc
Statement by vincentmele, published 2026-12-21 22:41 UTC.
Proof used: accepted submission bfdda0d0-89b3-4624-a404-ac8d2a594a31 by vincentmele,
  submitted 2026-12-21 22:55 UTC, accepted 2026-12-21 22:56 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_SS4SelbergSieve_selbergWeights_diagonalisation.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_SS4SelbergSieve_selbergWeights_diagonalisation`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4Selberg
import Aesop.Frontend.Command
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_SS4SelbergSieve_selbergWeights_diagonalisation

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.SS4SelbergSieve

open scoped BigOperators Sieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat Sieve.UpperBoundSieve ArithmeticFunction Sieve

variable (s : SS4SelbergSieve)

local notation3 "ν" => Sieve.nu (toSieve s)

local notation3 "P" => Sieve.prodPrimes (toSieve s)

local notation3 "a" => Sieve.weights (toSieve s)

local notation3 "X" => Sieve.totalMass (toSieve s)

local notation3 "R" => Sieve.rem (toSieve s)

local notation3 "g" => Sieve.selbergTerms (toSieve s)

local notation3 "y" => SS4SelbergSieve.level s

local notation3 "hy" => SS4SelbergSieve.one_le_level s

local notation3 "S" => SS4SelbergSieve.selbergBoundingSum s

local notation3 "γ" => SS4SelbergSieve.selbergWeights s

theorem HughesCSP.SS4SelbergSieve.selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors P) :
    (∑ d ∈ divisors P, if l ∣ d then ν d * γ d else 0) =
      if (HPow.hPow l 2) ≤ y then g l * μ l * S⁻¹ else 0 := by p2m_close @P2MRelease.sol_HughesCSP_SS4SelbergSieve_selbergWeights_diagonalisation
