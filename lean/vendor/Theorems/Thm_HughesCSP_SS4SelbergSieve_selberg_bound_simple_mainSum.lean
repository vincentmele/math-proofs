/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.SS4SelbergSieve.selberg_bound_simple_mainSum`, Prove2Me theorem e7d0d5f3-5a3b-5295-a540-b78610ebb298
  https://prove2.me/theorems/e7d0d5f3-5a3b-5295-a540-b78610ebb298
Statement by vincentmele, published 2026-12-21 22:41 UTC.
Proof used: accepted submission 878ac68a-aa41-4645-a867-a771ad185faf by vincentmele,
  submitted 2026-12-21 22:55 UTC, accepted 2026-12-21 22:56 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_SS4SelbergSieve_selberg_bound_simple_mainSum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_SS4SelbergSieve_selberg_bound_simple_mainSum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4Selberg
import Aesop.Frontend.Command
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_SS4SelbergSieve_selberg_bound_simple_mainSum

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

local notation3 "μ⁺" => SS4SelbergSieve.selbergMuPlus s

theorem HughesCSP.SS4SelbergSieve.selberg_bound_simple_mainSum :
    s.mainSum μ⁺ = S⁻¹ := by p2m_close @P2MRelease.sol_HughesCSP_SS4SelbergSieve_selberg_bound_simple_mainSum
