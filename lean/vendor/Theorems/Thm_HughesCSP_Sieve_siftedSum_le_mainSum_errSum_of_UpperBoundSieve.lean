/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.Sieve.siftedSum_le_mainSum_errSum_of_UpperBoundSieve`, Prove2Me theorem 506d6fba-4afc-5f75-a39b-cb82c0b716ea
  https://prove2.me/theorems/506d6fba-4afc-5f75-a39b-cb82c0b716ea
Statement by vincentmele, published 2026-12-21 22:41 UTC.
Proof used: accepted submission b30decb9-2036-4440-8285-c8a0d5898036 by vincentmele,
  submitted 2026-12-21 22:55 UTC, accepted 2026-12-21 22:56 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_Sieve_siftedSum_le_mainSum_errSum_of_UpperBoundSieve.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_Sieve_siftedSum_le_mainSum_errSum_of_UpperBoundSieve`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4SieveLemmas
import Aesop.Frontend.Command
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_Sieve_siftedSum_le_mainSum_errSum_of_UpperBoundSieve

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.Sieve

open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat Aux

variable (s : Sieve)

local notation3 "ν" => Sieve.nu s

local notation3 "P" => Sieve.prodPrimes s

local notation3 "a" => Sieve.weights s

local notation3 "X" => Sieve.totalMass s

local notation3 "A" => Sieve.support s

local notation3 "𝒜" => Sieve.multSum s

local notation3 "R" => Sieve.rem s

open scoped ArithmeticFunction

local notation3 "g" => Sieve.selbergTerms s

local notation "δ" => delta

theorem HughesCSP.Sieve.siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    s.siftedSum ≤ X * s.mainSum μPlus + s.errSum μPlus := by p2m_close @P2MRelease.sol_HughesCSP_Sieve_siftedSum_le_mainSum_errSum_of_UpperBoundSieve
