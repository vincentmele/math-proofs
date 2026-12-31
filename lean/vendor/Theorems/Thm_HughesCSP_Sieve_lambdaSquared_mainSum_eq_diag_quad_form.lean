/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.Sieve.lambdaSquared_mainSum_eq_diag_quad_form`, Prove2Me theorem a3745e4a-89cf-5c5b-a8bc-63e6c5020820
  https://prove2.me/theorems/a3745e4a-89cf-5c5b-a8bc-63e6c5020820
Statement by vincentmele, published 2026-12-21 22:42 UTC.
Proof used: accepted submission f3dcd8c5-4ddf-4307-b6bf-53f4d89503ef by vincentmele,
  submitted 2026-12-21 22:55 UTC, accepted 2026-12-21 22:56 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_Sieve_lambdaSquared_mainSum_eq_diag_quad_form.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_Sieve_lambdaSquared_mainSum_eq_diag_quad_form`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4SieveLemmas
import Aesop.Frontend.Command
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_Sieve_lambdaSquared_mainSum_eq_diag_quad_form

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

theorem HughesCSP.Sieve.lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    s.mainSum (lambdaSquared w) =
      ∑ l ∈ divisors P,
        1 / g l * (HPow.hPow ((∑ d ∈ divisors P, if l ∣ d then ν d * w d else 0)) 2) := by p2m_close @P2MRelease.sol_HughesCSP_Sieve_lambdaSquared_mainSum_eq_diag_quad_form
