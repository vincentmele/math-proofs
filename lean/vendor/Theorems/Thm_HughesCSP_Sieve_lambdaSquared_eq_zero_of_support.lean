/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.Sieve.lambdaSquared_eq_zero_of_support`, Prove2Me theorem 3cf41f1a-c106-5ec7-b6f6-df518661337f
  https://prove2.me/theorems/3cf41f1a-c106-5ec7-b6f6-df518661337f
Statement by vincentmele, published 2026-12-21 22:41 UTC.
Proof used: accepted submission d1907d91-79a7-46db-b943-991a9df90126 by vincentmele,
  submitted 2026-12-21 22:55 UTC, accepted 2026-12-21 22:56 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_Sieve_lambdaSquared_eq_zero_of_support.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_Sieve_lambdaSquared_eq_zero_of_support`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4SieveLemmas
import Aesop.Frontend.Command
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_Sieve_lambdaSquared_eq_zero_of_support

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

theorem HughesCSP.Sieve.lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬(HPow.hPow d 2) ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    lambdaSquared w d = 0 := by p2m_close @P2MRelease.sol_HughesCSP_Sieve_lambdaSquared_eq_zero_of_support
