/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.Sieve.one_div_selbergTerms_eq_conv_moebius_nu`, Prove2Me theorem 308dff17-1f56-5aec-b3a7-dbbc2278d5ee
  https://prove2.me/theorems/308dff17-1f56-5aec-b3a7-dbbc2278d5ee
Statement by vincentmele, published 2026-12-21 22:41 UTC.
Proof used: accepted submission 2e1659c1-10f6-4a83-9e4c-e38312fba206 by vincentmele,
  submitted 2026-12-21 22:55 UTC, accepted 2026-12-21 22:55 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_Sieve_one_div_selbergTerms_eq_conv_moebius_nu.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_Sieve_one_div_selbergTerms_eq_conv_moebius_nu`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4SieveLemmas
import Aesop.Frontend.Command
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_Sieve_one_div_selbergTerms_eq_conv_moebius_nu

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

theorem HughesCSP.Sieve.one_div_selbergTerms_eq_conv_moebius_nu (l : ℕ) (hl : Squarefree l)
    (hnu_nonzero : ν l ≠ 0) : 1 / g l = ∑ d ∈ l.divisors, (μ <| l / d) * (ν d)⁻¹ := by p2m_close @P2MRelease.sol_HughesCSP_Sieve_one_div_selbergTerms_eq_conv_moebius_nu
