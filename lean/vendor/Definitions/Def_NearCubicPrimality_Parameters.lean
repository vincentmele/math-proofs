/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `NearCubicPrimality_Parameters`, Prove2Me definition 19a551e6-12d0-52fa-9291-1f20a259bc8f
  https://prove2.me/api/v1/definitions/19a551e6-12d0-52fa-9291-1f20a259bc8f
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By Chengu Wang, published 2026-12-20 04:00 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-20 04:00 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib

set_option autoImplicit false
namespace NearCubicPrimality

/-- The uniform right-half-plane Dirichlet zero-free statement used on the platform. -/
def DirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    (1 / 2 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) →
    DirichletCharacter.LFunction χ s ≠ 0

def u (L : ℕ) : ℕ := 128 * Nat.clog 2 L
def H (L : ℕ) : ℕ := if L = 0 then 0 else Nat.sqrt (L - 1) + 1
def B (L : ℕ) : ℕ := min L (H L * (u L)^4)
def t (L : ℕ) : ℕ := 4 * L * u L

def PerfectPower (N : ℕ) : Prop := ∃ a e : ℕ, 2 ≤ a ∧ 2 ≤ e ∧ N = a^e

def MillerPass (N a : ℕ) : Prop := ∃ s n : ℕ, Odd n ∧ N - 1 = 2^s * n ∧
  ((a : ZMod N)^n = 1 ∨ ∃ i < s, (a : ZMod N)^(2^i*n) = -1)

def InitialPass (N : ℕ) : Prop := 3 < N ∧ Odd N ∧ ¬ PerfectPower N ∧
  ∀ a : ℕ, 2 ≤ a → a ≤ min (8 * (B N.size)^2) (N-1) → MillerPass N a

def VisitedDegree (L d : ℕ) : Prop := B L < L ∧
  (∃ j : ℕ, 1 ≤ j ∧ d = 2^j) ∧ (d/2) * B L < L * (u L)^2

def FieldPrime (N d ell : ℕ) : Prop := Nat.Prime ell ∧
  N.size^3 < 2*ell ∧ ell ≤ N.size^3 ∧ ell % (2*d) = d+1 ∧ jacobiSym (N : ℤ) ell = -1

def SplitPrime (ell d r : ℕ) : Prop := Nat.Prime r ∧ r ≠ ell ∧
  (r : ZMod ell)^((ell-1)/d) = 1

def testCount (L d : ℕ) : ℕ := (t L + d/2 - 1)/(d/2)

def PrimeBundle (L d ell E : ℕ) (test auxiliary : List ℕ) : Prop :=
  test.length = testCount L d ∧ auxiliary.length = d+4 ∧
  (test ++ auxiliary).Nodup ∧ 0 < E ∧ 2*ell ∣ E ∧
  ((E*ell).size ≤ H L) ∧
  ∀ r ∈ test ++ auxiliary, L < r ∧ r ≤ L^6 ∧ SplitPrime ell d r ∧
    r % 4 = 3 ∧ r-1 ∣ E

end NearCubicPrimality
