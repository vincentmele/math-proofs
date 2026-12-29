/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HigherCarmichael`, Prove2Me definition 1c5682b6-9964-5a1e-bd45-bec78e37d26f
  https://prove2.me/api/v1/definitions/1c5682b6-9964-5a1e-bd45-bec78e37d26f
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-24 16:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-24 16:21 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael

/-!
# Higher-order Carmichael numbers: definitions

Definitions after E. W. Howe, *Higher-order Carmichael numbers*, Math. Comp. 69 (2000), 1711–1719: the local
condition and the criterion of his Theorem 1, rigid Carmichael numbers of order `m`, the sets `P(m, L)` and `C(m, L)`
of his Section 3; counterexamples to Agrawal's conjecture at `r`; integers of Frobenius type at order three; and the
smooth-supply hypotheses. Howe's definition of a Carmichael number of order `m` is
`ShuniaWilliams.IsCarmichaelOfOrder`, Williams numbers are `ShuniaWilliams.IsWilliamsNumber`, and GRH is
`ABCarmichael.GRHStatement` (all public).
-/

namespace HigherCarmichael

/-- Howe's condition (ii) at a prime `p`: for every `1 ≤ r ≤ m` there is `i ≥ 0` with `n ≡ p ^ i (mod p ^ r - 1)`. -/
def HoweLocal (m p n : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ m → ∃ i : ℕ, n ≡ p ^ i [MOD p ^ r - 1]

/-- Howe's criterion (Theorem 1, conditions (i) and (ii)): `n` is squarefree and satisfies `HoweLocal m p n` at every
prime `p ∣ n`. It does not include "composite". -/
def HoweCriterion (m n : ℕ) : Prop :=
  Squarefree n ∧ ∀ p ∈ n.primeFactors, HoweLocal m p n

/-- A rigid Carmichael number of order `m` (Howe): a Carmichael number of order `m` with `n ≡ 1 (mod p ^ r - 1)` for
every prime `p ∣ n` and every `1 ≤ r ≤ m`. -/
def IsRigidCarmichael (m n : ℕ) : Prop :=
  ShuniaWilliams.IsCarmichaelOfOrder m n ∧
    ∀ p ∈ n.primeFactors, ∀ r : ℕ, 1 ≤ r → r ≤ m → n ≡ 1 [MOD p ^ r - 1]

/-- Howe's set `P(m, L)`: primes `p` with `p ∤ L` and `p ^ r - 1 ∣ L` for every `1 ≤ r ≤ m`. -/
def InHoweP (m L p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ L ∧ ∀ r : ℕ, 1 ≤ r → r ≤ m → (p ^ r - 1) ∣ L

/-- Howe's set `C(m, L)`: squarefree `n > 1` with `n ≡ 1 (mod L)` and every prime factor in `P(m, L)`. -/
def InHoweC (m L n : ℕ) : Prop :=
  Squarefree n ∧ 1 < n ∧ n ≡ 1 [MOD L] ∧ ∀ p ∈ n.primeFactors, InHoweP m L p

/-- `n` is a counterexample to Agrawal's conjecture at `r`: `n` is composite, prime to `r`,
`X ^ r - 1` divides `(X - 1) ^ n - (X ^ n - 1)` in `(ℤ/nℤ)[X]`, and `n ^ 2 ≢ 1 (mod r)`. -/
def IsAgrawalCounterexample (r n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n r ∧
    ((Polynomial.X : Polynomial (ZMod n)) ^ r - 1) ∣
      (Polynomial.X - 1) ^ n - (Polynomial.X ^ n - 1) ∧
    ¬ n ^ 2 ≡ 1 [MOD r]

/-- `n` is of Frobenius type at order three: `n` is squarefree and composite and
`n ≡ p (mod (p + 1)(p ^ 3 - 1))` for every prime `p ∣ n`. -/
def IsFrobeniusType (n : ℕ) : Prop :=
  Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
    ∀ p ∈ n.primeFactors, n ≡ p [MOD (p + 1) * (p ^ 3 - 1)]

/-- `lcm_{1 ≤ r ≤ m} (p ^ r - 1)` (equal to `1` for `m = 0`). -/
def howeModulus (m p : ℕ) : ℕ := (Finset.Icc 1 m).lcm (fun r => p ^ r - 1)

/-- The number of primes `p` with `x / 2 < p ≤ x` and `C p` such that every prime factor of `F p` is at most
`x ^ σ`. -/
noncomputable def smoothPrimeCount (C : ℕ → Prop) (F : ℕ → ℕ) (σ x : ℝ) : ℕ :=
  {p : ℕ | p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ C p ∧
    ∀ ℓ ∈ (F p).primeFactors, (ℓ : ℝ) ≤ x ^ σ}.ncard

/-- The smooth-supply hypothesis: for every `ε > 0` and all sufficiently large `x`, `smoothPrimeCount C F σ x` is at
least `x ^ (1 - β - ε)`. -/
def SmoothSupply (C : ℕ → Prop) (F : ℕ → ℕ) (σ β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop, x ^ (1 - β - ε) ≤ (smoothPrimeCount C F σ x : ℝ)

/-- The supply for primes `p ≡ 23 (mod 84)` with `p ^ 3 - 1` smooth. -/
def SupplyCubic84 (σ β : ℝ) : Prop :=
  SmoothSupply (fun p => p % 84 = 23) (fun p => p ^ 3 - 1) σ β

/-- The supply for primes `p ≡ 11 (mod 12)`, `p ≡ c (mod r)`, with `p ^ 3 - 1` smooth. -/
def SupplyCubicClass (r c : ℕ) (σ β : ℝ) : Prop :=
  SmoothSupply (fun p => p % 12 = 11 ∧ p % r = c) (fun p => p ^ 3 - 1) σ β

/-- The supply for all primes `p` with `(p + 1)(p ^ 3 - 1)` smooth. -/
def SupplyQuartic (σ β : ℝ) : Prop :=
  SmoothSupply (fun _ => True) (fun p => (p + 1) * (p ^ 3 - 1)) σ β

/-- The supply for all primes `p` with `lcm_{1 ≤ r ≤ m} (p ^ r - 1)` smooth. -/
def SupplyOrder (m : ℕ) (σ β : ℝ) : Prop :=
  SmoothSupply (fun _ => True) (howeModulus m) σ β

/-- The supply for primes `p ≡ 11 (mod 72)` with `(p + 1)(p ^ 3 - 1)` smooth. -/
def SupplyQuartic72 (σ β : ℝ) : Prop :=
  SmoothSupply (fun p => p % 72 = 11) (fun p => (p + 1) * (p ^ 3 - 1)) σ β

/-- The supply for primes `p ≡ 443 (mod 504)` with `(p + 1)(p ^ 3 - 1)` smooth. -/
def SupplyQuartic504 (σ β : ℝ) : Prop :=
  SmoothSupply (fun p => p % 504 = 443) (fun p => (p + 1) * (p ^ 3 - 1)) σ β

end HigherCarmichael
