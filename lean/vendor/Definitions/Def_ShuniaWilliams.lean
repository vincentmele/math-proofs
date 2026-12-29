/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `ShuniaWilliams`, Prove2Me definition d26228b7-2170-55a4-bccc-48e3136f3001
  https://prove2.me/api/v1/definitions/d26228b7-2170-55a4-bccc-48e3136f3001
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 12:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 12:22 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib

/-!
# Definitions for J. M. Shunia, *Infinitely many Williams numbers* (2026)

Williams numbers (Section 1), the condition (1.2), Lucas sequences (Corollary 1.2), Carmichael numbers,
Carmichael numbers of order `m` in the sense of Howe (Corollary 1.3), the weight `Λ_w` of the
single-shift comparison (Section 2.3), and the least positive non-divisor (Corollary 1.4).
-/

namespace ShuniaWilliams

/-- A Williams number (Section 1): an odd squarefree composite `n` with `p - 1 ∣ n - 1` and
`p + 1 ∣ n + 1` for every prime `p ∣ n`. -/
def IsWilliamsNumber (n : ℕ) : Prop :=
  Odd n ∧ Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
    ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ (p + 1) ∣ (n + 1)

/-- The condition (1.2) of Theorem 1.1: `n` is a squarefree composite and every prime `p ∣ n`
satisfies `p ≡ 11 (mod 24)` and `p ^ 2 - 1 ∣ n - p`. -/
def Condition12 (n : ℕ) : Prop :=
  Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
    ∀ p ∈ n.primeFactors, p % 24 = 11 ∧ (p ^ 2 - 1) ∣ (n - p)

/-- The Lucas sequence `U_k(P, Q)`: `U_0 = 0`, `U_1 = 1`, `U_{k+2} = P U_{k+1} - Q U_k`. -/
def lucasU (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => P * lucasU P Q (k + 1) - Q * lucasU P Q k

/-- A Carmichael number: a composite `n` with `a ^ n ≡ a (mod n)` for every integer `a`. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ a : ℤ, (n : ℤ) ∣ a ^ n - a

/-- A Carmichael number of order `m` (Howe 2000): a positive composite integer `n` such that
`x ↦ x ^ n` is an endomorphism of every (commutative, unital) `ℤ/nℤ`-algebra that can be generated
as a `ℤ/nℤ`-module by `m` elements. In a commutative ring `x ↦ x ^ n` is multiplicative and fixes
`1`, so the condition is additivity. -/
def IsCarmichaelOfOrder (m n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧
    ∀ (R : Type) [CommRing R] [Algebra (ZMod n) R],
      (∃ s : Finset R, s.card ≤ m ∧ Submodule.span (ZMod n) (s : Set R) = ⊤) →
        ∀ x y : R, (x + y) ^ n = x ^ n + y ^ n

/-- The weight of Section 2.3: `Λ_w(m) = ∏_{ℓ ≤ w, ℓ prime} (ℓ / (ℓ - 1)) · 1_{ℓ ∤ m}`. -/
noncomputable def lambdaW (w : ℝ) (m : ℕ) : ℝ :=
  ∏ ℓ ∈ (Finset.range (⌊w⌋₊ + 1)).filter Nat.Prime,
    (if ℓ ∣ m then 0 else (ℓ : ℝ) / ((ℓ : ℝ) - 1))

/-- `r` is the least positive integer not dividing `m`. -/
def IsLeastNonDivisor (r m : ℕ) : Prop :=
  0 < r ∧ ¬ r ∣ m ∧ ∀ j, 0 < j → j < r → j ∣ m

end ShuniaWilliams
