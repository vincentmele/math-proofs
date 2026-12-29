/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `WilliamsVariants`, Prove2Me definition aeef91b1-990a-59fd-bcb4-17293f11e2b2
  https://prove2.me/api/v1/definitions/aeef91b1-990a-59fd-bcb4-17293f11e2b2
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-24 16:48 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-24 16:48 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams

/-!
# Variants of Williams numbers: definitions

S-numbers (Shunia's condition (1.2) without the class condition), rigid Carmichael numbers of order 2 (Howe 2000),
super-Carmichael numbers (McIntosh 2014), Q2-numbers (`p ^ 2 - 1 ∣ n ^ 2 - 1`; Bae–Hu–Sha's "rigid Carmichael
numbers of order 2", which are not Howe's rigid ones), the sign patterns `(e₁, e₂)` of the conditions
`p - 1 ∣ n - e₁`, `p + 1 ∣ n - e₂`, the 2-adic level `lev` of a prime factor of a Williams number (Shunia, Prop. B.1),
and the quadratic polynomial `x ^ 2 - P x + Q` over `ZMod n`.

Reuses, from the definition bundle `ShuniaWilliams`, the names `IsWilliamsNumber`, `IsCarmichael`,
`IsCarmichaelOfOrder` and `Condition12` (not redefined here).
-/

namespace WilliamsVariants

open Polynomial

/-- An *S-number*: "n is squarefree, 1 < n, n is not prime, and (p² − 1) ∣ (n − p) for every prime p ∣ n."
Natural-number subtraction does not truncate: `p ∣ n` and `0 < n` give `p ≤ n`, and `p ≥ 2` gives `p² − 1 ≥ 3`.
This is `Condition12` without the class condition `p ≡ 11 (mod 24)`. -/
def IsSNumber (n : ℕ) : Prop :=
  Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧ ∀ p ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n - p)

/-- Howe's *rigid Carmichael number of order 2*: "w squarefree, 1 < w, w not prime, and (p² − 1) ∣ (w − 1) for
every prime p ∣ w." Not Bae–Hu–Sha's notion (that is `IsQTwo`). -/
def IsRigidOrderTwo (w : ℕ) : Prop :=
  Squarefree w ∧ 1 < w ∧ ¬ w.Prime ∧ ∀ p ∈ w.primeFactors, (p ^ 2 - 1) ∣ (w - 1)

/-- A *super-Carmichael number* (McIntosh 2014): "N squarefree, 1 < N, N not prime, and (p − 1) ∣ (N − 1) and
(p + 1) ∣ (N − 1) for every prime p ∣ N." Oddness is not part of the definition (it is a consequence). -/
def IsSuperCarmichael (N : ℕ) : Prop :=
  Squarefree N ∧ 1 < N ∧ ¬ N.Prime ∧ ∀ p ∈ N.primeFactors, (p - 1) ∣ (N - 1) ∧ (p + 1) ∣ (N - 1)

/-- A *Q2-number*: "n squarefree, 1 < n, n not prime, and (p² − 1) ∣ (n² − 1) for every prime p ∣ n."
Bae–Hu–Sha's condition `p^i − 1 ∣ n^d − 1`, `1 ≤ i ≤ d`, at `d = 2`: only `i = 2` is written, and `i = 1`
follows from it because `p − 1 ∣ p² − 1`. It does not imply Carmichael. -/
def IsQTwo (n : ℕ) : Prop :=
  Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧ ∀ p ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n ^ 2 - 1)

/-- The sign pattern `(e₁, e₂)`: "n squarefree, 1 < n, n not prime, and for every prime p ∣ n,
(p − 1) ∣ (n − e₁) and (p + 1) ∣ (n − e₂), divisibility in ℤ." No restriction on `e₁, e₂`; used with
`e₁, e₂ ∈ {1, −1}`. Oddness is not part of the definition: `HasSignPattern 1 (-1)` lacks the clause `Odd n` of
`ShuniaWilliams.IsWilliamsNumber`, and that the two agree is the theorem `sign_pattern_constraints`, not this
definition. `HasSignPattern 1 1` is `IsSuperCarmichael` with the divisibility taken in ℤ. -/
def HasSignPattern (e₁ e₂ : ℤ) (n : ℕ) : Prop :=
  Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
    ∀ p ∈ n.primeFactors, ((p : ℤ) - 1) ∣ ((n : ℤ) - e₁) ∧ ((p : ℤ) + 1) ∣ ((n : ℤ) - e₂)

/-- "`sgn4 n` is the s ∈ {1, −1} with n ≡ s (mod 4) when n is odd" (for even `n` the value `-1` is junk).
The same expression as the `let s` of `ShuniaWilliams.last_factor_of_two`. -/
def sgn4 (n : ℕ) : ℤ := if n % 4 = 1 then 1 else -1

/-- "`lev n p` is e_p = v₂(p − s); `lev n n` is f = v₂(n − s)", with `s = sgn4 n`. -/
def lev (n p : ℕ) : ℕ := padicValInt 2 ((p : ℤ) - sgn4 n)

/-- "The reduction modulo n of x² − Px + Q": `X ^ 2 - C P * X + C Q` over `ZMod n`. Lucas sign convention:
the sum of the roots is `P`, the discriminant is `P² − 4Q`. Grantham's `x² + 5x + 5` is `(P, Q) = (-5, 5)`. -/
noncomputable def quadPoly (n : ℕ) (P Q : ℤ) : (ZMod n)[X] :=
  X ^ 2 - C (P : ZMod n) * X + C (Q : ZMod n)

end WilliamsVariants
