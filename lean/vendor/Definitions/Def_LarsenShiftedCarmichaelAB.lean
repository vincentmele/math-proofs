/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `LarsenShiftedCarmichaelAB`, Prove2Me definition 14619b4b-281f-5667-a9ff-64a092c6cdb7
  https://prove2.me/api/v1/definitions/14619b4b-281f-5667-a9ff-64a092c6cdb7
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-31 02:05 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-31 02:05 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

/-!
# Larsen's method for `(±1, b)`-Carmichael numbers: every compatible progression, every odd `b`

Definitions for the statements on `(a, b)`-Carmichael numbers in arithmetic progressions that extend the mission on
V. Mele, *Larsen's method for $(\pm1,b)$-Carmichael numbers, Carmichael numbers in every compatible progression, and
the exponent $1/108$* (preprint, version of 28 December 2026): `(a, b)`-compatibility, the count in a progression, the
class of a progression and the condition (★), witnesses, and the conclusion of the multiplier lemma. They import the
mission's definition modules unchanged: `lambdaA`, `InE`, `seedCount`, `SeedProperty` (`Def_LarsenShiftedCarmichael`),
and `PlusMinusOne12` (`Def_LarsenShiftedCarmichaelV3`). Every name below is new in the namespace
`LarsenShiftedCarmichael`. For `a = b = −1` the class, the witnesses and the compatibility agree with `LCClass`,
`LCWitnessBase`/`LCWitnessSystem` and `IsLCCompatible` of `Def_LarsenShiftedCarmichaelLC`.

Conventions: `g = (r, m)` is `Int.gcd r m` (so `(0, m) = m`); `λ_a(g)` is `lambdaA a g` (`= 2` for `g = 1`);
`m' = m / g` and `r' = r / g` (exact divisions). Only `r' mod m'` enters, and only modulo `4`, `3`, `12` when these
divide `m'`, so nothing depends on the representative `r`.
-/

namespace LarsenShiftedCarmichael

/-- `N4`: `4 ∣ m` and `r ≢ b (mod 4)` (the progression forces `n ≢ b (mod 4)`). -/
def ABN4 (b r : ℤ) (m : ℕ) : Prop :=
  4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b

/-- `N3`: `3 ∣ b`, or `3 ∣ m` and `r ≢ b (mod 3)` (the progression forces `n ≢ b (mod 3)` for `n` prime to `b`). -/
def ABN3 (b r : ℤ) (m : ℕ) : Prop :=
  (3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b)

/-- **`(a, b)`-compatibility**, for `a ∈ {1, −1}`:
(C1) `g` is odd and squarefree, `(g, b) = 1`, `(g, λ_a(g)) = 1` and `(b, λ_a(g)) = 1`;
(C2) `(λ_a(g), m) ∣ r − b`;
(C3) for `a = −1`: `N4 → r' ≡ 1 (mod 4)`, and `N3 → 3 ∣ m' → r' ≡ 1 (mod 3)`;
     for `a = 1`: `N4 → N3 → 3 ∣ m' → r' ≡ ±1 (mod 12)`. -/
def IsABCompatible (a b r : ℤ) (m : ℕ) : Prop :=
  Odd (Int.gcd r m) ∧ Squarefree (Int.gcd r m) ∧ Int.gcd b (Int.gcd r m) = 1 ∧
    Nat.Coprime (Int.gcd r m) (lambdaA a (Int.gcd r m)) ∧ Int.gcd b (lambdaA a (Int.gcd r m)) = 1 ∧
    ((Nat.gcd (lambdaA a (Int.gcd r m)) m : ℕ) : ℤ) ∣ r - b ∧
    (a = -1 →
      (ABN4 b r m → r / (Int.gcd r m : ℤ) ≡ 1 [ZMOD 4]) ∧
      (ABN3 b r m → 3 ∣ m / Int.gcd r m → r / (Int.gcd r m : ℤ) ≡ 1 [ZMOD 3])) ∧
    (a = 1 → ABN4 b r m → ABN3 b r m → 3 ∣ m / Int.gcd r m → PlusMinusOne12 (r / (Int.gcd r m : ℤ)))

/-- The number of `(a, b)`-Carmichael numbers `n ≤ x` with `gcd(n, 2b) = 1` and `n ≡ r (mod m)`. For `m = 1` this is
`ABCarmichael.countPrimeTo a b (2 * b) x`. -/
noncomputable def abCountAP (a b r : ℤ) (m : ℕ) (x : ℝ) : ℕ :=
  {n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n (2 * b).natAbs ∧ (n : ℤ) ≡ r [ZMOD m] ∧
    (n : ℝ) ≤ x}.ncard

/-- The class of `r mod m`: `t ≡ r/g (mod m/g)` and `t g ≡ b (mod λ_a(g))`; a class modulo
`q = lcm(m/g, λ_a(g))`. For `a = b = −1` this is `LCClass`. -/
def ABClass (a b r : ℤ) (m : ℕ) (t : ℤ) : Prop :=
  t ≡ r / (Int.gcd r m : ℤ) [ZMOD ((m / Int.gcd r m : ℕ) : ℤ)] ∧
    t * (Int.gcd r m : ℤ) ≡ b [ZMOD (lambdaA a (Int.gcd r m) : ℕ)]

/-- Condition (★) on a member `t` of the class: `t ≡ 1 (mod 12)`, or `a = 1` and `t ≡ −1 (mod 12)`. "The class
satisfies (★)" is `∃ t, ABClass a b r m t ∧ ABStar a t`. -/
def ABStar (a t : ℤ) : Prop :=
  t ≡ 1 [ZMOD 12] ∨ (a = 1 ∧ t ≡ 11 [ZMOD 12])

/-- (W1) and (W2) of the definition of a witness: `M` is positive, odd and squarefree, `(M, b) = 1`,
`(M, λ_a(M)) = 1`, `(b, λ_a(M)) = 1`, `bM ∉ E`, and `(M, m) = g`. -/
def ABWitnessBase (a b r : ℤ) (m M : ℕ) : Prop :=
  0 < M ∧ Odd M ∧ Squarefree M ∧ Int.gcd b M = 1 ∧ Nat.Coprime M (lambdaA a M) ∧
    Int.gcd b (lambdaA a M) = 1 ∧ ¬ InE (b * M) ∧ Nat.gcd M m = Int.gcd r m

/-- The system (W3): `t M ≡ b (mod λ_a(M))` and `t (M/g) ≡ r/g (mod m/g)`. -/
def ABWitnessSystem (a b r : ℤ) (m M : ℕ) (t : ℤ) : Prop :=
  t * (M : ℤ) ≡ b [ZMOD (lambdaA a M : ℕ)] ∧
    t * ((M / Int.gcd r m : ℕ) : ℤ) ≡ r / (Int.gcd r m : ℤ) [ZMOD ((m / Int.gcd r m : ℕ) : ℤ)]

/-- **Odd-order witness**: (W1), (W2), and a solution of (W3) of odd order modulo `Q = lcm(λ_a(M), m/g)`. -/
def ABOddOrderWitness (a b r : ℤ) (m M : ℕ) : Prop :=
  ABWitnessBase a b r m M ∧ ∃ t : ℤ, ABWitnessSystem a b r m M t ∧
    Odd (orderOf (t : ZMod (Nat.lcm (lambdaA a M) (m / Int.gcd r m))))

/-- **Square witness**: (W1), (W2), and a solution of (W3) that is a square modulo `Q = lcm(λ_a(M), m/g)`. -/
def ABSquareWitness (a b r : ℤ) (m M : ℕ) : Prop :=
  ABWitnessBase a b r m M ∧ ∃ t : ℤ, ABWitnessSystem a b r m M t ∧
    IsSquare (t : ZMod (Nat.lcm (lambdaA a M) (m / Int.gcd r m)))

/-- **The conclusion of the multiplier lemma, as a property of `(a, b)`.** For every reduced class `A mod q` that contains an
integer satisfying (★) and every positive odd squarefree `g` prime to `b` there is a squarefree odd `P` with at least two
prime factors, all `≡ a + 2 (mod 4)` and dividing neither `g` nor `b`, such that `M_P = λ_a(P)/2` is odd and prime to
`q`, to `gP` and to `b`, `A⁻¹P ≡ 1 (mod q)`, and `b·gP` (equivalently `b (gP)⁻¹`) is a square modulo `M_P`. For
`(a, b) = (1, 1)` the target is that of `lemma_9_6_square_multiplier`, for `(−1, −1)` that of
`LCSquareMultiplierProperty`. -/
def ABSquareMultiplierProperty (a b : ℤ) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (A : ℤ), Int.gcd A q = 1 → (∃ n : ℤ, n ≡ A [ZMOD q] ∧ ABStar a n) →
    ∀ (g : ℕ), 0 < g → Odd g → Squarefree g → Int.gcd b g = 1 →
      ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
        (∀ p ∈ P.primeFactors, (p : ℤ) ≡ a + 2 [ZMOD 4] ∧ ¬ p ∣ g ∧ ¬ (p : ℤ) ∣ b) ∧
        Odd (lambdaA a P / 2) ∧ Nat.Coprime (lambdaA a P / 2) q ∧
        Nat.Coprime (lambdaA a P / 2) (g * P) ∧ Int.gcd b (lambdaA a P / 2) = 1 ∧
        (A : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧
        IsSquare (((b * ((g * P : ℕ) : ℤ) : ℤ)) : ZMod (lambdaA a P / 2))

end LarsenShiftedCarmichael
