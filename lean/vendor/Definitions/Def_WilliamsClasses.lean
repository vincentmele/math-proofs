/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `WilliamsClasses`, Prove2Me definition 49765fdb-757a-56ca-b1a5-204fd0dbd09d
  https://prove2.me/api/v1/definitions/49765fdb-757a-56ca-b1a5-204fd0dbd09d
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-25 20:47 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-25 20:47 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

/-!
# Williams-type numbers in prescribed classes: definitions

Grantham's Frobenius probable-prime test and Carmichael-Frobenius numbers relative to a quadratic field
(Grantham, *Frobenius pseudoprimes*, Math. Comp. 70 (2001), Sections 3 and 6), Perrin's sequence on all of ℤ and
the Q-signature as Grantham prints it, and the admissible classes of the construction of Shunia, *Infinitely many
Williams numbers*.

Reuses, from the published bundles, the names `ShuniaWilliams.Condition12`, `ShuniaWilliams.IsWilliamsNumber`,
`ShuniaWilliams.IsCarmichael` and `WilliamsVariants.IsSNumber` (not redefined here).
-/

namespace WilliamsClasses

open Polynomial

/-- Grantham (2001), Section 3: `n` passes the Frobenius probable-prime test with respect to `f`
(Grantham, p. 9, paraphrased):
`f` is monic, `n` is odd and greater than 1, `gcd(n, f(0) · disc f) = 1`, and there are polynomials `F i` and
`g i` over `ZMod n`, for `i = 1, …, deg f`, such that: `g 0` is `f` reduced modulo `n`; `F i` is monic and generates
the ideal `(X ^ (n ^ i) - X, g (i - 1))` of `(ZMod n)[X]` (that is, `F i` is Grantham's gcmd of these two
polynomials); `g (i - 1) = F i * g i`; `g (deg f) = 1`; `F i` divides `F i (X ^ n)` for `2 ≤ i ≤ deg f`; and
`(-1) ^ S = jacobiSym (disc f) n` with `S = Σ_{2 ≤ i ≤ deg f, i even} (deg (F i)) / i`, where `/` is division of
natural numbers. `disc f` is Mathlib's `Polynomial.discr`. `F i` is Grantham's `Fᵢ` and `g i` his `fᵢ`. -/
def FrobeniusPRP (f : ℤ[X]) (n : ℕ) : Prop :=
  f.Monic ∧ Odd n ∧ 1 < n ∧ Int.gcd (n : ℤ) (f.coeff 0 * f.discr) = 1 ∧
    ∃ F g : ℕ → (ZMod n)[X],
      g 0 = f.map (Int.castRingHom (ZMod n)) ∧
      (∀ i, 1 ≤ i → i ≤ f.natDegree →
        (F i).Monic ∧
        Ideal.span {(X : (ZMod n)[X]) ^ (n ^ i) - X, g (i - 1)} = Ideal.span {F i} ∧
        g (i - 1) = F i * g i) ∧
      g f.natDegree = 1 ∧
      (∀ i, 2 ≤ i → i ≤ f.natDegree → F i ∣ (F i).comp ((X : (ZMod n)[X]) ^ n)) ∧
      (-1 : ℤ) ^ (∑ i ∈ (Finset.Icc 1 f.natDegree).filter Even, (F i).natDegree / i) =
        jacobiSym f.discr n

/-- Grantham (2001), Section 3: a Frobenius pseudoprime with respect to `f` is a composite `n`
(`¬ n.Prime`) that is a Frobenius probable prime with respect to `f` (`FrobeniusPRP f n`). -/
def FrobeniusPseudoprime (f : ℤ[X]) (n : ℕ) : Prop :=
  ¬ n.Prime ∧ FrobeniusPRP f n

/-- A fixed square root of the integer `d` in `ℂ`: the non-negative real square root for `0 ≤ d`, and
`I` times the non-negative real square root of `-d` for `d < 0`. -/
noncomputable def sqrtC (d : ℤ) : ℂ :=
  if 0 ≤ d then ((Real.sqrt (d : ℝ) : ℝ) : ℂ) else Complex.I * ((Real.sqrt (-(d : ℝ)) : ℝ) : ℂ)

/-- Every complex root `z` of `f` (`f` read in `ℂ[X]`) has the form `x + y * sqrtC d` with `x` and `y` rational.
For `d` squarefree and different from `1` this says that all roots of `f` lie in the quadratic field `ℚ(√d)`.
(Nothing is assumed about `d` or `f` in the definition: a nonzero constant `f` has no complex root, so the
condition holds for it, and for `f = 0` every `z` is a root, so the condition fails.) -/
def RootsInQuadratic (d : ℤ) (f : ℤ[X]) : Prop :=
  ∀ z : ℂ, (f.map (Int.castRingHom ℂ)).IsRoot z →
    ∃ x y : ℚ, z = (x : ℂ) + (y : ℂ) * sqrtC d

/-- `d` if `d % 4 = 1`, and `4 * d` otherwise, with Lean's `Int.emod`, which is non-negative for the modulus `4`
(so `(-3) % 4 = 1` and `fundDisc (-3) = -3`). For a squarefree integer `d ≠ 1` this is the discriminant of the
quadratic field `ℚ(√d)`. -/
def fundDisc (d : ℤ) : ℤ := if d % 4 = 1 then d else 4 * d

/-- Grantham (2001), Section 6: `n` is a Carmichael-Frobenius number with respect to the quadratic field
`K = ℚ(√d)` (for squarefree `d ≠ 1`, where `fundDisc d` is the discriminant of `K`): `n` is odd, greater than 1 and
composite, `gcd(n, fundDisc d) = 1`, and `n` is a Frobenius pseudoprime with respect to every monic `f ∈ ℤ[X]` of
positive degree with all its roots in `K` (`RootsInQuadratic d f`) and `gcd(n, f(0) · disc f) = 1`. Constant `f`
are left out. -/
def IsCarmichaelFrobenius (d : ℤ) (n : ℕ) : Prop :=
  Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ Int.gcd (n : ℤ) (fundDisc d) = 1 ∧
    ∀ f : ℤ[X], f.Monic → 0 < f.natDegree → RootsInQuadratic d f →
      Int.gcd (n : ℤ) (f.coeff 0 * f.discr) = 1 → FrobeniusPseudoprime f n

/-- Perrin's sequence `A(k)` at non-negative indices: `A(0) = 3`, `A(1) = 0`, `A(2) = 2`, and
`A(k + 3) = A(k + 1) + A(k)`. -/
def perrinNat : ℕ → ℤ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | k + 3 => perrinNat (k + 1) + perrinNat k

/-- `perrinNeg k` is Perrin's `A(-k)`: `A(0) = 3`, `A(-1) = -1`, `A(-2) = 1`, and
`A(-(k + 3)) = A(-k) - A(-(k + 2))`, which is the recurrence `A(m) = A(m + 3) - A(m + 1)` at `m = -(k + 3)`. -/
def perrinNeg : ℕ → ℤ
  | 0 => 3
  | 1 => -1
  | 2 => 1
  | k + 3 => perrinNeg k - perrinNeg (k + 2)

/-- Perrin's sequence on all of `ℤ` (the sequence `A(k)` with `r = 0`, `s = -1` of Adams and Shanks (1982),
as given by Grantham (2001), p. 5):
`perrinNat k` for `0 ≤ k` and `perrinNeg (-k)` for `k < 0`. -/
def perrin (k : ℤ) : ℤ := if 0 ≤ k then perrinNat k.toNat else perrinNeg (-k).toNat

/-- The Q-signature of `n` for Perrin's sequence, as Grantham prints it (Frobenius pseudoprimes, p. 5): there
is `a` in `ZMod n` with `a ^ 3 - a - 1 = 0` such that the images in `ZMod n` of
`(A(-n-1), A(-n), A(-n+1), A(n-1), A(n), A(n+1))` are `(a⁻¹ ^ 2 + 2 * a, -1, a, a, 0, a ^ 2 + 2 * a⁻¹)`,
where `⁻¹` is the inverse of `ZMod n` (for `a ^ 3 - a - 1 = 0` the element `a` is a unit, with inverse `a ^ 2 - 1`).
This is the Q-signature as printed by Grantham, who follows Adams and Shanks (1982). For `n = 1` the ring `ZMod 1` is
trivial and the condition holds. -/
def HasQSignature (n : ℕ) : Prop :=
  ∃ a : ZMod n, a ^ 3 - a - 1 = 0 ∧
    ((perrin (-(n : ℤ) - 1) : ℤ) : ZMod n) = a⁻¹ ^ 2 + 2 * a ∧
    ((perrin (-(n : ℤ)) : ℤ) : ZMod n) = -1 ∧
    ((perrin (-(n : ℤ) + 1) : ℤ) : ZMod n) = a ∧
    ((perrin ((n : ℤ) - 1) : ℤ) : ZMod n) = a ∧
    ((perrin (n : ℤ) : ℤ) : ZMod n) = 0 ∧
    ((perrin ((n : ℤ) + 1) : ℤ) : ZMod n) = a ^ 2 + 2 * a⁻¹

/-- The class `t` modulo `m` is admissible: `m` is coprime to `6`, and for every prime `ℓ ∣ m`, `t % ℓ` is
different from `0`, from `1` and from `ℓ - 1` (that is, `t ≢ 0, 1, -1 (mod ℓ)`). -/
def GoodClass (m t : ℕ) : Prop :=
  Nat.Coprime m 6 ∧ ∀ ℓ ∈ m.primeFactors, t % ℓ ≠ 0 ∧ t % ℓ ≠ 1 ∧ t % ℓ ≠ ℓ - 1

/-- The product of the primes `ℓ` with `5 ≤ ℓ ≤ B`; the empty product `1` for `B < 5`. -/
def primorial5 (B : ℕ) : ℕ := ∏ ℓ ∈ (Finset.Icc 5 B).filter Nat.Prime, ℓ

end WilliamsClasses
