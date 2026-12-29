/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `L2MinusVanishing`, Prove2Me definition 3b356d31-0b96-54a5-94a1-0633fd9b9e68
  https://prove2.me/api/v1/definitions/3b356d31-0b96-54a5-94a1-0633fd9b9e68
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-26 19:58 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-26 19:58 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_WilliamsClasses

/-!
# How often `L₂⁻(n)` vanishes: definitions

Definitions for the manuscript "Odd composites without quadratic Frobenius liars of Jacobi symbol −1"
(preprint, version of 26 December 2026), which answers a question of Fiori and Shallue (*Average liar count for
degree-2 Frobenius pseudoprimes*, Math. Comp. 89 (2020), arXiv:1707.05002v2, Section 7). Grantham's test is the
published definition `WilliamsClasses.FrobeniusPseudoprime` (Grantham, *Frobenius pseudoprimes*, Math. Comp. 70
(2001), Section 3), reused here and not redefined. The sieve notation is that of Halberstam and Richert,
*Sieve Methods* (1974), Chapter 1.
-/

namespace L2MinusVanishing

open Polynomial

/-- The monic quadratic `x ^ 2 + a x + b` in `ℤ[X]`. -/
noncomputable def quadPoly (a b : ℤ) : ℤ[X] := X ^ 2 + C a * X + C b

/-- `n` is an odd composite: odd, greater than `1` and not prime. -/
def IsOddComposite (n : ℕ) : Prop := Odd n ∧ 1 < n ∧ ¬ n.Prime

/-- `x ^ 2 + a x + b` is a liar of Jacobi symbol `-1` for `n` (Fiori–Shallue, Section 3, Notation): the
discriminant `Δ` (Mathlib's `Polynomial.discr`, here `a ^ 2 - 4 b`) has Jacobi symbol `(Δ | n) = -1`, and `n`
is a degree-2 Frobenius pseudoprime with respect to `x ^ 2 + a x + b` in Grantham's sense
(`WilliamsClasses.FrobeniusPseudoprime`: `n` is not prime and passes Grantham's Frobenius test, which includes
`n` odd and `n > 1`). -/
def IsMinusLiar (n : ℕ) (a b : ℤ) : Prop :=
  jacobiSym (quadPoly a b).discr n = -1 ∧ WilliamsClasses.FrobeniusPseudoprime (quadPoly a b) n

open Classical in
/-- `L₂⁻(n)`: the number of monic quadratics `x ^ 2 + a x + b` over `ℤ/nℤ` that are liars of Jacobi symbol `-1`
for `n`, counted through the representatives `0 ≤ a, b < n` (the test depends only on `a` and `b` modulo `n`).
Fiori and Shallue define it for odd composite `n`; for a prime `n` this count is `0`, since a prime is not a
pseudoprime. -/
noncomputable def L2minus (n : ℕ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter fun ab : ℕ × ℕ => IsMinusLiar n ab.1 ab.2).card

open Classical in
/-- `Z(x)`: the number of odd composite `n ≤ x` with `L₂⁻(n) = 0`. -/
noncomputable def Zcount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ => IsOddComposite n ∧ L2minus n = 0).card

open Classical in
/-- `V₁(x)`: the number of composite `n ≤ x` with `n ≡ 1 (mod 12)` and `L₂⁻(n) ≠ 0`. -/
noncomputable def V1count (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ => 1 < n ∧ ¬ n.Prime ∧ n % 12 = 1 ∧ L2minus n ≠ 0).card

open Classical in
/-- `V*(x)`: the number of odd composite `n ≤ x` with `L₂⁻(n) ≠ 0`. -/
noncomputable def Vstar (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ => IsOddComposite n ∧ L2minus n ≠ 0).card

open Classical in
/-- `π(x; q, a)`: the number of primes `p ≤ x` with `p ≡ a (mod q)`. -/
noncomputable def piAP (x : ℝ) (q : ℕ) (a : ℤ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]).card

/-- `a_p = gcd(n - 1, p - 1)`. -/
def aP (n p : ℕ) : ℕ := Nat.gcd (n - 1) (p - 1)

/-- `A_p = gcd(n ^ 2 - 1, p - 1)`. -/
def AP (n p : ℕ) : ℕ := Nat.gcd (n ^ 2 - 1) (p - 1)

/-- `G_p = gcd(n ^ 2 - 1, p ^ 2 - 1, n - p)`, the greatest common divisor of integers (`n - p` enters through its
absolute value). -/
def GP (n p : ℕ) : ℕ := Nat.gcd (Nat.gcd (n ^ 2 - 1) (p ^ 2 - 1)) ((n : ℤ) - p).natAbs

/-- `u_p = (A_p - a_p) / 2`, an integer (`/` is integer division; the manuscript shows that `A_p - a_p` is even
and non-negative). -/
def uP (n p : ℕ) : ℤ := ((AP n p : ℤ) - aP n p) / 2

/-- `v_p = (G_p - a_p) / 2`, an integer (as for `uP`). -/
def vP (n p : ℕ) : ℤ := ((GP n p : ℤ) - aP n p) / 2

/-- `s(n) = v₂(n - 1)`. -/
def sval (n : ℕ) : ℕ := padicValNat 2 (n - 1)

/-- `O`: the primes `p ∣ n` whose exponent `r_p` in `n` is odd. -/
def Opart (n : ℕ) : Finset ℕ := n.primeFactors.filter fun p : ℕ => Odd (n.factorization p)

/-- `E`: the primes `p ∣ n` whose exponent `r_p` in `n` is even. -/
def Epart (n : ℕ) : Finset ℕ := n.primeFactors.filter fun p : ℕ => Even (n.factorization p)

/-- Conditions (1)–(4) of Fiori–Shallue's Proposition 8 at the prime power `p ^ r`, for `f = x ^ 2 + a x + b`
read in `(ℤ/p^rℤ)[X]`: (1) the discriminant is a unit modulo `p ^ r` and `0` is not a root of `f` modulo `p`
(`p ∤ b`); (2) `gcmd(x ^ n - x, f) = 1`, that is, the ideal `(x ^ n - x, f)` is the whole ring; (3)
`gcmd(x ^ (n ^ 2) - x, f) = f`, that is, `(x ^ (n ^ 2) - x, f) = (f)`; (4) `f(x)` divides `f(x ^ n)` (the form in
which Fiori and Shallue use their Frobenius condition, in the proof of Proposition 8). -/
def LocalMinusTest (n p r : ℕ) (a b : ℤ) : Prop :=
  IsUnit (((quadPoly a b).discr : ℤ) : ZMod (p ^ r)) ∧ ¬ (p : ℤ) ∣ b ∧
    Ideal.span {(X : (ZMod (p ^ r))[X]) ^ n - X, (quadPoly a b).map (Int.castRingHom (ZMod (p ^ r)))} = ⊤ ∧
    Ideal.span {(X : (ZMod (p ^ r))[X]) ^ (n ^ 2) - X,
        (quadPoly a b).map (Int.castRingHom (ZMod (p ^ r)))} =
      Ideal.span {(quadPoly a b).map (Int.castRingHom (ZMod (p ^ r)))} ∧
    (quadPoly a b).map (Int.castRingHom (ZMod (p ^ r))) ∣
      ((quadPoly a b).map (Int.castRingHom (ZMod (p ^ r)))).comp ((X : (ZMod (p ^ r))[X]) ^ n)

open Classical in
/-- Fiori–Shallue's `L₂^{-+}(n, p)` (Lemma 14): the number of quadratics `x ^ 2 + a x + b` over `ℤ/p^rℤ`, where
`p ^ r ∥ n`, with `(Δ | p) = +1` that pass the local conditions of Proposition 8 at `p ^ r`. -/
noncomputable def LmPlus (n p : ℕ) : ℕ :=
  ((Finset.range (p ^ n.factorization p) ×ˢ Finset.range (p ^ n.factorization p)).filter
    fun ab : ℕ × ℕ => jacobiSym (quadPoly ab.1 ab.2).discr p = 1 ∧
      LocalMinusTest n p (n.factorization p) ab.1 ab.2).card

open Classical in
/-- Fiori–Shallue's `L₂^{--}(n, p)` (Lemma 15): as `LmPlus`, with `(Δ | p) = -1`. -/
noncomputable def LmMinus (n p : ℕ) : ℕ :=
  ((Finset.range (p ^ n.factorization p) ×ˢ Finset.range (p ^ n.factorization p)).filter
    fun ab : ℕ × ℕ => jacobiSym (quadPoly ab.1 ab.2).discr p = -1 ∧
      LocalMinusTest n p (n.factorization p) ab.1 ab.2).card

/-- `κ₀ = 9 e^{-2γ} ∏_{ℓ ≥ 5} ℓ ^ 2 (ℓ - 3) / (ℓ - 1) ^ 3`, the product over primes `ℓ ≥ 5` (absolutely
convergent: each factor is `1 - (3ℓ - 1)/(ℓ - 1) ^ 3`), `γ` being Euler's constant. -/
noncomputable def kappa0 : ℝ :=
  9 * Real.exp (-2 * Real.eulerMascheroniConstant) *
    ∏' ℓ : ℕ, if ℓ.Prime ∧ 5 ≤ ℓ then (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) ^ 3 else 1

/-- `V(z) = ∏_{5 ≤ ℓ < z} (1 - 2 / (ℓ - 1))`, the product over primes `ℓ`. -/
noncomputable def Vprod (z : ℝ) : ℝ :=
  ∏ ℓ ∈ (Finset.range ⌈z⌉₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) < z), (1 - 2 / ((ℓ : ℝ) - 1))

open Classical in
/-- `S(t, z)`: the number of primes `p ≤ t` with `p ≡ 3 (mod 4)` and `ℓ ∤ p ^ 2 - 1` for every prime `ℓ` with
`5 ≤ ℓ < z`. -/
noncomputable def Ssifted (t z : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧
    ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → (ℓ : ℝ) < z → ¬ ℓ ∣ p ^ 2 - 1).card

/-- `li x = ∫_2^x dt / log t`. -/
noncomputable def li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- `E(x, q) = max_{2 ≤ y ≤ x} max_{(l, q) = 1} |π(y; q, l) - li y / φ(q)|` (Halberstam–Richert (3.41), (6.8)),
written as the supremum of these numbers over real `y ∈ [2, x]` and residues `0 ≤ l < q` prime to `q` (the set is
bounded; it is empty, and the value `0`, for `x < 2`). -/
noncomputable def Ebv (x : ℝ) (q : ℕ) : ℝ :=
  sSup ((fun yl : ℝ × ℕ => |(piAP yl.1 q yl.2 : ℝ) - li yl.1 / (Nat.totient q : ℝ)|) ''
    {yl : ℝ × ℕ | 2 ≤ yl.1 ∧ yl.1 ≤ x ∧ yl.2 < q ∧ Nat.Coprime yl.2 q})

/-! ## The sieve notation of Halberstam and Richert, Chapter 1 -/

open Classical in
/-- `S(𝒜; 𝔓, z) = #{a ∈ 𝒜 : (a, P(z)) = 1}` with `P(z) = ∏_{p < z, p ∈ 𝔓} p`: the number of elements of the
finite sequence (multiset) `𝒜` of integers divisible by no prime `p ∈ 𝔓` with `p < z`. -/
noncomputable def siftedCount (A : Multiset ℤ) (P : Set ℕ) (z : ℝ) : ℕ :=
  (A.filter fun a => ∀ p : ℕ, p.Prime → p ∈ P → (p : ℝ) < z → ¬ (p : ℤ) ∣ a).card

open Classical in
/-- `|𝒜_d|`: the number of elements of `𝒜` divisible by `d`. -/
noncomputable def multCount (A : Multiset ℤ) (d : ℕ) : ℕ :=
  (A.filter fun a => (d : ℤ) ∣ a).card

/-- The multiplicative function on squarefree integers with values `ω p` at primes: `ω(d) = ∏_{p ∣ d} ω(p)`. -/
noncomputable def omegaSq (ω : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, ω p

/-- `R_d = |𝒜_d| - (ω(d) / d) X`. -/
noncomputable def sieveRem (A : Multiset ℤ) (ω : ℕ → ℝ) (X : ℝ) (d : ℕ) : ℝ :=
  (multCount A d : ℝ) - omegaSq ω d / d * X

/-- `W(z) = ∏_{p < z} (1 - ω(p) / p)`, over all primes `p < z`. -/
noncomputable def sieveW (ω : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z), (1 - ω p / p)

/-- `(d, 𝔓̄) = 1`: every prime factor of `d` lies in `𝔓`. -/
def SupportedOn (P : Set ℕ) (d : ℕ) : Prop := ∀ p ∈ d.primeFactors, p ∈ P

/-- `ω(p) = 0` for every prime `p ∉ 𝔓`. -/
def VanishesOff (P : Set ℕ) (ω : ℕ → ℝ) : Prop := ∀ p : ℕ, p.Prime → p ∉ P → ω p = 0

/-- Condition `(Ω₁)`: `0 ≤ ω(p) / p ≤ 1 - 1 / A₁` for every prime `p`. -/
def Omega1 (ω : ℕ → ℝ) (A₁ : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → 0 ≤ ω p / p ∧ ω p / p ≤ 1 - 1 / A₁

open Classical in
/-- Condition `(Ω₂(κ))`: `∑_{w ≤ p < z} ω(p) log p / p ≤ κ log(z / w) + A₂` for `2 ≤ w ≤ z`. -/
def Omega2 (ω : ℕ → ℝ) (κ A₂ : ℝ) : Prop :=
  ∀ w z : ℝ, 2 ≤ w → w ≤ z →
    ∑ p ∈ (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        ω p * Real.log p / p ≤ κ * Real.log (z / w) + A₂

/-- Condition `(R₀)`: `|R_d| ≤ L (X log X / d + 1) A₀' ^ ν(d)` for squarefree `d` with `(d, 𝔓̄) = 1`, `ν(d)`
being the number of distinct prime factors of `d`. -/
def CondR0 (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L A₀' : ℝ) : Prop :=
  ∀ d : ℕ, Squarefree d → SupportedOn P d →
    |sieveRem A ω X d| ≤ L * (X * Real.log X / d + 1) * A₀' ^ d.primeFactors.card

open Classical in
/-- Condition `(R₁(κ, α))` at one value of `U`, with the constants `C₀` and `K` of that value:
`∑_{d < X ^ α log ^ {-C₀} X, (d, 𝔓̄) = 1} μ²(d) |R_d| ≤ K X / log ^ {κ + U} X`. -/
def CondR1 (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X κ α U C₀ K : ℝ) : Prop :=
  ∑ d ∈ (Finset.range ⌈X ^ α * Real.log X ^ (-C₀)⌉₊).filter
      (fun d : ℕ => (d : ℝ) < X ^ α * Real.log X ^ (-C₀) ∧ Squarefree d ∧ SupportedOn P d),
      |sieveRem A ω X d| ≤ K * X / Real.log X ^ (κ + U)

/-- The finite sequence `𝒜_t = (p ^ 2 - 1)_{p ≤ t, p ≡ 3 (mod 4)}`, `p` prime (Halberstam–Richert, Example 6, with
`F(m) = m ^ 2 - 1`, modulus `4` and class `3`), as a multiset of integers. -/
noncomputable def shiftedSeq (t : ℝ) : Multiset ℤ :=
  ((Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ p % 4 = 3).val.map fun p : ℕ => (p : ℤ) ^ 2 - 1

/-- The sieve function of `𝒜_t` at primes: `ω(ℓ) = 2ℓ / (ℓ - 1)` for `ℓ ≥ 5`, and `ω(2) = ω(3) = 0`. -/
noncomputable def omegaShifted (ℓ : ℕ) : ℝ := if 5 ≤ ℓ then 2 * (ℓ : ℝ) / ((ℓ : ℝ) - 1) else 0

/-! ## The family of Section 5 -/

/-- `Q_k`: the first `k` primes `ℓ ≥ 5` other than `61`. -/
noncomputable def Qk (k : ℕ) : Finset ℕ :=
  (Finset.range k).image (Nat.nth fun ℓ : ℕ => ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ≠ 61)

/-- `M_k = 24 ∏_{ℓ ∈ Q_k} ℓ`. -/
noncomputable def Mk (k : ℕ) : ℕ := 24 * ∏ ℓ ∈ Qk k, ℓ

/-- `c` represents a class of `𝒞_k`: `c` is prime to `M_k`, and `c ≡ 1 (mod 4)` or `c ≡ ±1 (mod ℓ)` for some
`ℓ ∈ Q_k` (a condition on `c` modulo `M_k`). -/
def InCk (k c : ℕ) : Prop :=
  Nat.Coprime c (Mk k) ∧ (c % 4 = 1 ∨ ∃ ℓ ∈ Qk k, c % ℓ = 1 ∨ c % ℓ = ℓ - 1)

/-- `𝒫_k`: the primes `p` with `p ∤ M_k`, `p ≠ 61` and `p mod M_k ∈ 𝒞_k`. -/
def Pk (k : ℕ) : Set ℕ := {p | p.Prime ∧ ¬ p ∣ Mk k ∧ p ≠ 61 ∧ InCk k p}

/-- `𝒩_k`: the positive integers all of whose prime factors lie in `𝒫_k` (so `1 ∈ 𝒩_k`). -/
def Nk (k : ℕ) : Set ℕ := {m | 0 < m ∧ ∀ p ∈ m.primeFactors, p ∈ Pk k}

/-- The class `a_k` modulo `M_k`: `c ≡ a_k (mod M_k)` means `c ≡ 13 (mod 24)` and `c ≡ -1 (mod ℓ)` for every
`ℓ ∈ Q_k` (by the Chinese remainder theorem this is one class modulo `M_k`). -/
def InAk (k c : ℕ) : Prop := c % 24 = 13 ∧ ∀ ℓ ∈ Qk k, c % ℓ = ℓ - 1

/-- `θ_k = (1/2) ∏_{ℓ ∈ Q_k} (1 - 2 / (ℓ - 1))`. -/
noncomputable def thetak (k : ℕ) : ℝ := (1 / 2) * ∏ ℓ ∈ Qk k, (1 - 2 / ((ℓ : ℝ) - 1))

/-- `δ_k = 1 - θ_k`. -/
noncomputable def deltak (k : ℕ) : ℝ := 1 - thetak k

/-! ## The parameters of Section 4.5 -/

/-- `λ = (log log x) ^ (1/3)`. -/
noncomputable def lam (x : ℝ) : ℝ := (Real.log (Real.log x)) ^ (1 / 3 : ℝ)

/-- `B = e ^ λ`. -/
noncomputable def Bpar (x : ℝ) : ℝ := Real.exp (lam x)

/-- `T = x ^ (1/3)`. -/
noncomputable def Tpar (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)

/-- `𝒬`: the primes `p` with `B < p ≤ T`, `p ≡ 3 (mod 4)` and `ℓ ∤ p ^ 2 - 1` for every prime `ℓ` with
`5 ≤ ℓ < B`. -/
def Qset (x : ℝ) : Set ℕ :=
  {p | p.Prime ∧ Bpar x < p ∧ (p : ℝ) ≤ Tpar x ∧ p % 4 = 3 ∧
    ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → (ℓ : ℝ) < Bpar x → ¬ ℓ ∣ p ^ 2 - 1}

end L2MinusVanishing
