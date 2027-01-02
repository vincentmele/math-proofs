/-
  Stage 1 of the existence chain (1 Jan 2027), standalone statement file: imports only Mathlib.

  Source: the paper, the existence half of the
  proof that a class satisfying Pomerance and Wagstaff's conditions contains base-`a` pseudoprimes.
  Stage 1 states three pieces that use only the accepted Lean of paper 242 (mission `LarsenShiftedCarmichael`):

  * `Prop101OddSqf`: Proposition 10.1 of the paper for an odd squarefree `n₁` ("one pseudoprime gives many");
  * `Prop74Odd`: Proposition 7.4 of the paper ("seeds for every modulus") for an odd `m`, squarefree or not;
    `Prop74` is the statement for every `m` and is NOT proved in stage 1 (even `m` is stage 2);
  * `Lemma78Trivial`: Lemma 7.8 of the paper with the trivial character `χ = 1` and `G` a positive odd integer.

  The definition `IsPseudoprime` is copied verbatim (name, body, docstring) from
  `PWStatement.lean` (source: C. Pomerance and S. S. Wagstaff, Jr., "Some thoughts on
  pseudoprimes", arXiv:2103.00679).  `carmichaelLambda` has the body of `carLam` of paper 242
  (`Definitions/Def_LarsenShiftedCarmichaelV3.lean`: "Carmichael's function `λ(n)`: the exponent of the group
  `(ℤ/nℤ)^×`").  All other definitions are new and quote the paper.
  Nothing here is proved; the proofs are in `PWExistOne.lean`, `PWExistOdd.lean` and `PWExistR1.lean`, each of
  which repeats this file after its import lines, byte for byte (the check is in `README.md`).
-/
import Mathlib

namespace PW

/-- PW, p. 1: "a pseudoprime base `a` is a composite number `n` with `aⁿ ≡ a (mod n)`", `a > 1`.
No condition `gcd(a, n) = 1` and no oddness of `n` is required (even and non-coprime `n` are allowed;
PW p. 2: "`n` is a base-`a` pseudoprime if and only if `ℓ_a(n_a) ∣ n - 1` and `n / n_a ∣ a`"). -/
def IsPseudoprime (a n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ a ^ n ≡ a [MOD n]

/-- Carmichael's function `λ(n)` (the paper, Notation; the body of `carLam` of paper 242): the exponent of the
group `(ℤ/nℤ)^×`. -/
noncomputable def carmichaelLambda (n : ℕ) : ℕ :=
  Monoid.exponent (ZMod n)ˣ

/-! ### Proposition 10.1 of the paper, for an odd squarefree `n₁` -/

/-- The paper, Proposition 10.1 (the part with `n₁` odd and squarefree, for which "the proof uses Theorem 7.1 with
`ℓ₀ = 2`, that is, [Mel, Theorem 1.5] alone"): "Let `a ≥ 2` and let `n₁ ≡ r (mod m)` be a base-`a` pseudoprime.
For every `ε > 0` and every `x ≥ x₀(ε, a, m, n₁)` there are more than `x^{1/108-ε}` base-`a` pseudoprimes
`n ≤ x` with `n ≡ r (mod m)` and `n₁ ∣ n`."  Here `m` is a positive integer, `x` is real, and the count is the
`ncard` of the set of those `n` (finite, as `n ≤ x`). -/
def Prop101OddSqf : Prop :=
  ∀ a m r n₁ : ℕ, 2 ≤ a → 0 < m → n₁ ≡ r [MOD m] → IsPseudoprime a n₁ → Odd n₁ → Squarefree n₁ →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ n₁ ∣ n ∧ IsPseudoprime a n}.ncard : ℝ)

/-! ### Proposition 7.4 of the paper -/

/-- The paper, Proposition 7.4: `e_m := gcd(m, 2)`. -/
def eM (m : ℕ) : ℕ := Nat.gcd m 2

/-- The paper, Proposition 7.4 ("seeds for every modulus"), the set counted: the squarefree `Π ≤ x`, prime to
`2 m q₀`, with `ω(Π) ≡ 2 (mod ℓ₀)`, such that every prime `p ∣ Π` satisfies `p ≡ a₀ (mod q₀)` and
`(p - 1)/e_m ∣ m Π - 1`.  (`ω` is `Finset.card` of `primeFactors`; the quotient `(p - 1)/e_m` is taken in `ℤ`,
and is exact for odd `p`.) -/
def Seeds74 (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (x : ℝ) : Set ℕ :=
  {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * m * q₀) ∧
    N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
    ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) / (eM m : ℤ) ∣ (m : ℤ) * N - 1}

/-- The paper, Proposition 7.4 for every positive `m` (NOT proved in stage 1): "Let `m` be a positive integer and
`e_m := gcd(m, 2)`.  Let `q₀` be a positive even integer, `a₀` an integer prime to `q₀` with `(a₀ - 1, q₀) = 2`,
and `ℓ₀` a positive integer.  For every `ε > 0` and every `x ≥ x₀(ε, m, q₀, a₀, ℓ₀)` there are more than
`x^{1/108-ε}` squarefree `Π ≤ x`, prime to `2 m q₀`, with `ω(Π) ≡ 2 (mod ℓ₀)`, such that every prime `p ∣ Π`
satisfies `p ≡ a₀ (mod q₀)` and `(p - 1)/e_m ∣ m Π - 1`." -/
def Prop74 : Prop :=
  ∀ (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ), 0 < m → 0 < q₀ → Even q₀ → Int.gcd a₀ q₀ = 1 →
    Int.gcd (a₀ - 1) q₀ = 2 → 0 < ℓ₀ →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ((Seeds74 m q₀ a₀ ℓ₀ x).ncard : ℝ)

/-- The part of `Prop74` with `m` odd (so `e_m = 1`), squarefree or not.  This is the statement proved in
stage 1. -/
def Prop74Odd : Prop :=
  ∀ (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ), 0 < m → Odd m → 0 < q₀ → Even q₀ → Int.gcd a₀ q₀ = 1 →
    Int.gcd (a₀ - 1) q₀ = 2 → 0 < ℓ₀ →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ((Seeds74 m q₀ a₀ ℓ₀ x).ncard : ℝ)

/-! ### Lemma 7.8 of the paper with the trivial character -/

/-- The hypothesis (R★) of the paper, Lemma 7.8 (with `χ = 1`, so the condition `χ(aᵢ) = 1` is empty): "there are
`k ≥ 2` and units `a₁, …, a_k` modulo `q` with `aᵢ ≡ 3 (mod 4)`, `aᵢ ≢ 1` modulo every odd prime of `q`,
`χ(aᵢ) = 1` and `a₁ ⋯ a_k ≡ α (mod q)`." -/
def RStar (q : ℕ) (α : ℤ) : Prop :=
  ∃ (k : ℕ) (u : Fin k → ℤ), 2 ≤ k ∧
    (∀ i, Int.gcd (u i) q = 1 ∧ u i ≡ 3 [ZMOD 4] ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (u i ≡ 1 [ZMOD ℓ])) ∧
    ∏ i, u i ≡ α [ZMOD q]

/-- The paper, Lemma 7.8, with `χ = 1` and `G` odd: "Let `q` be a positive integer with `4 ∣ q`, `α` a reduced class
modulo `q` and `G` a positive integer.  Suppose (R★).  Then there is a squarefree odd `P`, prime to `q`, with at
least two prime factors, all `≡ 3 (mod 4)`, none dividing `G`, (and with `χ(r) = 1` for every prime `r ∣ P`,
empty for `χ = 1`), such that `λ(P)/2` is odd and prime to `q` and to `GP`, `α⁻¹ P ≡ 1 (mod q)`, and `G P` is a
square modulo `λ(P)/2`."  Stage 1 proves it for `G` odd; the converse direction of the paper is not stated. -/
def Lemma78Trivial : Prop :=
  ∀ (q : ℕ) (α : ℤ) (G : ℕ), 0 < q → 4 ∣ q → Int.gcd α q = 1 → 0 < G → Odd G → RStar q α →
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ Nat.Coprime P q ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ G) ∧
      Odd (carmichaelLambda P / 2) ∧ Nat.Coprime (carmichaelLambda P / 2) q ∧
      Nat.Coprime (carmichaelLambda P / 2) (G * P) ∧
      (α : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((G * P : ℕ) : ZMod (carmichaelLambda P / 2)))

/-! ### Positive controls (the definitions are not vacuous) -/

/-- 341 = 11·31 is a base-2 pseudoprime (odd, squarefree, so it is an admissible `n₁` of `Prop101OddSqf`). -/
def Control_341 : Prop := IsPseudoprime 2 341 ∧ Odd 341 ∧ Squarefree 341

/-- (R★) holds for `q = 12`, `α = 1`: `k = 2`, `a₁ = a₂ = 11`. -/
def Control_RStar_12_1 : Prop := RStar 12 1

/-- (R★) fails for `q = 12`, `α = 5` (5 ≡ 1 mod 4 forces `k` even, and then the product is `≡ 1 mod 3`, but
`5 ≡ 2 mod 3`). -/
def Control_not_RStar_12_5 : Prop := ¬ RStar 12 5

/-- `carmichaelLambda` is not the constant zero: `λ(15) = 4`. -/
def Control_lambda_15 : Prop := carmichaelLambda 15 = 4

end PW
