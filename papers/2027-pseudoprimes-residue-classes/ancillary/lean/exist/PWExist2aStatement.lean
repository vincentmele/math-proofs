/-
  Stage 2a of the existence chain (1 Jan 2027), standalone statement file: imports only Mathlib.

  Source: the paper, the existence half of the
  proof that a class satisfying Pomerance and Wagstaff's conditions contains base-`a` pseudoprimes, and the notes on existence
  with its review (section "For the Lean agent").
  Stage 2a states, for the **odd classes** (`g = gcd(r, m)` odd) and the **covered bases** of the review of the notes on existence:

  * `LemmaZPlus`, `LemmaC`, `Lemma79Prime`: Lemma Z+, Lemma C and Lemma 7.9' of the notes on existence, which replace
    the paper's Chebotarev Lemma 7.9 in Step 1 of Theorems 8.1 and 8.2 for every base in `OddCovered`;
  * `Theorem17Covered`: Theorem 1.7 of the paper (Theorem `thm:odd`, proved in Section 8 as Theorems 8.1 and 8.2)
    with the hypothesis `OddCovered a` added;
  * `CorollaryOddCovered`: the printed conjecture of Pomerance and Wagstaff for every class with `g` odd, for
    the bases in `OddCovered`.

  The definitions `coprimePart`, `ell`, `IsPseudoprime`, `CondH`, `CondG`, `CondJacobi` and `PWConditions` are
  copied VERBATIM (names, bodies, docstrings) from `PWStatement.lean` (namespace `PW` there,
  `PW2a` here, because the proof file imports the stage-1 modules, which declare `PW.IsPseudoprime`).  The new
  definitions quote the paper and the review of the notes on existence.  Nothing here is proved; the proofs are in `PWExist2a.lean`, which repeats this
  file after its import lines, byte for byte (`check-copy-2a.sh`).
-/
import Mathlib

namespace PW2a

/-- PW, p. 2 (arXiv v1): "If a, n are positive integers, not necessarily coprime, let `n_a` denote the
largest divisor of `n` coprime to `a`."  Defined literally as the largest element of the set of
divisors of `n` that are coprime to `a` (for `n = 0` this is `0`; it is never used there). -/
def coprimePart (a n : ℕ) : ℕ :=
  ((Nat.divisors n).filter (fun d => Nat.Coprime d a)).sup id

/-- PW, p. 2: "For positive coprime integers `a, n` let `ℓ_a(n)` denote the order of `a (mod n)` in
`(ℤ/nℤ)^*`."  Formalised as the multiplicative order of the residue `a` in the monoid `ZMod n`; for
`a` coprime to `n` (the only case used) this is the order in the unit group. -/
noncomputable def ell (a n : ℕ) : ℕ := orderOf (a : ZMod n)

/-- PW, p. 1: "a pseudoprime base `a` is a composite number `n` with `aⁿ ≡ a (mod n)`", `a > 1`.
No condition `gcd(a, n) = 1` and no oddness of `n` is required (even and non-coprime `n` are allowed;
PW p. 2: "`n` is a base-`a` pseudoprime if and only if `ℓ_a(n_a) ∣ n - 1` and `n / n_a ∣ a`"). -/
def IsPseudoprime (a n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ a ^ n ≡ a [MOD n]

/-- PW (1.1), first half (p. 54; arXiv p. 2): with `g = gcd(r, m)` and `h = gcd(ℓ_a(g_a), m)`,
"`h ∣ r - 1`".  The divisibility is read in `ℤ` so that `r = 0` is not truncated. -/
def CondH (a r m : ℕ) : Prop :=
  ((Nat.gcd (ell a (coprimePart a (Nat.gcd r m))) m : ℕ) : ℤ) ∣ (r : ℤ) - 1

/-- PW (1.1), second half: "`g / g_a ∣ a`". -/
def CondG (a r m : ℕ) : Prop :=
  Nat.gcd r m / coprimePart a (Nat.gcd r m) ∣ a

/-- PW p. 55 (arXiv p. 2): "if `g` is even, the residue class `r (mod m)` must contain some integer
`k` with the Jacobi symbol `(a / k_{2a}) = 1`."  `k` ranges over positive integers (`k_{2a}` is
defined by PW for positive integers; a witness over a larger range would only weaken the condition,
and the witnesses used below are positive).  The reading "every `k`" is not meant: it would make PW's
necessity lemma false (286 is a base-3 pseudoprime in the class 2 mod 4, while `k = 10` has
`(3 / 5) = -1`). -/
def CondJacobi (a r m : ℕ) : Prop :=
  Even (Nat.gcd r m) →
    ∃ k : ℕ, 0 < k ∧ k ≡ r [MOD m] ∧ jacobiSym (a : ℤ) (coprimePart (2 * a) k) = 1

/-- PW's three necessary conditions (the "conditions (1.1)", with the Jacobi condition), for a base
`a`, a residue `r` and a modulus `m`. -/
def PWConditions (a r m : ℕ) : Prop :=
  CondH a r m ∧ CondG a r m ∧ CondJacobi a r m

/-! ### Lemma Z+ and Lemma C of the notes on existence (section 2.2), reviewed (checks A1, A7 of the review of the notes on existence) -/

/-- The notes on existence, Lemma Z+ (the review of the notes on existence, item 1): let `b ≥ 2`, `k ≥ 5` prime, `p` prime.
If `k ∤ b - 1` and `p ∣ Φ_k(b) = 1 + b + ⋯ + b^{k-1}`, then `ℓ_b(p) = k` and `p ≡ 1 (mod k)`.  If `k ∤ b + 1`
and `p ∣ Φ_{2k}(b) = Φ_k(-b) = Σ_{i<k} (-b)^i`, then `ℓ_b(p) = 2k` and `p ≡ 1 (mod 2k)`.  (`ℓ_b(p)` is
`orderOf (b : ZMod p)`.) -/
def LemmaZPlus : Prop :=
  ∀ b k p : ℕ, 2 ≤ b → k.Prime → 5 ≤ k → p.Prime →
    (¬ k ∣ b - 1 → p ∣ ∑ i ∈ Finset.range k, b ^ i → orderOf (b : ZMod p) = k ∧ p % k = 1) ∧
    (¬ k ∣ b + 1 → (p : ℤ) ∣ ∑ i ∈ Finset.range k, (-(b : ℤ)) ^ i →
      orderOf (b : ZMod p) = 2 * k ∧ p % (2 * k) = 1)

/-- The notes on existence, Lemma C (the review of the notes on existence, item 2): for a prime `k ≥ 5` and an integer `b`,
`Φ_k(b) = Σ_{i<k} b^i` is `≡ 1, k, 3, 1 (mod 4)` for `b ≡ 0, 1, 2, 3 (mod 4)` and `≡ 1, k, 1 (mod 3)` for
`b ≡ 0, 1, 2 (mod 3)`. -/
def LemmaC : Prop :=
  ∀ k : ℕ, k.Prime → 5 ≤ k → ∀ b : ℤ,
    ((∑ i ∈ Finset.range k, b ^ i) % 4 =
      if b % 4 = 0 then 1 else if b % 4 = 1 then (k : ℤ) % 4 else if b % 4 = 2 then 3 else 1) ∧
    ((∑ i ∈ Finset.range k, b ^ i) % 3 = if b % 3 = 1 then (k : ℤ) % 3 else 1)

/-- The notes on existence, Lemma 7.9' (the review of the notes on existence, item 3), the elementary replacement of the paper's Lemma 7.9 (Chebotarev) in
Step 1 of Theorems 8.1 and 8.2.  For `2 ≤ b`, `0 < e`, `a = b^e`, `b ≢ 0 (mod 12)` and every `N`, there are
primes `k > N`, `k ≥ 5`, and `p ≡ 5 or 7 (mod 12)` with `p ≡ 1 (mod k)` (so `p > N`), `p ∤ 6a`, and
`ℓ_a(p) ∈ {k, 2k}`; and `ℓ_a(p) = k` if `b ≢ 0, 3, 8, 11 (mod 12)`, or if `e` is even and
`b ≢ 0, 1, 4, 9 (mod 12)`.  ("Good" `b` are those with `b mod 12 ∉ {0, 3, 8, 11}`; `-b` is good iff
`b mod 12 ∉ {0, 1, 4, 9}`.) -/
def Lemma79Prime : Prop :=
  ∀ b e a N : ℕ, 2 ≤ b → 0 < e → a = b ^ e → b % 12 ≠ 0 →
    ∃ k p : ℕ, k.Prime ∧ p.Prime ∧ N < k ∧ 5 ≤ k ∧ (p % 12 = 5 ∨ p % 12 = 7) ∧ p % k = 1 ∧
      ¬ p ∣ 6 * a ∧ (orderOf (a : ZMod p) = k ∨ orderOf (a : ZMod p) = 2 * k) ∧
      (((b % 12 ≠ 0 ∧ b % 12 ≠ 3 ∧ b % 12 ≠ 8 ∧ b % 12 ≠ 11) ∨
        (Even e ∧ b % 12 ≠ 0 ∧ b % 12 ≠ 1 ∧ b % 12 ≠ 4 ∧ b % 12 ≠ 9)) →
        orderOf (a : ZMod p) = k)

/-! ### The covered bases and Theorem 1.7 of the paper -/

/-- the review of the notes on existence, item 4: `a` is *odd-covered* if `a = b^e` with `b ≥ 2`, `e ≥ 1` and
`b ≢ 0 (mod 12)`.  This is equivalent to "the primitive root `b₀` of `a` is `≢ 0 (mod 12)`", and it holds
whenever `12 ∤ a`.  For these bases Lemma 7.9' replaces Chebotarev's theorem in the odd classes (91,699 of the
99,999 bases `2 ≤ a ≤ 10^5`, check B3 of the review of the notes on existence). -/
def OddCovered (a : ℕ) : Prop :=
  ∃ b e : ℕ, 2 ≤ b ∧ 0 < e ∧ b ^ e = a ∧ b % 12 ≠ 0

/-- The paper, Theorem 1.7 (`thm:odd`), with the hypothesis `OddCovered a` added: "Let `a ≥ 2` and let `r mod m` be a
class with `g` odd that satisfies (i) and (ii).  Then for every `ε > 0` and every `x ≥ x₀(ε, a, r, m)` there are
more than `x^{1/108-ε}` base-`a` pseudoprimes `n ≤ x` with `n ≡ r (mod m)`, all of them odd."  (i) is `CondH`,
(ii) is `CondG`; `m` is a positive integer and `x` is real; the count is the `ncard` of the set of those `n`
(finite, as `n ≤ x`); "all of them odd" is the conjunct `Odd n` of the set counted. -/
def Theorem17Covered : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → OddCovered a → ¬ Even (Nat.gcd r m) → CondH a r m → CondG a r m →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n}.ncard : ℝ)

/-- The paper, Theorem 1.7 for the printed conjecture (the paper, §1, after Theorem 1.7: "For `g` odd, (iii) is empty, so
Theorem 1.7 proves the conjecture of Pomerance and Wagstaff ... for every class with `g` odd and every base"),
for the bases in `OddCovered`: every class `r mod m` with `g` odd that satisfies PW's conditions contains
infinitely many base-`a` pseudoprimes. -/
def CorollaryOddCovered : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → OddCovered a → ¬ Even (Nat.gcd r m) → PWConditions a r m →
    {n : ℕ | n ≡ r [MOD m] ∧ IsPseudoprime a n}.Infinite

/-! ### Controls (the definitions are not vacuous, and the negative ones must fail) -/

/-- 341 = 11·31 is a base-2 pseudoprime. -/
def Control_341 : Prop := IsPseudoprime 2 341

/-- `a = 2 = 2^1` is odd-covered (`b = 2`, `2 % 12 = 2`). -/
def Control_OddCovered_2 : Prop := OddCovered 2

/-- `a = 12` is not odd-covered: its only representations `b^e` are `12^1`, and `12 % 12 = 0`. -/
def Control_not_OddCovered_12 : Prop := ¬ OddCovered 12

/-- `a = 144 = 12^2` is not odd-covered either (`144 = 12^2 = 144^1`, both roots `≡ 0 mod 12`). -/
def Control_not_OddCovered_144 : Prop := ¬ OddCovered 144

/-- The hypotheses of `Theorem17Covered` are satisfiable: `a = 2`, the class `15 mod 36` of the paper (p. 22:
`g = 3`, `ℓ_2(3) = 2`, `h = 2`), `g` odd, (i) and (ii). -/
def Control_hyp_2_15_36 : Prop :=
  OddCovered 2 ∧ ¬ Even (Nat.gcd 15 36) ∧ CondH 2 15 36 ∧ CondG 2 15 36

/-- A negative control for the hypotheses (PW's own example `a = 2, r = 15, m = 20` fails `h ∣ r - 1`:
`g = 5`, `h = 4`), copied from `Control_fail_15_20` of `PWDisproof.lean`. -/
def Control_fail_15_20 : Prop := ¬ CondH 2 15 20

/-- A negative control for Lemma Z+: for `k ∣ b - 1` the conclusion fails.  `5 ∣ Φ_5(11) = 16105` and
`11 ≡ 1 (mod 5)`, so `ℓ_11(5) = 1 ≠ 5`. -/
def Control_ZPlus_k_dvd : Prop :=
  5 ∣ ∑ i ∈ Finset.range 5, 11 ^ i ∧ orderOf ((11 : ℕ) : ZMod 5) = 1

/-- A control for Lemma C: `Φ_5(2) = 31 ≡ 7 (mod 12)` (`b = 2`: `≡ 3 mod 4`, `≡ 1 mod 3`), the value 7 that
Lemma 7.9' uses; and `Φ_5(0) = 1`, `Φ_5(1) = 5`. -/
def Control_C : Prop :=
  (∑ i ∈ Finset.range 5, (2 : ℤ) ^ i) % 12 = 7 ∧ (∑ i ∈ Finset.range 5, (0 : ℤ) ^ i) = 1 ∧
    (∑ i ∈ Finset.range 5, (1 : ℤ) ^ i) = 5

end PW2a
