/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `ABCarmichael`, Prove2Me definition d3a3e716-d2c8-5397-8cac-41e8d8a68f73
  https://prove2.me/api/v1/definitions/d3a3e716-d2c8-5397-8cac-41e8d8a68f73
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-22 20:30 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-22 20:30 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib

/-!
# (a, b)-Carmichael numbers: definitions

Definitions for the mission on V. Mele, *On a question of Alford, Granville and Pomerance* (2026):
Definition 1.1 ((a, b)-Carmichael numbers, `C_{a,b}(T)`, `C°_{a,b}(T)`), the statement GRH of Section 1.2,
Definition 1.5 (supplies `S(c, a, e; α)`), the sets `C_k` of Section 1.2, the `α`-Korselt numbers of Ghanmi
(Section 1.2), and the objects of the setting of Section 4.1 and of Section 6.2.
-/

namespace ABCarmichael

/-- **GRH** for Dirichlet `L`-functions: `L(s, χ) ≠ 0` for every Dirichlet character `χ` (the trivial character
modulo `1` included) and every `s` with `Re s > 1/2`, except at the pole `χ = 1`, `s = 1`. -/
def GRHStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    (1 / 2 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- `n` is an `(a, b)`-Carmichael number: a squarefree composite integer `n > 1` with `n ≠ b` such that `p - a`
divides `n - b` for every prime `p ∣ n`. Divisibility is in `ℤ`, where `0` divides only `0`. -/
def IsABCarmichael (a b : ℤ) (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ (n : ℤ) ≠ b ∧
    ∀ p ∈ n.primeFactors, ((p : ℤ) - a) ∣ ((n : ℤ) - b)

/-- `C_{a,b}(T)`: the number of `(a, b)`-Carmichael numbers `n ≤ T`. -/
noncomputable def count (a b : ℤ) (T : ℝ) : ℝ :=
  ({n : ℕ | IsABCarmichael a b n ∧ (n : ℝ) ≤ T}.ncard : ℝ)

/-- The number of `(a, b)`-Carmichael numbers `n ≤ T` with `gcd(n, m) = 1`. -/
noncomputable def countPrimeTo (a b m : ℤ) (T : ℝ) : ℝ :=
  ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n m.natAbs ∧ (n : ℝ) ≤ T}.ncard : ℝ)

/-- `C°_{a,b}(T)`: the number of `(a, b)`-Carmichael numbers `n ≤ T` that are prime to `b`. -/
noncomputable def countCoprime (a b : ℤ) (T : ℝ) : ℝ :=
  countPrimeTo a b b T

/-- `β₀ = e^{-1/5}/2 = 0.40936…`. -/
noncomputable def beta0 : ℝ :=
  Real.exp (-(1 / 5 : ℝ)) / 2

/-- Lichtman's exponent `15/(32√e) = 0.2843…`. -/
noncomputable def lichtmanExp : ℝ :=
  15 / (32 * Real.sqrt (Real.exp 1))

/-- `N_{c,a,e}(x; α)`: the number of primes `p` with `√x < p ≤ x`, every prime factor of `cp - a` at most `x^α`
(that is, `P⁺(cp - a) ≤ x^α`), and `gcd(cp - a, e) = 1`. -/
noncomputable def supplyCount (c : ℕ) (a : ℤ) (e : ℕ) (α x : ℝ) : ℕ :=
  {p : ℕ | p.Prime ∧ Real.sqrt x < p ∧ (p : ℝ) ≤ x ∧
    (∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) ∧
    Int.gcd ((c : ℤ) * p - a) e = 1}.ncard

/-- `S(c, a, e; α)`: `N_{c,a,e}(x; α) ≥ x^{1 - o(1)}` as `x → ∞`, that is, for every `ε > 0` and all large `x`,
`N_{c,a,e}(x; α) ≥ x^{1 - ε}`. -/
def Supply (c : ℕ) (a : ℤ) (e : ℕ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop, x ^ (1 - ε) ≤ (supplyCount c a e α x : ℝ)

/-- Ghanmi's `α`-Korselt numbers, for `α = α₁/α₂` in lowest terms with `α₂ ≥ 1` (here `α₁ = α.num`,
`α₂ = α.den`): integers `N > 1` with `N ≠ α` such that `α₂ p - α₁` divides `α₂ N - α₁` for every prime `p ∣ N`. -/
def IsKorseltNumber (α : ℚ) (N : ℕ) : Prop :=
  1 < N ∧ (N : ℚ) ≠ α ∧
    ∀ p ∈ N.primeFactors, ((α.den : ℤ) * p - α.num) ∣ ((α.den : ℤ) * N - α.num)

/-- The set `C_k` of Chen and Kim: squarefree integers `n > max(k, 0)` such that `p - 1` divides `n - k` for every
prime `p ∣ n`. -/
def IsGenCarmichael (k : ℤ) (n : ℕ) : Prop :=
  Squarefree n ∧ max k 0 < (n : ℤ) ∧ ∀ p ∈ n.primeFactors, ((p : ℤ) - 1) ∣ ((n : ℤ) - k)

/-! ### The setting of Section 4.1 -/

/-- A prime `p` is admissible (for `k₀` and a set `A` of residues modulo `k₀`) if `p ∤ k₀` and
`p mod k₀ ∈ A`. -/
def IsAdmissible (k₀ : ℕ) (A : Set (ZMod k₀)) (p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ k₀ ∧ ((p : ZMod k₀) ∈ A)

/-- The exceptional characters `𝒳`: primitive Dirichlet characters `χ` (given with their modulus, which is their
conductor) of conductor at most `D` with `|∑_{p ∈ 𝒫} χ(p)| ≥ η |𝒫|`. -/
def exceptionalChars (P : Finset ℕ) (D η : ℝ) : Set (Σ f : ℕ, DirichletCharacter ℂ f) :=
  {x | 1 ≤ x.1 ∧ (x.1 : ℝ) ≤ D ∧ x.2.IsPrimitive ∧
    η * (P.card : ℝ) ≤ ‖∑ p ∈ P, x.2 (p : ZMod x.1)‖}

/-- `ℙ[n_{B,K} ≡ g (mod m)]`, where `B` is a random subset of `P'` containing each element independently with
probability `ρ`, `K` is an independent random subset of `{1, …, k}` containing each index with probability `1/2`,
and `n_{B,K} = ∏_{p ∈ B} p · ∏_{j ∈ K} q_j`. -/
noncomputable def subsetProductProb {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) (m : ℕ) (g : ℤ) : ℝ :=
  ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
    if (((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod m) = (g : ZMod m) then
      ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k
    else 0

/-! ### The weight `h` of Section 6.2 -/

/-- The weight `h(d)` attached to `c, a, k₁, r`: with `w = |ac|` and `g₁ = gcd(cr - a, k₁)`,
`h(d) = 1/φ(lcm(d, k₁))` if `gcd(d, w) = 1` and `gcd(d, k₁) ∣ g₁`, and `h(d) = 0` otherwise. -/
noncomputable def hWeight (c : ℕ) (a : ℤ) (k₁ : ℕ) (r : ℤ) (d : ℕ) : ℝ :=
  if Nat.Coprime d ((c : ℤ) * a).natAbs ∧ Nat.gcd d k₁ ∣ Int.gcd ((c : ℤ) * r - a) k₁ then
    1 / (Nat.totient (Nat.lcm d k₁) : ℝ)
  else 0

end ABCarmichael
