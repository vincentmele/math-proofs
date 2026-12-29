/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `ABCarmichaelOmega`, Prove2Me definition f3d57d10-df85-527e-8370-b72a3ccc63fe
  https://prove2.me/api/v1/definitions/f3d57d10-df85-527e-8370-b72a3ccc63fe
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-25 00:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-25 00:25 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael

/-!
# (a, b)-Carmichael numbers with a prescribed number of prime factors: definitions

This file imports the definition bundle `ABCarmichael` (`IsABCarmichael`, `GRHStatement`, `supplyCount`, `Supply`,
`IsAdmissible`, `exceptionalChars`, `subsetProductProb`, ...) and redefines none of it.

Conventions:
* In `ℤ`, `0 ∣ t ↔ t = 0` ("0 divides only 0").
* The least common multiple of `M₀` and `|c p - a|` is `Nat.lcm M₀ (c p - a).natAbs`; it is `0` exactly when `c p = a`.
* Real powers `x ^ α` are `Real.rpow`.
* Probabilities are finite weighted sums over powersets.
-/

namespace ABCarmichaelOmega

/-- `e(θ) = exp(2πiθ)`. -/
noncomputable def phase (θ : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))

/-- The set `𝒩_R(x; c, a, u, v, M₀)` of positive integers `n` such that
1. `n` is squarefree and has exactly `R` prime factors;
2. every prime `p ∣ n` satisfies `√x < p ≤ x`;
3. every prime `p ∣ n` satisfies `gcd(cp − a, uv) = 1`;
4. every prime `p ∣ n` satisfies `lcm(M₀, cp − a) ∣ vn − u` (divisibility in `ℤ`).
`Squarefree 0` is false, so `0` is excluded; `n = 1` belongs to the set exactly when `R = 0`. The statements that use
this set assume `c ≥ 1`, `a, u, v ≠ 0`, `M₀ ≥ 1`. The set is finite: its elements are products of `R` distinct primes
`≤ x`. -/
def exactOmegaSet (c : ℕ) (a u v : ℤ) (M₀ : ℕ) (x : ℝ) (R : ℕ) : Set ℕ :=
  {n : ℕ | Squarefree n ∧ n.primeFactors.card = R ∧
    ∀ p ∈ n.primeFactors, Real.sqrt x < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
      Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
      ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}

/-- The number of `(a, b)`-Carmichael numbers `n ≤ T` with `gcd(n, 2ab) = 1` and exactly `R` prime factors
(an `(a, b)`-Carmichael number is squarefree, so this is `ω(n) = Ω(n) = R`). The set is finite because `n ≤ T`. -/
noncomputable def countExact (a b : ℤ) (T : ℝ) (R : ℕ) : ℝ :=
  ({n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
    n.primeFactors.card = R ∧ (n : ℝ) ≤ T}.ncard : ℝ)

/-- The sum of `ρ^|B| (1 − ρ)^(|P'| − |B|) 2^(−k)` over the pairs `(B, K)` with `B ⊆ P'`, `K` a set of indices in
`Fin k`, `n_{B,K} = ∏_{p ∈ B} p · ∏_{j ∈ K} qs j ≡ g (mod L)` (equality in `ZMod L`) and `|B| + |K| = R`. The
definition puts no condition on `ρ`. For `0 ≤ ρ ≤ 1` it is the probability `ℙ[n_{B,K} ≡ g (mod L) and |B| + |K| = R]`,
where `B` is a random subset of `P'` containing each element independently with probability `ρ` and `K` is an
independent random subset of `Fin k` containing each index with probability `1/2`. It is
`ABCarmichael.subsetProductProb` with the condition on `|B| + |K|` added. -/
noncomputable def subsetProductSizeProb {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) (L : ℕ) (g : ℤ)
    (R : ℕ) : ℝ :=
  ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
    if ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod L) = (g : ZMod L)) ∧ B.card + K.card = R then
      ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k
    else 0

/-- `Φ_χ(θ) = ∏_{p ∈ P} |1 − ρ + ρ χ(p) e(θ)|`, for a character `χ` given as a pair (modulus `f`, Dirichlet
character modulo `f`), as in `ABCarmichael.exceptionalChars`. Here `χ(p)` is the value of the character at the class
of `p` in `ZMod f`; it is `0` exactly when that class is not a unit, that is when `gcd(p, f) ≠ 1`. -/
noncomputable def poolWeight (P : Finset ℕ) (ρ : ℝ) (χ : Σ f : ℕ, DirichletCharacter ℂ f) (θ : ℝ) : ℝ :=
  ∏ p ∈ P, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * χ.2 (p : ZMod χ.1) * phase θ‖

end ABCarmichaelOmega
