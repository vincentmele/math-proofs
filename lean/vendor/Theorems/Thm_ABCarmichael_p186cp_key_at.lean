/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cp_key_at`, Prove2Me theorem e267d558-23b4-51f1-ab1e-26937b2b7178
  https://prove2.me/theorems/e267d558-23b4-51f1-ab1e-26937b2b7178
Statement by vincentmele, published 2026-12-23 04:43 UTC.
Proof used: accepted submission e3703433-2031-4288-a856-621acf503471 by vincentmele,
  submitted 2026-12-23 04:59 UTC, accepted 2026-12-23 05:02 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cp_key_at.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cp_key_at`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_key_at
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_key_at (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ) (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (M₀ : ℕ) (hM₀ : 1 ≤ M₀) (hM₀uv : Nat.Coprime M₀ (u * v).natAbs) (B₀ : ℝ) (hB₀ : 1 ≤ B₀)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (e e₁ C X₀ CL : ℝ) (he : 0 < e) (he₁ : 0 < e₁)
    (he₁8 : e₁ ≤ 1 / 8) (hC : 1 ≤ C) (hCL : 0 ≤ CL)
    (heng : (∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D : ℝ, X ≤ D →
    10 ^ 4 * C * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    3 / 2 * (15 * X / ((1 / 3 : ℝ) ^ 2 * P.card * Real.log X)) * (0.71 : ℝ) ^ k ≤ 1 / 8 →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → (∀ j, qs j ∉ P') →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      Real.log (8 * D) ≤
        ρ * (1 - ρ) * ((P'.card : ℝ) - (1 / 3 : ℝ) * P.card - ((P \ P').card : ℝ)) →
      Nat.gcd L' k₀ = 1 →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        3 / (4 * (Nat.totient L' : ℝ)) ≤ subsetProductProb P' qs ρ L' g))
    (x : ℝ) (hF : (X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
  B₀ + ((u * v).natAbs : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
  (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
  4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
  ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log x ∧
  18 * (Real.log x) ^ 3 * (u * v).natAbs ≤ x ∧
  (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
    Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1))) ≤ (CL + 1) * x ^ α) ∧
  (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
    10 ^ 4 * C * (Nat.totient (u * v).natAbs : ℝ) *
      (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * (u * v).natAbs)) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
  ((Real.log x) ^ (-(1 : ℝ) / 3)) ≤ 1 / 2 ∧ ((Real.log x) ^ (-(1 : ℝ) / 3)) ≤ e / 12 ∧
  4 ≤ x ^ α * Real.log x ∧
  ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ ((Real.log x) ^ (-(1 : ℝ) / 3)) * (x ^ α * Real.log x) ∧
  48 * ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ (1 - e₁) ∧ 8 * (x ^ α * Real.log x) ≤ x ^ (1 - e₁) ∧
  Real.log 8 + (CL + 1) * x ^ α ≤ x ^ α * Real.log x / 4 ∧
  Real.log 8 + (CL + 1) * x ^ α ≤ (((Real.log x) ^ (-(1 : ℝ) / 3))) ^ 2 * (x ^ α * Real.log x) / 3 ∧
  (1 - α - e / 2) * Real.log x ≤
    Real.log (x ^ (1 - e₁) / 2 / (2 * (x ^ α * Real.log x))) ∧
  Real.log 2 + (CL + 1) * x ^ α ≤ e / 4 * (x ^ α * Real.log x) * Real.log x))
    (hsup : x ^ (1 - e₁) ≤ (supplyCount c a (u * v).natAbs α x : ℝ))
    (hlcm : ∀ P : Finset ℕ, (∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ (p : ℝ) ≤ x ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) →
      Real.log (P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs) : ℕ) ≤ CL * x ^ α) :
    (x ^ ((1 + 2 * ((Real.log x) ^ (-(1 : ℝ) / 3))) * (⌈x ^ α * Real.log x⌉₊ : ℝ))) ^ (1 - α - e) ≤
      ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ x ^ ((1 + 2 * ((Real.log x) ^ (-(1 : ℝ) / 3))) * (⌈x ^ α * Real.log x⌉₊ : ℝ)) ∧
        2 ≤ n.primeFactors.card ∧
        ∀ p ∈ n.primeFactors, B₀ < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
          ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_key_at

end ABCarmichael
