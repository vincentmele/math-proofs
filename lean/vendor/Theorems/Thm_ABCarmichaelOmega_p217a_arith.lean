/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217a_arith`, Prove2Me theorem 5c7ff860-d813-5b32-a69f-c5c1b40abcb2
  https://prove2.me/theorems/5c7ff860-d813-5b32-a69f-c5c1b40abcb2
Statement by vincentmele, published 2026-12-25 04:34 UTC.
Proof used: accepted submission 8e680699-a3f2-479d-abd6-e0a4e03edaab by vincentmele,
  submitted 2026-12-25 04:44 UTC, accepted 2026-12-25 04:45 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217a_arith.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217a_arith`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217a_arith
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217a_arith (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ) (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (M₀ : ℕ) (hM₀ : 1 ≤ M₀) (hM₀uv : Nat.Coprime M₀ (u * v).natAbs)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (η : ℝ) (e₁ C X₀ CL : ℝ) (he₁ : 0 < e₁)
    (hC : 1 ≤ C) (hCL : 0 ≤ CL)
    (heng : ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D : ℝ, X ≤ D →
    10 ^ 4 * C * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∀ n' m : ℕ, 1 ≤ m → 4 * m ≤ n' → n' ≤ P.card →
    ((1 - 2 * ((m : ℝ) / n')) ^ (P.card - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ k * (15 * X / ((1 / 3 : ℝ) ^ 2 * P.card * Real.log X)) *
        Real.sqrt (Real.pi / (6 * m))) ≤ 1 / (40 * ((k : ℝ) + 1) * Real.sqrt m) →
    40 * ((k : ℝ) + 1) * D * Real.sqrt m *
      Real.exp (-(((m : ℝ) / n') * (1 - (m : ℝ) / n') *
        ((n' : ℝ) - (1 / 3 : ℝ) * P.card - ((P.card - n' : ℕ) : ℝ)))) ≤ 1 →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → P'.card = n' → (∀ j, qs j ∉ P') →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      Nat.gcd L' k₀ = 1 →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) ≤
          subsetProductSizeProb P' qs ((m : ℝ) / n') L' g (m + k / 2))
    (x : ℝ) (hF : (X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
      ((u * v).natAbs : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
      (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
      4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
      ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log x ∧
      18 * (Real.log x) ^ 3 * ((u * v).natAbs : ℝ) ≤ x ∧
      (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
        Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ (⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1)) ≤ (CL + 1) * x ^ α) ∧
      (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
        10 ^ 4 * C * (Nat.totient (u * v).natAbs : ℝ) *
          (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * ((u * v).natAbs : ℝ))) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
      (∀ N : ℝ, x ^ (1 - e₁) ≤ N →
        60 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1) * (135 * x / (N * Real.log x)) * (0.71 : ℝ) ^ (⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1) ≤ 1) ∧
      4 ≤ x ^ α * Real.log x ∧
      2 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ α * Real.log x ∧
      36 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ (1 - e₁) ∧
      4 * x ^ (1 - η) ≤ x ^ (1 - e₁) / 2 ∧
      16 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) * x ^ (1 - η) ≤ 0.09 * x ^ (1 - e₁) ∧
      Real.log (40 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1)) + (CL + 1) * x ^ α + 1 ≤ x ^ α * Real.log x / 16))
    (hsup : x ^ (1 - e₁) ≤ (supplyCount c a (u * v).natAbs α x : ℝ))
    (hlcm : ∀ P : Finset ℕ, (∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ (p : ℝ) ≤ x ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) →
      Real.log (P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs) : ℕ) ≤ CL * x ^ α)
    (R k m n' : ℕ) (hk : k = ⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1)
    (hm : m = R - k / 2) (hn' : n' + 4 * k = supplyCount c a (u * v).natAbs α x)
    (hR1 : x ^ α * Real.log x ≤ R) (hR2 : (R : ℝ) ≤ x ^ (1 - η)) :
    ∃ (P' : Finset ℕ) (qs : Fin k → ℕ) (L' : ℕ) (g : ℤ),
      P'.card = n' ∧ Function.Injective qs ∧ (∀ p ∈ P', p.Prime) ∧ (∀ j, (qs j).Prime) ∧
      (∀ j, qs j ∉ P') ∧
      (∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) →
        Real.sqrt x < r ∧ (r : ℝ) ≤ x ∧ Int.gcd ((c : ℤ) * r - a) (u * v) = 1 ∧
          ((c : ℤ) * r - a) ∣ (L' : ℤ)) ∧
      M₀ ∣ L' ∧ (L' : ℤ) ∣ v * g - u ∧ 1 ≤ L' ∧ Real.log L' ≤ (CL + 1) * x ^ α ∧
      1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) ≤
        subsetProductSizeProb P' qs ((m : ℝ) / n') L' g (m + k / 2) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217a_arith

end ABCarmichaelOmega
