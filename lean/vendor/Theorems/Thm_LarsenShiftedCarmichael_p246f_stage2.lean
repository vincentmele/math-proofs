/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_stage2`, Prove2Me theorem 7d324dee-5470-58d0-8e03-b80da7be3eb0
  https://prove2.me/theorems/7d324dee-5470-58d0-8e03-b80da7be3eb0
Statement by vincentmele, published 2026-12-30 04:56 UTC.
Proof used: accepted submission 7c915b2c-17d8-4750-92f8-2c12f778ac87 by vincentmele,
  submitted 2026-12-30 05:36 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_stage2.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:56 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_stage2`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_stage2

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_stage2 (a b : ℤ) (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hm : 0 < m) (hmo : Odd m) (hms : Squarefree m) (hbm : Int.gcd b m = 1) (hE : ¬ InE (b * m))
    (hq₀ : 0 < q₀) (hq₀e : Even q₀) (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2)
    (hℓ₀ : 0 < ℓ₀) (hpar : a = -1 → Even ℓ₀)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (T n : ℕ) (hT : 2 ≤ T) (hn : n = 400) (c : ℝ) (hc : 0 < c) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ) (Q₁ Q₂ K₁ K₂ : Finset ℕ) (dstar₁ dstar₂ : ℕ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ y / (2 ^ 6 * Real.log y ^ 10) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧ q % 4 = 3 ∧
        Odd (orderOf ((b * m : ℤ) : ZMod q)) ∧ Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧
        1 ≤ ((q - 1) / 2).primeFactors.card ∧ ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ)) →
      Disjoint Q₁ Q₂ → (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) →
      y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21 ≤ (Q₁.card : ℝ) → y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21 ≤ (Q₂.card : ℝ) →
      (Q₁.card : ℝ) + Q₂.card ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 20 →
      (((Q₁ ∪ Q₂).biUnion fun q => ((q - 1) / 2).primeFactors).card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι) →
      (∀ p : ℕ, p.Prime → (((Q₁ ∪ Q₂).filter fun q => p ∣ (q - 1) / 2).card : ℝ) ≤ y ^ (1 / 18 - 3 * ι)) →
      2 * w < Q₁.card → 2 * w < Q₂.card →
      c * x / (Real.log x * Real.log (Real.log x)) ≤ (K₁.card : ℝ) →
      (∀ k ∈ K₁, x / Real.log x ^ 3 ≤ k ∧ (k : ℝ) ≤ x ∧ Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
        (((dstar₁ * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀]) ∧
        (∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 →
          (∀ r : ℕ, r.Prime → Real.log x / Real.log (Real.log x) ^ 3 ≤ (r : ℝ) → (r : ℝ) ≤ Real.log x * Real.log (Real.log x) ^ 3 → ¬ r ∣ ℓ - 1) ∧
          ¬ 2 ^ T ∣ ℓ - 1 ∧ ∀ r ∈ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors, r ≠ 2 → ¬ r ∣ ℓ - 1) ∧
        (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) / (Real.log x * Real.log (Real.log x)) ≤ ((((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar₁ [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) ∧
        ∀ C : Finset ℕ, C ⊆ (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar₁ [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).image (fun d => (((d * k : ℕ) : ℤ) + a).natAbs) → (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar₁ [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card ≤ 2 * C.card →
          ∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₂, q), χ ≠ 1 → Odd (orderOf χ) →
            (((C.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℕ) : ℝ) ≤ (C.card : ℝ) / 4) →
      c * x / (Real.log x * Real.log (Real.log x)) ≤ (K₂.card : ℝ) →
      (∀ k ∈ K₂, x / Real.log x ^ 3 ≤ k ∧ (k : ℝ) ≤ x ∧ Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
        (((dstar₂ * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀]) ∧
        (∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 →
          (∀ r : ℕ, r.Prime → Real.log x / Real.log (Real.log x) ^ 3 ≤ (r : ℝ) → (r : ℝ) ≤ Real.log x * Real.log (Real.log x) ^ 3 → ¬ r ∣ ℓ - 1) ∧
          ¬ 2 ^ T ∣ ℓ - 1 ∧ ∀ r ∈ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors, r ≠ 2 → ¬ r ∣ ℓ - 1) ∧
        (((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d => d.primeFactors.card = w).card : ℝ) / (Real.log x * Real.log (Real.log x)) ≤ ((((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar₂ [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) ∧
        ∀ C : Finset ℕ, C ⊆ (((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar₂ [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).image (fun d => (((d * k : ℕ) : ℤ) + a).natAbs) → (((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar₂ [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card ≤ 2 * C.card →
          ∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₁, q), χ ≠ 1 → Odd (orderOf χ) →
            (((C.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₁, q)) = 1).card : ℕ) : ℝ) ≤ (C.card : ℝ) / 4) →
      ∃ (L₁ L₂ k₁ k₂ τ mo₁ mo₂ : ℕ) (C₁ C₂ A₁ A₂ : Finset ℕ),
        0 < L₁ ∧ 0 < L₂ ∧ Nat.Coprime L₁ L₂ ∧ ¬ 4 ∣ carLam (L₁ * L₂) ∧
        y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log (carLam (L₁ * L₂)) ∧
        Real.log (carLam (L₁ * L₂)) ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y ∧
        Real.log ((L₁ * L₂ : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) ∧
        0 < k₁ ∧ 0 < k₂ ∧ (k₁ : ℝ) ≤ x ∧ (k₂ : ℝ) ≤ x ∧
        Nat.Coprime k₁ (L₁ * L₂) ∧ Nat.Coprime k₂ (L₁ * L₂) ∧
        (∀ r ∈ (Nat.totient (L₁ * L₂)).primeFactors, r ≠ 2 →
          ¬ r ∣ Nat.totient k₁ * ℓ₀ ∧ ¬ r ∣ Nat.totient k₂ * ℓ₀) ∧
        2 ^ padicValNat 2 (Nat.totient k₁) ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) ∧ 2 ^ padicValNat 2 (Nat.totient k₂) ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) ∧
        ((b.natAbs + m + q₀ + 2 : ℕ) : ℝ) < x ∧ 16 ≤ y ∧ y ≤ x ∧
        Disjoint C₁ C₂ ∧
        (∀ p ∈ C₁, p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
          (∃ d : ℕ, d ∣ L₁ ∧ (p : ℤ) = d * k₁ + a) ∧ Nat.Coprime p (L₁ * L₂) ∧ Nat.Coprime p k₂) ∧
        (∀ p ∈ C₂, p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
          (∃ d : ℕ, d ∣ L₂ ∧ (p : ℤ) = d * k₂ + a) ∧ Nat.Coprime p (L₁ * L₂) ∧ Nat.Coprime p k₁) ∧
        ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₁.card : ℝ) * (Real.log x * Real.log (Real.log x)) ∧
        ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₂.card : ℝ) * (Real.log x * Real.log (Real.log x)) ∧
        Real.log (C₁.card : ℝ) ≤ y ∧ Real.log (C₂.card : ℝ) ≤ y ∧
        (∀ s : ℕ, s.Prime → 3 ≤ s → (s : ℝ) < Real.log x * Real.log (Real.log x) ^ 3 → ∀ χ : DirichletCharacter ℂ k₂, χ ≠ 1 →
          χ ^ s = 1 → ∀ z : ℂ, (C₁.card : ℝ) ≤ Real.log x * ((C₁.filter fun p : ℕ => χ (p : ZMod k₂) ≠ z).card : ℝ)) ∧
        (∀ s : ℕ, s.Prime → 3 ≤ s → (s : ℝ) < Real.log x * Real.log (Real.log x) ^ 3 → ∀ χ : DirichletCharacter ℂ k₁, χ ≠ 1 →
          χ ^ s = 1 → ∀ z : ℂ, (C₂.card : ℝ) ≤ Real.log x * ((C₂.filter fun p : ℕ => χ (p : ZMod k₁) ≠ z).card : ℝ)) ∧
        (∀ S ⊆ Finset.range k₂, Real.log x * Real.log (Real.log x) ^ 3 / ℓ₀ * (S.card : ℝ) ≤ k₂ →
          ((((C₁.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k₂ ∈ S).card : ℝ) <
            (Real.sqrt (Real.log (Real.log x)))⁻¹ * (((C₁.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ)) ∧
        (∀ S ⊆ Finset.range k₁, Real.log x * Real.log (Real.log x) ^ 3 / ℓ₀ * (S.card : ℝ) ≤ k₁ →
          ((((C₂.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k₁ ∈ S).card : ℝ) <
            (Real.sqrt (Real.log (Real.log x)))⁻¹ * (((C₂.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ)) ∧
        Nat.Coprime τ k₁ ∧ Nat.Coprime τ k₂ ∧ (m : ℤ) * τ ≡ b [ZMOD ((k₁ * L₁ : ℕ) : ℤ)] ∧
        (m : ℤ) * τ ≡ b [ZMOD ((k₂ * L₂ : ℕ) : ℤ)] ∧
        A₁ ⊆ C₁ ∧ A₂ ⊆ C₂ ∧ A₁.card ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) * carLam (L₁ * L₂) ^ 10 ∧
        A₂.card ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) * carLam (L₁ * L₂) ^ 10 ∧
        (∏ p ∈ A₁, p) ≡ 1 [MOD L₁] ∧ (∏ p ∈ A₁, p) ≡ τ [MOD L₂] ∧ A₁.card ≡ 2 [MOD ℓ₀] ∧
        (∏ p ∈ A₂, p) ≡ τ [MOD L₁] ∧ (∏ p ∈ A₂, p) ≡ 1 [MOD L₂] ∧ A₂.card ≡ 0 [MOD ℓ₀] ∧
        Odd mo₁ ∧ (∏ p ∈ A₁, p) ^ mo₁ ≡ τ ^ mo₁ [MOD k₂] ∧ Odd mo₂ ∧ (∏ p ∈ A₂, p) ^ mo₂ ≡ τ ^ mo₂ [MOD k₁] := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_stage2

end LarsenShiftedCarmichael
