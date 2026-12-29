/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.least_exact_omega`, Prove2Me theorem 47b909ce-c815-540a-94ac-51c42ac22629
  https://prove2.me/theorems/47b909ce-c815-540a-94ac-51c42ac22629
Submission 56b246a3-86f5-423b-8054-180bb1c04f8d by vincentmele,
  submitted 2026-12-25 04:41 UTC, accepted 2026-12-25 04:47 UTC.
Statement by vincentmele, published 2026-12-25 04:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_least_exact_omega`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_p217b_lower
import Theorems.Thm_ABCarmichaelOmega_p217b_exists
open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_least_exact_omega (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply 1 a b.natAbs α)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ S : ℕ, IsLeast {n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
          n.primeFactors.card = k} S ∧
        ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ Real.log (S : ℝ) ∧
        Real.log (S : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) / (1 - η) := by
  obtain ⟨k₀, hk₀⟩ := ABCarmichaelOmega.p217b_exists hGRH a b ha hb α hα₀ hα₁ hS η hη₀ hη₁
  refine ⟨max k₀ 2, fun k hk => ?_⟩
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := hk₀ k (le_trans (le_max_left _ _) hk)
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hne : {n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
      n.primeFactors.card = k}.Nonempty := ⟨n, hn1, hn2, hn3⟩
  have hSmem := Nat.sInf_mem hne
  have hSle : sInf {n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
      n.primeFactors.card = k} ≤ n := Nat.sInf_le ⟨hn1, hn2, hn3⟩
  set S := sInf {n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
      n.primeFactors.card = k} with hSdef
  have hS1 := hSmem.1
  have hS3 := hSmem.2.2
  refine ⟨S, ⟨hSmem, fun m hm => Nat.sInf_le hm⟩, ABCarmichaelOmega.p217b_lower S k hS1.2.2.1 hS3, ?_⟩
  have hSpos : (0 : ℝ) < S := by exact_mod_cast (by have := hS1.1; omega : 0 < S)
  have hSn : (S : ℝ) ≤ n := by exact_mod_cast hSle
  calc Real.log (S : ℝ) ≤ Real.log ((k : ℝ) ^ ((k : ℝ) / (1 - η))) :=
        Real.log_le_log hSpos (hSn.trans hn4)
    _ = (k : ℝ) / (1 - η) * Real.log (k : ℝ) := Real.log_rpow hkpos _
    _ = (k : ℝ) * Real.log (k : ℝ) / (1 - η) := by ring
