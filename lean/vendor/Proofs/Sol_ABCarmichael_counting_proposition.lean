/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.counting_proposition`, Prove2Me theorem ed65fcc6-708e-5ae2-a553-23e299fe6a08
  https://prove2.me/theorems/ed65fcc6-708e-5ae2-a553-23e299fe6a08
Submission ea07ae11-f5b2-453d-96ad-a5de4b51aed5 by vincentmele,
  submitted 2026-12-23 05:03 UTC, accepted 2026-12-23 05:27 UTC.
Statement by vincentmele, published 2026-12-22 20:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_counting_proposition`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_p186cp_glue
import Theorems.Thm_ABCarmichael_p186cp_engine
import Theorems.Thm_ABCarmichael_p186cp_facts
import Theorems.Thm_ABCarmichael_p186cp_log_lcm
import Theorems.Thm_ABCarmichael_p186cp_key_at
open Real Filter
open scoped Topology

namespace ABCarmichael

private theorem p186_mono (c : ℕ) (a u v : ℤ) (M₀ : ℕ) (B₀ : ℝ) :
    Monotone (fun T : ℝ => (({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ T ∧ 2 ≤ n.primeFactors.card ∧
      ∀ p ∈ n.primeFactors, B₀ < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
        ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℕ) : ℝ)) := by
  intro s t hst
  have hfin : {n : ℕ | Squarefree n ∧ (n : ℝ) ≤ t ∧ 2 ≤ n.primeFactors.card ∧
      ∀ p ∈ n.primeFactors, B₀ < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
        ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.Finite :=
    (Set.finite_Iic ⌊t⌋₊).subset (fun n hn => Nat.le_floor hn.2.1)
  have hsub : {n : ℕ | Squarefree n ∧ (n : ℝ) ≤ s ∧ 2 ≤ n.primeFactors.card ∧
      ∀ p ∈ n.primeFactors, B₀ < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
        ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u} ⊆
      {n : ℕ | Squarefree n ∧ (n : ℝ) ≤ t ∧ 2 ≤ n.primeFactors.card ∧
      ∀ p ∈ n.primeFactors, B₀ < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
        ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u} :=
    fun n hn => ⟨hn.1, hn.2.1.trans hst, hn.2.2⟩
  exact Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)

private theorem p186_main (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs) (B₀ : ℝ) (hB₀ : 1 ≤ B₀)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε) ≤
      ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ T ∧ 2 ≤ n.primeFactors.card ∧
        ∀ p ∈ n.primeFactors, B₀ < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
          ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) := by
  have hmono := p186_mono c a u v M₀ B₀
  have hw1 : 1 ≤ (u * v).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 (mul_ne_zero hu hv))
  have hmain : ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 → ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε') ≤
      (({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ T ∧ 2 ≤ n.primeFactors.card ∧
        ∀ p ∈ n.primeFactors, B₀ < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
          ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℕ) : ℝ) := by
    intro ε' hε' hε'1
    have hs : 0 ≤ 1 - α - ε' / 2 := by linarith
    refine p186cp_glue α hα₀ ε' hε' hε'1 hs _ hmono ?_
    obtain ⟨C, X₀, hC, hX₀, heng⟩ := p186cp_engine hGRH
    obtain ⟨CL, hCL, hlcm⟩ := p186cp_log_lcm c hc a α hα₀
    have he0 : 0 < ε' / 2 := by linarith
    have he₁0 : 0 < min (ε' / 2 / 4) (min (1 / 8) ((1 / 2 - α) / 2)) :=
      lt_min (by linarith) (lt_min (by norm_num) (by linarith))
    have he₁e : min (ε' / 2 / 4) (min (1 / 8) ((1 / 2 - α) / 2)) ≤ ε' / 2 / 4 := min_le_left _ _
    have he₁8 : min (ε' / 2 / 4) (min (1 / 8) ((1 / 2 - α) / 2)) ≤ 1 / 8 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have he₁α : α + min (ε' / 2 / 4) (min (1 / 8) ((1 / 2 - α) / 2)) < 1 / 2 := by
      have := (min_le_right _ _).trans (min_le_right (1 / 8 : ℝ) ((1 / 2 - α) / 2))
        (a := min (ε' / 2 / 4) (min (1 / 8) ((1 / 2 - α) / 2)))
      linarith
    filter_upwards [p186cp_facts c hc a (u * v).natAbs M₀ hw1 hM₀ B₀ α (ε' / 2)
      (min (ε' / 2 / 4) (min (1 / 8) ((1 / 2 - α) / 2))) C X₀ CL hB₀ hα₀ hα₁ he0 he₁0 he₁e he₁8
      he₁α hCL (by linarith), hS _ he₁0, hlcm] with x hFx hsupx hlcmx
    exact p186cp_key_at c hc a u v ha hu hv M₀ hM₀ hM₀uv B₀ hB₀ α hα₀ hα₁ (ε' / 2) _ C X₀ CL he0
      he₁0 he₁8 hC hCL heng x hFx hsupx hlcmx
  filter_upwards [hmain (min ε 1) (lt_min hε one_pos) (min_le_right _ _),
    eventually_ge_atTop (1 : ℝ)] with T hT hT1
  refine le_trans ?_ hT
  apply Real.rpow_le_rpow_of_exponent_le hT1
  have := min_le_left ε 1
  linarith

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_counting_proposition (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs) (B₀ : ℝ) (hB₀ : 1 ≤ B₀)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε) ≤
      ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ T ∧ 2 ≤ n.primeFactors.card ∧
        ∀ p ∈ n.primeFactors, B₀ < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
          ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) :=
  p186_main hGRH c hc a u v ha hu hv M₀ hM₀ hM₀uv B₀ hB₀ α hα₀ hα₁ hS ε hε
