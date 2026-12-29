/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.scale_count_wide`, Prove2Me theorem f53c4ab1-03b9-5685-8c8a-8250d77d943d
  https://prove2.me/theorems/f53c4ab1-03b9-5685-8c8a-8250d77d943d
Submission 542b33c5-1b0c-48b8-a561-136fcb9e2ecf by vincentmele,
  submitted 2026-12-25 04:46 UTC, accepted 2026-12-25 04:47 UTC.
Statement by vincentmele, published 2026-12-25 04:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_scale_count_wide`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichael_p186cp_log_lcm
import Theorems.Thm_ABCarmichaelOmega_p212e_engine
import Theorems.Thm_ABCarmichaelOmega_p212e_facts_a
import Theorems.Thm_ABCarmichaelOmega_p217a_facts_b
import Theorems.Thm_ABCarmichaelOmega_p217a_facts_c
import Theorems.Thm_ABCarmichaelOmega_p217a_arith
import Theorems.Thm_ABCarmichaelOmega_p217a_assemble
open ABCarmichael

namespace ABCarmichaelOmega

private theorem p217a_supply_le (c : ℕ) (a : ℤ) (e : ℕ) (α x : ℝ) :
    (supplyCount c a e α x : ℝ) ≤ max x 0 := by
  classical
  unfold supplyCount
  have hsub : {p : ℕ | p.Prime ∧ Real.sqrt x < p ∧ (p : ℝ) ≤ x ∧
      (∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) ∧
      Int.gcd ((c : ℤ) * p - a) e = 1} ⊆ ((Finset.Icc 1 ⌊x⌋₊ : Finset ℕ) : Set ℕ) := by
    intro p hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨hp.1.one_lt.le, Nat.le_floor hp.2.2.1⟩
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Nat.card_Icc] at h1
  have h2 : (⌊x⌋₊ : ℝ) ≤ max x 0 := by
    rcases le_or_gt 0 x with hx | hx
    · exact (Nat.floor_le hx).trans (le_max_left _ _)
    · rw [Nat.floor_of_nonpos hx.le]; simp
  have h3 : ((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ) = ⌊x⌋₊ := by simp
  calc ((_ : ℕ) : ℝ) ≤ ((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ⌊x⌋₊ := h3
    _ ≤ max x 0 := h2

end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_scale_count_wide (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α)
    (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ R : ℕ, x ^ α * Real.log x ≤ R → (R : ℝ) ≤ x ^ (1 - η) →
      Real.exp ((1 - ε) * R * Real.log (x / R)) ≤ ((exactOmegaSet c a u v M₀ x R).ncard : ℝ) := by
  obtain ⟨C, X₀, hC, heng⟩ := p212e_engine hGRH
  obtain ⟨CL, hCL, hlcmEv⟩ := p186cp_log_lcm c hc a α hα₀
  have hw1 : 1 ≤ (u * v).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 (mul_ne_zero hu hv))
  set e₁ : ℝ := min (min (ε * η / 4) (η / 4)) (min (α / 4) (min (1 / 32) ((1 / 2 - α) / 2))) with he₁d
  have he₁0 : 0 < e₁ :=
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (lt_min (by norm_num) (by linarith)))
  have he₁ε : e₁ ≤ ε * η / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have he₁η : e₁ ≤ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have he₁α : e₁ ≤ α / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have he₁8 : e₁ ≤ 1 / 32 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₁h : α + e₁ < 1 / 2 := by
    have : e₁ ≤ (1 / 2 - α) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hFa := p212e_facts_a c hc a (u * v).natAbs M₀ hw1 hM₀ α e₁ C X₀ CL hα₀ hα₁ he₁0 he₁α
    he₁8 he₁h hCL (by linarith)
  have hFb := p217a_facts_b α η ε e₁ CL hα₀ hη hε he₁0 he₁ε he₁8 hCL
  have hFc := p217a_facts_c η e₁ he₁0 (by linarith) he₁8
  have hsupEv := hS e₁ he₁0
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1
    (hFa.and (hFb.and (hFc.and (hsupEv.and hlcmEv))))
  refine ⟨x₀, fun x hx R hR1 hR2 => ?_⟩
  obtain ⟨hFa', hFb', hFc', hsup, hlcm⟩ := hx₀ x hx
  obtain ⟨hB1, hB2, hy, hx1⟩ := hFb'
  obtain ⟨hcη1, hcη2⟩ := hFc'
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, -, -, f17⟩ := hFa'
  set N := supplyCount c a (u * v).natAbs α x with hNd
  set k : ℕ := ⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 with hkd
  have h36N : (36 : ℝ) * k ≤ N := f14.trans hsup
  have h4kN : 4 * k ≤ N := by
    have : ((4 * k : ℕ) : ℝ) ≤ N := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact_mod_cast this
  set n' : ℕ := N - 4 * k with hn'd
  have hn'N : n' + 4 * k = N := by omega
  have hn'R : (n' : ℝ) + 4 * k = N := by exact_mod_cast hn'N
  have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn0 : x ^ (1 - e₁) / 2 ≤ n' := by linarith
  have hn1 : 4 * x ^ (1 - η) ≤ n' := by linarith
  have hn2 : (n' : ℝ) ≤ x := by
    have h := p217a_supply_le c a (u * v).natAbs α x
    have hn'le : (n' : ℝ) ≤ N := by linarith
    have hx0 : max x 0 = x := max_eq_left (by linarith)
    linarith
  obtain ⟨P', qs, L', g, hP'c, hqinj, hP'p, hqp, hqP', hr, hML, hLg, hL1, hLlog, hprob⟩ :=
    p217a_arith c hc a u v ha hu hv M₀ hM₀ hM₀uv α hα₀ hα₁ η e₁ C X₀ CL he₁0 hC hCL heng x
      ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, hcη1, hcη2, f17⟩
      hsup hlcm R k (R - k / 2) n' hkd rfl hn'N hR1 hR2
  exact p217a_assemble c a u v M₀ α η ε e₁ CL x R k (R - k / 2) n' hη hCL hx1 hy hR1 hR2 f7
    f13 rfl hn0 hn1 hn2 hB1 hB2 P' qs L' g hP'c hqinj hP'p hqp hqP' hr hML hLg hL1 hLlog hprob
