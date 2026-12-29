/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217e_far`, Prove2Me theorem 239e0542-df9f-594b-b0c3-f87052d016f7
  https://prove2.me/theorems/239e0542-df9f-594b-b0c3-f87052d016f7
Submission 3e183c7a-543e-45a0-87d7-075395d316f5 by vincentmele,
  submitted 2026-12-25 04:47 UTC, accepted 2026-12-25 04:48 UTC.
Statement by vincentmele, published 2026-12-25 04:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217e_far`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichael_p186cp_log_lcm
import Theorems.Thm_ABCarmichaelOmega_p212e_engine
import Theorems.Thm_ABCarmichaelOmega_p212e_count
import Theorems.Thm_ABCarmichaelOmega_p212e_pairs
import Theorems.Thm_ABCarmichaelOmega_p217e_facts
import Theorems.Thm_ABCarmichaelOmega_p217e_arith
open ABCarmichael
open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217e_far (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k R : ℕ, 1 ≤ k → (k : ℝ) ≤ Real.log x →
      60 * ((k : ℝ) + 1) * (135 * x / ((supplyCount c a (u * v).natAbs α x : ℝ) * Real.log x)) *
        (0.71 : ℝ) ^ k ≤ 1 →
      x ^ α * Real.log x ≤ R →
      (R : ℝ) * k ≤ 0.015 * ((supplyCount c a (u * v).natAbs α x : ℝ) - 4 * k) →
      (exactOmegaSet c a u v M₀ x R).Nonempty := by

  obtain ⟨C, X₀, hC, heng⟩ := p212e_engine hGRH
  obtain ⟨CL, hCL, hlcmEv⟩ := p186cp_log_lcm c hc a α hα₀
  have hw1 : 1 ≤ (u * v).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 (mul_ne_zero hu hv))
  set e₁ : ℝ := (1 / 2 - α) / 2 with he₁d
  have he₁0 : 0 < e₁ := by rw [he₁d]; linarith
  have he₁h : α + e₁ < 1 / 2 := by rw [he₁d]; linarith
  have hFa := p217e_facts c hc a (u * v).natAbs M₀ hw1 hM₀ α e₁ C X₀ CL hα₀ hα₁ he₁0 he₁h hCL
    (by linarith)
  have hsupEv := hS e₁ he₁0
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (hFa.and (hsupEv.and hlcmEv))
  refine ⟨x₀, fun x hx k R hk1 hkl hKb hR1 hR2 => ?_⟩
  obtain ⟨hFa', hsup, hlcm⟩ := hx₀ x hx
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, hall⟩ := hFa'
  have hFk := hall k hkl
  set N : ℕ := supplyCount c a (u * v).natAbs α x with hNd
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h4kN : 4 * k ≤ N := by
    have h1 : (0 : ℝ) ≤ (R : ℝ) * k := mul_nonneg hR0 hk0
    have h2 : (4 * k : ℝ) ≤ N := by linarith
    exact_mod_cast (by exact_mod_cast h2 : ((4 * k : ℕ) : ℝ) ≤ N)
  set n' : ℕ := N - 4 * k with hn'd
  have hn'N : n' + 4 * k = N := by omega
  have hn'R : (n' : ℝ) = N - 4 * k := by
    have : (n' : ℝ) + 4 * k = N := by exact_mod_cast hn'N
    linarith
  have hR2' : (R : ℝ) * k ≤ 0.015 * n' := by rw [hn'R]; exact hR2
  set m : ℕ := R - k / 2 with hmd
  obtain ⟨P', qs, L', g, hP'c, hqinj, hP'p, hqp, hqP', hr, hML, hLg, hL1, hLlog, hprob⟩ :=
    p217e_arith c hc a u v ha hu hv M₀ hM₀ hM₀uv α hα₀ hα₁ e₁ C X₀ CL he₁0 hC hCL heng x
    ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ hsup hlcm R k m n' hk1 hkl hFk hKb hmd hn'N hR1 hR2'
  -- sizes: 2 k ≤ R, 4 ≤ R, 1 ≤ m, m ≤ R k ≤ 0.015 n'
  have hy4R : (4 : ℝ) ≤ R := f9.trans hR1
  have h2kR : 2 * (k : ℝ) ≤ R := hFk.2.1.trans hR1
  have hkR : k ≤ R := by
    have : (k : ℝ) ≤ R := by linarith
    exact_mod_cast this
  have hkd : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
    have h := Nat.cast_div_le (α := ℝ) (m := k) (n := 2)
    rw [Nat.cast_ofNat] at h
    exact h
  have hkR2 : k / 2 ≤ R := by omega
  have hmk : m + k / 2 = R := by omega
  have hmkR : (m : ℝ) + ((k / 2 : ℕ) : ℝ) = R := by exact_mod_cast hmk
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hmR : (m : ℝ) ≤ R := by
    have : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hRk : (R : ℝ) ≤ R * k := le_mul_of_one_le_right hR0 hk1'
  have hn'pos : (0 : ℝ) < n' := by linarith
  have hmn : (m : ℝ) ≤ n' := by linarith
  have hρ0 : 0 < (m : ℝ) / n' := div_pos (by linarith) hn'pos
  have hρ1 : (m : ℝ) / n' ≤ 1 := (div_le_one hn'pos).2 hmn
  have hmR' : m + k / 2 = R := hmk
  rw [hmR'] at hprob
  have hp0 : (0 : ℝ) < 1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) := by
    have hφ : (0 : ℝ) < (Nat.totient L' : ℝ) := by exact_mod_cast Nat.totient_pos.2 hL1
    have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 (by linarith)
    positivity
  have hcount := p212e_count P' qs ((m : ℝ) / n') hρ0 hρ1 L' g R hkR _ hprob
  have hpairs := p212e_pairs c a u v M₀ x R P' qs hqinj L' g hP'p hqp hqP' hr hML hLg
  have hpos : (0 : ℝ) < (((exactOmegaSet c a u v M₀ x R).ncard : ℕ) : ℝ) := by
    refine lt_of_lt_of_le ?_ (hcount.trans hpairs)
    positivity
  have hne : (exactOmegaSet c a u v M₀ x R).ncard ≠ 0 := by
    intro h; rw [h] at hpos; simp at hpos
  exact Set.nonempty_of_ncard_ne_zero hne
