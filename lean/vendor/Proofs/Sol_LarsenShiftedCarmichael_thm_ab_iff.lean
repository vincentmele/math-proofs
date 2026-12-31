/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_ab_iff`, Prove2Me theorem 45719194-2e50-5e00-b75e-f22734efee4f
  https://prove2.me/theorems/45719194-2e50-5e00-b75e-f22734efee4f
Submission 3714b1d3-7627-4c12-8a50-5996d07a928a by vincentmele,
  submitted 2026-12-31 02:58 UTC, accepted 2026-12-31 03:10 UTC.
Statement by vincentmele, published 2026-12-31 02:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 03:10 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_ab_iff`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import Theorems.Thm_LarsenShiftedCarmichael_ab_necessity
import Theorems.Thm_LarsenShiftedCarmichael_thm_ab_compat

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_ab_iff (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ) :
    ((∃ n : ℕ, ABCarmichael.IsABCarmichael a b n ∧ Int.gcd n b = 1 ∧ (n : ℤ) ≡ r [ZMOD m]) ↔
      IsABCompatible a b r m) ∧
    (IsABCompatible a b r m ↔
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ)) := by
  have hex : (∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ)) →
      ∃ n : ℕ, ABCarmichael.IsABCarmichael a b n ∧ Int.gcd n b = 1 ∧ (n : ℤ) ≡ r [ZMOD m] := by
    intro h
    obtain ⟨x₀, hx₀⟩ := h (1 / 216) (by norm_num)
    set x : ℝ := max x₀ 2 with hx
    have h1 := hx₀ x (le_max_left _ _)
    have h2 : (1 : ℝ) < x ^ ((1 : ℝ) / 108 - 1 / 216) :=
      Real.one_lt_rpow (by have := le_max_right x₀ 2; linarith) (by norm_num)
    have h3 : (0 : ℝ) < (abCountAP a b r m x : ℝ) := by linarith
    have h4 : abCountAP a b r m x ≠ 0 := by
      intro h; rw [h] at h3; simp at h3
    have h5 : {n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n (2 * b).natAbs ∧
        (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      exact h4 (by unfold abCountAP; rw [h]; simp)
    obtain ⟨n, hn1, hn2, hn3, -⟩ := h5
    refine ⟨n, hn1, ?_, hn3⟩
    have h6 : (2 * b).natAbs = 2 * b.natAbs := by omega
    rw [h6] at hn2
    have : Nat.Coprime n b.natAbs := Nat.Coprime.coprime_dvd_right ⟨2, by ring⟩ hn2
    simpa [Int.gcd] using this
  refine ⟨⟨fun ⟨n, hn, hnb, hr'⟩ => ab_necessity a b ha hb m hm r n hn hnb hr',
    fun hc => hex (fun ε hε => thm_ab_compat a b ha hb m hm r hc ε hε)⟩,
    ⟨fun hc ε hε => thm_ab_compat a b ha hb m hm r hc ε hε, fun h => ?_⟩⟩
  obtain ⟨n, hn, hnb, hr'⟩ := hex h
  exact ab_necessity a b ha hb m hm r n hn hnb hr'
