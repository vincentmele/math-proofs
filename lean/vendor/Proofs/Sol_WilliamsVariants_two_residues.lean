/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.two_residues`, Prove2Me theorem b5287457-b9dd-525e-a7cc-2a1336cc8a32
  https://prove2.me/theorems/b5287457-b9dd-525e-a7cc-2a1336cc8a32
Submission a18866ae-0616-4d9b-8dbb-cad6fc52f639 by vincentmele,
  submitted 2026-12-24 18:51 UTC, accepted 2026-12-24 18:54 UTC.
Statement by vincentmele, published 2026-12-24 16:48 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 18:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_two_residues`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

/-- If `2a` and `2a + 2` both divide `N`, then `2 * (a * (a + 1))` divides `N`. -/
private lemma tr_lcm {a N : ℕ} (h1 : 2 * a ∣ N) (h2 : 2 * a + 2 ∣ N) : 2 * (a * (a + 1)) ∣ N := by
  obtain ⟨x, rfl⟩ := h1
  have h2' : 2 * (a + 1) ∣ 2 * (a * x) := by
    have e1 : 2 * (a + 1) = 2 * a + 2 := by ring
    have e2 : 2 * a * x = 2 * (a * x) := by ring
    rw [e1]; rw [e2] at h2; exact h2
  have h3 : a + 1 ∣ a * x := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2'
  have hcop : Nat.Coprime (a + 1) a := by simp
  have h4 : a + 1 ∣ x := hcop.dvd_of_dvd_mul_left h3
  obtain ⟨z, rfl⟩ := h4
  exact ⟨z, by ring⟩

open WilliamsVariants in
theorem _root_.P2MRelease.sol_WilliamsVariants_two_residues (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (h1 : (p - 1) ∣ (n - 1)) (h2 : (p + 1) ∣ (n + 1)) :
    ((p ^ 2 - 1) / 2 ∣ (n - p)) ∧
    ((p ^ 2 - 1) ∣ (n - p) ↔ n % (p ^ 2 - 1) = p) ∧
    (¬ (p ^ 2 - 1) ∣ (n - p) ↔ n % (p ^ 2 - 1) = p + (p ^ 2 - 1) / 2) := by
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hle : p ≤ n := Nat.le_of_dvd hn hpn
  obtain ⟨N, rfl⟩ : ∃ N, n = p + N := ⟨n - p, by omega⟩
  have hNp : p + N - p = N := by omega
  rw [hNp]
  obtain ⟨a, hpa⟩ : ∃ a, p = 2 * a + 1 := ⟨p / 2, by omega⟩
  have ha : 1 ≤ a := by omega
  have hsq : p ^ 2 = 4 * (a * (a + 1)) + 1 := by rw [hpa]; ring
  -- the half modulus
  obtain ⟨h, hh⟩ : ∃ h, h = 2 * (a * (a + 1)) := ⟨_, rfl⟩
  have hM : p ^ 2 - 1 = 2 * h := by omega
  have hhalf : (p ^ 2 - 1) / 2 = h := by omega
  have hd1 : p - 1 ∣ N := by
    have : p - 1 ∣ (p - 1) + N := by
      have e : (p - 1) + N = p + N - 1 := by omega
      rw [e]; exact h1
    exact (Nat.dvd_add_right (dvd_refl _)).mp this
  have hd2 : p + 1 ∣ N := by
    have : p + 1 ∣ (p + 1) + N := by
      have e : (p + 1) + N = p + N + 1 := by omega
      rw [e]; exact h2
    exact (Nat.dvd_add_right (dvd_refl _)).mp this
  have hhN : h ∣ N := by
    rw [hh]
    refine tr_lcm ?_ ?_
    · have : p - 1 = 2 * a := by omega
      rwa [this] at hd1
    · have : p + 1 = 2 * a + 2 := by omega
      rwa [this] at hd2
  rw [hhalf]
  refine ⟨hhN, ?_⟩
  obtain ⟨k, hk⟩ := hhN
  have hhpos : 0 < h := by rw [hh]; positivity
  have hplt : 2 * p < 2 * h := by
    rw [hh, hpa]; nlinarith
  rw [hM]
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · -- k = 2 j : type S
    have hN : N = 2 * h * j := by rw [hk]; ring
    have hdiv : 2 * h ∣ N := ⟨j, hN⟩
    have hmod : (p + N) % (2 * h) = p := by
      rw [hN, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, ?_⟩
    · constructor
      · intro _; exact hmod
      · intro _; exact hdiv
    · constructor
      · intro hc; exact absurd hdiv hc
      · intro hc; omega
  · -- k = 2 j + 1 : type T
    have hN : N = 2 * h * j + h := by rw [hk]; ring
    have hnd : ¬ 2 * h ∣ N := by
      intro hd
      have h3 : 2 * h ∣ 2 * h * j + h := by rw [← hN]; exact hd
      have h4 : 2 * h ∣ h := (Nat.dvd_add_right (Dvd.intro j rfl)).mp h3
      have := Nat.le_of_dvd hhpos h4
      omega
    have hmod : (p + N) % (2 * h) = p + h := by
      have e : p + N = (p + h) + 2 * h * j := by rw [hN]; ring
      rw [e, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, ?_⟩
    · constructor
      · intro hd; exact absurd hd hnd
      · intro hc; omega
    · constructor
      · intro _; exact hmod
      · intro _; exact hnd
