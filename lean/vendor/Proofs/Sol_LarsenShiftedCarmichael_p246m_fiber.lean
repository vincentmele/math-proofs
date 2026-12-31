/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246m_fiber`, Prove2Me theorem 2b0bec1b-9b40-507e-bf42-5dd5ec45d88a
  https://prove2.me/theorems/2b0bec1b-9b40-507e-bf42-5dd5ec45d88a
Submission 39325e4c-28e9-4187-99af-624e683682cd by vincentmele,
  submitted 2026-12-29 17:50 UTC, accepted 2026-12-29 17:51 UTC.
Statement by vincentmele, published 2026-12-29 17:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:51 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_fiber`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace M32f

/-- At most six primes `≥ z/2` divide a positive integer `m` with `2 m < 2 (z/2)^7`... -/
private lemma few_primes (z : ℝ) (m : ℕ) (hm : 0 < m) (hmz : (m : ℝ) < (z / 2) ^ 7) (hz : 0 < z)
    (G : Finset ℕ) (hG : ∀ p ∈ G, p.Prime ∧ z / 2 ≤ (p : ℝ)) :
    (G.filter (fun p => p ∣ m)).card ≤ 6 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 7 ≤ (G.filter (fun p => p ∣ m)).card by omega)
  have hprod : ∏ p ∈ t, p ∣ m := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (hG p (Finset.mem_filter.1 (hts hp)).1).1.prime
    · intro p hp
      exact (Finset.mem_filter.1 (hts hp)).2
  have h1 : ∏ p ∈ t, p ≤ m := Nat.le_of_dvd hm hprod
  have h2 : ((∏ p ∈ t, p : ℕ) : ℝ) ≤ m := by exact_mod_cast h1
  push_cast at h2
  have h3 : (z / 2) ^ t.card ≤ ∏ p ∈ t, (p : ℝ) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p hp
      exact (hG p (Finset.mem_filter.1 (hts hp)).1).2
  rw [htc] at h3
  linarith

end M32f

open M32f in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_fiber (y z : ℝ) (hz : 0 < z) (hyz : y < 2 * (z / 2) ^ 7) (G : Finset ℕ)
    (hG : ∀ p ∈ G, p.Prime ∧ z / 2 ≤ (p : ℝ)) (T : ℕ → Finset ℕ)
    (hT : ∀ p ∈ G, ∀ k ∈ T p, 1 ≤ k) (W : Finset ℕ)
    (hW : ∀ p ∈ G, ∀ k ∈ T p, 2 * p * k + 1 ∈ W) (hWy : ∀ q ∈ W, (q : ℝ) ≤ y) :
    ∑ p ∈ G, (T p).card ≤ 6 * W.card := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_le_mul_card_image_of_maps_to (f := fun a : (Σ _ : ℕ, ℕ) => 2 * a.1 * a.2 + 1)
  · intro a ha
    rw [Finset.mem_sigma] at ha
    exact hW a.1 ha.1 a.2 ha.2
  · intro q hq
    set F := (G.sigma T).filter (fun a : (Σ _ : ℕ, ℕ) => 2 * a.1 * a.2 + 1 = q) with hF
    set m := (q - 1) / 2 with hmdef
    have hmpos_ : ∀ a ∈ F, a.1 * a.2 = m := by
      intro a ha
      rw [hF, Finset.mem_filter] at ha
      have e : 2 * a.1 * a.2 = 2 * (a.1 * a.2) := by ring
      have := ha.2
      omega
    have hinj : Set.InjOn (fun a : (Σ _ : ℕ, ℕ) => a.1) (F : Set (Σ _ : ℕ, ℕ)) := by
      intro a ha b hb hab
      simp only at hab
      have ha' := hmpos_ a ha
      have hb' := hmpos_ b hb
      have hpos : 0 < a.1 := by
        have := (Finset.mem_sigma.1 (Finset.mem_filter.1 ha).1).1
        exact (hG _ this).1.pos
      have : a.2 = b.2 := by
        have : a.1 * a.2 = a.1 * b.2 := by rw [ha', hab, hb']
        exact Nat.eq_of_mul_eq_mul_left hpos this
      exact Sigma.ext hab (heq_of_eq this)
    by_cases hmz : m = 0
    · -- impossible: every element of the fibre has a.1 * a.2 = m ≥ 1
      have : F = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro a ha
        have h1 := hmpos_ a ha
        have hmem := Finset.mem_sigma.1 (Finset.mem_filter.1 ha).1
        have hk := hT a.1 hmem.1 a.2 hmem.2
        have hp := (hG a.1 hmem.1).1.pos
        have : 0 < a.1 * a.2 := Nat.mul_pos hp hk
        omega
      rw [this]; simp
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hmz
      have hqy := hWy q hq
      have hmle : (m : ℝ) ≤ y / 2 := by
        have : 2 * m + 1 ≤ q ∨ q = 0 := by omega
        rcases this with h | h
        · have : ((2 * m + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast h
          push_cast at this
          linarith
        · omega
      have hmlt : (m : ℝ) < (z / 2) ^ 7 := by linarith
      have hfew := few_primes z m hmpos hmlt hz G hG
      calc F.card ≤ (G.filter (fun p => p ∣ m)).card := by
            apply Finset.card_le_card_of_injOn (fun a : (Σ _ : ℕ, ℕ) => a.1) _ hinj
            intro a ha
            have hmem := Finset.mem_sigma.1 (Finset.mem_filter.1 ha).1
            simp only [Finset.mem_coe, Finset.mem_filter]
            exact ⟨hmem.1, ⟨a.2, (hmpos_ a ha).symm⟩⟩
        _ ≤ 6 := hfew
