/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244f_comb`, Prove2Me theorem f012d4c9-34ee-50a2-aa5f-d9ca2f1a336f
  https://prove2.me/theorems/f012d4c9-34ee-50a2-aa5f-d9ca2f1a336f
Submission 4f4cb62c-04d7-4536-a593-91d1287919ce by vincentmele,
  submitted 2026-12-27 13:14 UTC, accepted 2026-12-27 13:15 UTC.
Statement by vincentmele, published 2026-12-27 12:58 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:15 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244f_comb`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib


theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244f_comb (Y : ℝ) {κ : ℕ} (qs : Fin κ → ℕ) (hqs : Function.Injective qs)
    (hqp : ∀ j, (qs j).Prime) (hqY : ∀ j, (qs j : ℝ) ≤ Y) (P' P₁ : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ (p : ℝ) ≤ Y) (hP₁ : ∀ p ∈ P₁, p.Prime ∧ Y < (p : ℝ))
    (hdisj : ∀ j, qs j ∉ P') (B₁ B : Finset ℕ) (I : Finset (Fin κ)) (hB₁ : B₁ ⊆ P₁) (hB : B ⊆ P') :
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors = B₁ ∪ B ∪ I.image qs ∧
    Squarefree ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)) ∧
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors.card = B₁.card + B.card + I.card ∧
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors ∩ P₁ = B₁ ∧
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors ∩ P' = B ∧
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors.filter (fun p => p ∉ P₁ ∧ p ∉ P') =
      I.image qs ∧
    ∀ p ∈ ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors, p ∉ P₁ → (p : ℝ) ≤ Y := by
  classical
  set Iq : Finset ℕ := I.image qs with hIq
  have hIqmem : ∀ p ∈ Iq, p.Prime ∧ (p : ℝ) ≤ Y ∧ p ∉ P' := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨hqp j, hqY j, hdisj j⟩
  have hB₁prime : ∀ p ∈ B₁, p.Prime ∧ Y < (p : ℝ) := fun p hp => hP₁ p (hB₁ hp)
  have hBprime : ∀ p ∈ B, p.Prime ∧ (p : ℝ) ≤ Y := fun p hp => hP' p (hB hp)
  have hd1 : Disjoint B₁ B := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (hB₁prime p h1).2
    have := (hBprime p h2).2
    linarith
  have hd2 : Disjoint (B₁ ∪ B) Iq := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hI := hIqmem p h2
    rcases Finset.mem_union.1 h1 with h | h
    · have := (hB₁prime p h).2; linarith [hI.2.1]
    · exact hI.2.2 (hB h)
  have hprod : (∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j) = ∏ p ∈ B₁ ∪ B ∪ Iq, p := by
    rw [Finset.prod_union hd2, Finset.prod_union hd1, hIq, Finset.prod_image (fun a _ b _ h => hqs h)]
    ring
  have hall : ∀ p ∈ B₁ ∪ B ∪ Iq, p.Prime := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact (hB₁prime p h).1
      · exact (hBprime p h).1
    · exact (hIqmem p h).1
  have hpf : ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors = B₁ ∪ B ∪ Iq := by
    rw [hprod]; exact Nat.primeFactors_prod hall
  refine ⟨hpf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hprod]
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_) fun p hp =>
      (hall p hp).squarefree
    simp only [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hall p hp) (hall q hq)).mpr hpq
  · rw [hpf, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hIq, Finset.card_image_of_injective _ hqs]
  · rw [hpf]
    ext p
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(h | h) | h, hp⟩
      · exact h
      · have := (hBprime p h).2; have := (hP₁ p hp).2; linarith
      · have := (hIqmem p h).2.1; have := (hP₁ p hp).2; linarith
    · intro h; exact ⟨Or.inl (Or.inl h), hB₁ h⟩
  · rw [hpf]
    ext p
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(h | h) | h, hp⟩
      · have := (hB₁prime p h).2; have := (hP' p hp).2; linarith
      · exact h
      · exact absurd hp (hIqmem p h).2.2
    · intro h; exact ⟨Or.inl (Or.inr h), hB h⟩
  · rw [hpf]
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨(h | h) | h, hp1, hp2⟩
      · exact absurd (hB₁ h) hp1
      · exact absurd (hB h) hp2
      · exact h
    · intro h
      exact ⟨Or.inr h, fun h1 => by have := (hP₁ p h1).2; linarith [(hIqmem p h).2.1],
        (hIqmem p h).2.2⟩
  · intro p hp hnot
    rw [hpf] at hp
    rcases Finset.mem_union.1 hp with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact absurd (hB₁ h) hnot
      · exact (hBprime p h).2
    · exact (hIqmem p h).2.1
