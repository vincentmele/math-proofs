/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.prop_5_5_sieve_counts`, Prove2Me theorem e52f5e12-7d9d-5987-9443-80da81e78a3d
  https://prove2.me/theorems/e52f5e12-7d9d-5987-9443-80da81e78a3d
Submission e64b7de9-83b9-425e-98df-47a4709cbddf by vincentmele,
  submitted 2026-12-29 18:40 UTC, accepted 2026-12-29 18:42 UTC.
Statement by vincentmele, published 2026-12-27 17:53 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:42 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_prop_5_5_sieve_counts`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246p_heart

open LarsenShiftedCarmichael

/-- A prime dividing a finite lcm divides one of the terms. -/
private lemma l5p_prime_dvd_lcm {ι : Type*} (s : Finset ι) (f : ι → ℕ) {q : ℕ} (hq : q.Prime)
    (h : q ∣ s.lcm f) : ∃ x ∈ s, q ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp at h
    exact absurd h hq.one_lt.ne'
  | insert x s hx ih =>
    rw [Finset.lcm_insert] at h
    have h2 : q ∣ f x * s.lcm f := h.trans (by
      have : GCDMonoid.lcm (f x) (s.lcm f) = Nat.lcm (f x) (s.lcm f) := rfl
      rw [this]; exact Nat.lcm_dvd_mul _ _)
    rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
    · exact ⟨x, Finset.mem_insert_self _ _, h3⟩
    · obtain ⟨z, hz, hz2⟩ := ih h3
      exact ⟨z, Finset.mem_insert_of_mem hz, hz2⟩

private lemma l5p_coprime_of_gt (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (h : ∀ ℓ ∈ q.primeFactors, m < ℓ) :
    Nat.Coprime q m := by
  apply Nat.coprime_of_dvd
  intro k hk hkq hkm
  have := h k (Nat.mem_primeFactors.2 ⟨hk, hkq, hq.ne'⟩)
  have := Nat.le_of_dvd hm hkm
  omega

private lemma l5p_b_neg {b : ℤ} (hb : InE b) : b < 0 := by
  obtain ⟨s, hs, h | h⟩ := hb
  · have hs0 : s ≠ 0 := by
      rintro rfl
      have := Int.odd_iff.1 hs
      omega
    rw [h]; exact neg_lt_zero.2 (by positivity)
  · have hs0 : s ≠ 0 := by
      rintro rfl
      have := Int.odd_iff.1 hs
      omega
    rw [h]
    have : 0 < s ^ 2 := by positivity
    linarith

/-- The heart set sits inside `P2set`. -/
private lemma l5p_sub_P2 (a : ℤ) (T n : ℕ) :
    {p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧ InTT T (halfShift a p) ∧
        (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧
        (p : ℤ) ≡ 0 [ZMOD ((1 : ℕ) : ℤ)]} ⊆ ↑(P2set a T n) := by
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hp
  simp only [P2set, Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq]
  exact ⟨⟨h1, h2⟩, h3, h4, h5⟩

private lemma l5p_sub_P3 (a b : ℤ) (T n₂ n : ℕ) :
    {p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧ InTT T (halfShift a p) ∧
        (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧
        (p : ℤ) ≡ a * b [ZMOD ((N2 a T n₂ : ℕ) : ℤ)]} ⊆ ↑(P3set a b T n₂ n) := by
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  simp only [P3set, Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq]
  exact ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩

private lemma l5p_card_ge {S : Set ℕ} {F : Finset ℕ} (h : S ⊆ ↑F) {r : ℝ}
    (hr : r ≤ (S.ncard : ℝ)) : r ≤ (F.card : ℝ) := by
  refine hr.trans ?_
  have : S.ncard ≤ (↑F : Set ℕ).ncard := Set.ncard_le_ncard h F.finite_toSet
  rw [Set.ncard_coe_finset] at this
  exact_mod_cast this

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_prop_5_5_sieve_counts :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n₂ : ℕ in Filter.atTop, (n₂ : ℝ) ^ (1 - ε) ≤ (P2set a T n₂).card) ∧
      (∀ᶠ n₂ : ℕ in Filter.atTop, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n₃ : ℕ in Filter.atTop, (n₃ : ℝ) ^ (1 - ε) ≤ (P3set a b T n₂ n₃).card) := by
  obtain ⟨T₀, Y₀, H⟩ := p246p_heart
  refine ⟨T₀, fun T hT a b ha hb => ⟨?_, ?_⟩⟩
  · intro ε hε
    have := H T hT a ha 1 0 (max Y₀ 1) Nat.one_pos (le_max_left _ _) (by simp) (by simp)
      (by simp) ε hε
    refine this.mono fun n hn => ?_
    exact l5p_card_ge (l5p_sub_P2 a T n) hn
  · have hb0 : b < 0 := l5p_b_neg hb
    -- n₂ large: n₂ ≥ Y₀ and n₂^(1/100) > |b| + 1
    have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 100)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ n₂ : ℕ in Filter.atTop,
        (|(b : ℝ)| + 1 < (n₂ : ℝ) ^ ((1 : ℝ) / 100)) ∧ Y₀ ≤ (n₂ : ℝ) :=
      (hlim.eventually_gt_atTop (|(b : ℝ)| + 1)).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop Y₀)
    refine hev.mono fun n₂ hn₂ ε hε => ?_
    obtain ⟨hroot, hY⟩ := hn₂
    -- facts on N2
    have hpos : ∀ p ∈ P2set a T n₂, 0 < halfShift a p := by
      intro p hp
      simp only [P2set, Finset.mem_filter] at hp
      exact hp.2.2.1.1
    have hN0 : 0 < N2 a T n₂ := by
      unfold N2
      apply Nat.pos_of_ne_zero
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      obtain ⟨p, hp, h⟩ := h0
      exact (hpos p hp).ne' h
    have hpf : ∀ q ∈ (N2 a T n₂).primeFactors,
        (n₂ : ℝ) ^ ((1 : ℝ) / 100) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (n₂ : ℝ) := by
      intro q hq
      obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.1 hq
      obtain ⟨p, hp, hqm⟩ := l5p_prime_dvd_lcm _ _ hqp hqd
      have hp' := hp
      simp only [P2set, Finset.mem_filter, Finset.mem_Ico] at hp'
      obtain ⟨⟨-, hp2⟩, hprime, -, hmin⟩ := hp'
      have hm0 := hpos p hp
      have h1 : (halfShift a p).minFac ≤ q := Nat.minFac_le_of_dvd hqp.two_le hqm
      have h2 : q ≤ halfShift a p := Nat.le_of_dvd hm0 hqm
      refine ⟨hmin.trans (by exact_mod_cast h1), ?_⟩
      have h3 : halfShift a p ≤ n₂ := by
        unfold halfShift
        rcases ha with rfl | rfl <;> omega
      exact_mod_cast h2.trans h3
    have hbig : ∀ q ∈ (N2 a T n₂).primeFactors, b.natAbs + 1 < q := by
      intro q hq
      have := (hpf q hq).1
      have h2 : (|(b : ℝ)| + 1) < q := lt_of_lt_of_le hroot this
      have h3 : ((b.natAbs : ℕ) : ℝ) + 1 < (q : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact h2
      exact_mod_cast h3
    have hbpos : 0 < b.natAbs := by omega
    have hg1 : Int.gcd (a * b) (N2 a T n₂) = 1 := by
      have hc : Nat.Coprime (N2 a T n₂) (a * b).natAbs := by
        apply l5p_coprime_of_gt _ _ hN0
        · rcases ha with rfl | rfl <;> simpa using hbpos
        · intro ℓ hℓ
          have := hbig ℓ hℓ
          have h4 : (a * b).natAbs = b.natAbs := by
            rcases ha with rfl | rfl <;> simp
          rw [h4]; omega
      exact hc.symm
    have hg2 : Int.gcd (a * b - a) (N2 a T n₂) = 1 := by
      have hc : Nat.Coprime (N2 a T n₂) (a * b - a).natAbs := by
        have h4 : (a * b - a).natAbs = b.natAbs + 1 := by
          rcases ha with rfl | rfl <;> simp <;> omega
        apply l5p_coprime_of_gt _ _ hN0
        · omega
        · intro ℓ hℓ
          have := hbig ℓ hℓ
          rw [h4]; omega
      exact hc.symm
    have := H T hT a ha (N2 a T n₂) (a * b) (n₂ : ℝ) hN0 hY hg1 hg2 hpf ε hε
    refine this.mono fun n hn => ?_
    exact l5p_card_ge (l5p_sub_P3 a b T n₂ n) hn
