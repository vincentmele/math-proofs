/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245j_crt_class`, Prove2Me theorem 1cb0cddd-5806-5eb0-9cd1-7d232dbe6d73
  https://prove2.me/theorems/1cb0cddd-5806-5eb0-9cd1-7d232dbe6d73
Submission 644db50b-6595-4ac4-a665-ac4ff2cd5a0b by vincentmele,
  submitted 2026-12-27 03:19 UTC, accepted 2026-12-27 03:20 UTC.
Statement by vincentmele, published 2026-12-27 03:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245j_crt_class`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

open L2MinusVanishing

namespace P245JCrt

private lemma mem_Qw_iff {w : ℝ} {ℓ : ℕ} : ℓ ∈ Qw w ↔ ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) ≤ w := by
  constructor
  · intro h
    unfold Qw primesIcc5 at h
    simp only [Finset.mem_filter, Finset.mem_Icc] at h
    exact ⟨h.2, h.1.1, (Nat.le_floor_iff' (by have := h.1.1; omega)).1 h.1.2⟩
  · rintro ⟨hp, h5, hw⟩
    unfold Qw primesIcc5
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h5, Nat.le_floor hw⟩, hp⟩

private lemma cop24 {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) : Nat.Coprime 24 ℓ := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ]
  intro h
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases ℓ <;> first | omega | (exfalso; revert h hℓ; decide)

/-- The class `a` of the CRT. -/
private lemma exists_a (w : ℝ) : ∃ a : ℕ, a % 24 = 13 ∧ ∀ ℓ ∈ Qw w, a % ℓ = ℓ - 1 := by
  classical
  let s : ℕ → ℕ := fun i => if i = 0 then 24 else i
  let t : ℕ → ℕ := fun i => if i = 0 then 13 else i - 1
  have h0 : (0 : ℕ) ∉ Qw w := fun h => by have := (mem_Qw_iff.1 h).2.1; omega
  have hs : ∀ i ∈ insert 0 (Qw w), s i ≠ 0 := by
    intro i hi
    by_cases h : i = 0
    · simp [s, h]
    · simp [s, h]
  have pp : Set.Pairwise (↑(insert 0 (Qw w)) : Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro i hi j hj hij
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hi hj
    simp only [Function.onFun]
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact absurd rfl hij
    · have hj' := mem_Qw_iff.1 hj
      have : j ≠ 0 := by omega
      simp [s, this]; exact cop24 hj'.1 hj'.2.1
    · have hi' := mem_Qw_iff.1 hi
      have : i ≠ 0 := by omega
      simp [s, this]; exact (cop24 hi'.1 hi'.2.1).symm
    · have hi' := mem_Qw_iff.1 hi
      have hj' := mem_Qw_iff.1 hj
      have : i ≠ 0 := by omega
      have : j ≠ 0 := by omega
      simp [s, ‹i ≠ 0›, ‹j ≠ 0›]
      exact (Nat.coprime_primes hi'.1 hj'.1).2 hij
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset t s (insert 0 (Qw w)) hs pp
  refine ⟨a, ?_, fun ℓ hℓ => ?_⟩
  · have := ha 0 (Finset.mem_insert_self _ _)
    simp only [s, t, if_true] at this
    exact this
  · have := ha ℓ (Finset.mem_insert_of_mem hℓ)
    have hℓ0 : ℓ ≠ 0 := by have := (mem_Qw_iff.1 hℓ).2.1; omega
    simp only [s, t, hℓ0, if_false] at this
    have hl5 := (mem_Qw_iff.1 hℓ).2.1
    unfold Nat.ModEq at this
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)

end P245JCrt

open P245JCrt in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245j_crt_class (w : ℝ) (hw : 5 ≤ w) (n : ℕ) (hn : Nat.Coprime n (Mw w)) :
    ∃ c : ℕ, Nat.Coprime c (Mw w) ∧ ∀ P : ℕ, P ≡ c [MOD Mw w] → InAw w (n * P) := by
  obtain ⟨a, ha24, haℓ⟩ := exists_a w
  have hPw : 0 < Pw w := by
    unfold Pw; apply Finset.prod_pos; intro ℓ hℓ; exact (mem_Qw_iff.1 hℓ).1.pos
  have hM : 1 < Mw w := by unfold Mw; omega
  -- a is prime to M
  have hcopa : Nat.Coprime a (Mw w) := by
    unfold Mw Pw
    apply Nat.Coprime.mul_right
    · have : Nat.gcd a 24 = Nat.gcd 13 24 := Nat.ModEq.gcd_eq (by simpa [Nat.ModEq] using ha24)
      simpa [Nat.Coprime] using this
    · apply Nat.Coprime.prod_right
      intro ℓ hℓ
      have hℓ' := mem_Qw_iff.1 hℓ
      have h1 : Nat.gcd a ℓ = Nat.gcd (ℓ - 1) ℓ := by
        apply Nat.ModEq.gcd_eq
        unfold Nat.ModEq
        rw [haℓ ℓ hℓ]; exact (Nat.mod_eq_of_lt (by omega)).symm
      have h2 : Nat.Coprime (ℓ - 1) ℓ := by
        obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
        simp
      simpa [Nat.Coprime] using h1.trans h2
  obtain ⟨c, hcM, hc⟩ := Nat.exists_mul_mod_eq_of_coprime a hn (by omega : Mw w ≠ 0)
  have hnc : n * c ≡ a [MOD Mw w] := by
    unfold Nat.ModEq; rw [hc]
  refine ⟨c, ?_, fun P hP => ?_⟩
  · have : Nat.Coprime (n * c) (Mw w) := by
      have := Nat.ModEq.gcd_eq hnc
      simpa [Nat.Coprime] using this.trans hcopa
    exact Nat.Coprime.coprime_mul_left this
  · have hnP : n * P ≡ a [MOD Mw w] := (hP.mul_left n).trans hnc
    have hd24 : 24 ∣ Mw w := by unfold Mw; exact Dvd.intro _ rfl
    refine ⟨?_, fun ℓ hℓ => ?_⟩
    · have := (hnP.of_dvd hd24)
      unfold Nat.ModEq at this
      rw [this]; exact ha24
    · have hdℓ : ℓ ∣ Mw w := by
        unfold Mw Pw
        exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hℓ) _
      have := (hnP.of_dvd hdℓ)
      unfold Nat.ModEq at this
      rw [this]; exact haℓ ℓ hℓ
