import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWRes1
import PWRes2
import PWRes3
import PWRes4

namespace PomeranceWagstaffBases

theorem residues_with_character :
    ∀ a q α : ℕ, 1 ≤ a → 0 < q → 4 * a ∣ q → Nat.Coprime α q → jacobiSym (a : ℤ) α = 1 →
      (((3 ∣ q → (α ≡ 1 [MOD 3] ↔ α ≡ 1 [MOD 4])) ∧
          (sqfPart a = 5 ∨ sqfPart a = 15 → (α ≡ 1 [MOD 5] ↔ α ≡ 1 [MOD 4]))) →
        ∃ u : Fin (if α ≡ 1 [MOD 4] then 2 else 3) → ℕ,
          (∀ i, IsAdmissible q (u i) ∧ jacobiSym (a : ℤ) (u i) = 1) ∧ ∏ i, u i ≡ α [MOD q]) ∧
      (¬ ((3 ∣ q → (α ≡ 1 [MOD 3] ↔ α ≡ 1 [MOD 4])) ∧
          (sqfPart a = 5 ∨ sqfPart a = 15 → (α ≡ 1 [MOD 5] ↔ α ≡ 1 [MOD 4]))) →
        ∀ (k : ℕ) (u : Fin k → ℕ), 2 ≤ k →
          (∀ i, IsAdmissible q (u i) ∧ jacobiSym (a : ℤ) (u i) = 1) → ¬ ∏ i, u i ≡ α [MOD q]) := by
  intro a q α ha hq0 hq hαq hJ
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun hnot k u _ hu => PW5.residues_converse ha hq hnot k u hu⟩
  have h4q : 4 ∣ q := (Dvd.intro a rfl).trans hq
  by_cases hs : sqfPart a = 5 ∨ sqfPart a = 15
  · obtain ⟨k, hk, u, hu, hp⟩ :=
      PW5.residues_fwd_five LarsenShiftedCarmichael.lemma_9_4_residues ha hq0 hq hαq hJ hs h1 (h2 hs)
    have hkeq := PW5.k_of_prod hk h4q u (fun i => (hu i).1.2.1) hp
    subst hkeq
    exact ⟨u, hu, hp⟩
  · have h5 : ¬ ∃ c : ℕ, a = 5 * c ^ 2 := by
      rintro ⟨c, hc⟩
      exact hs (Or.inl (PW.sqfPart_eq_of PW.sf_five hc (by omega)))
    have h15 : ¬ ∃ c : ℕ, a = 15 * c ^ 2 := by
      rintro ⟨c, hc⟩
      exact hs (Or.inr (PW.sqfPart_eq_of PW.sf_fifteen hc (by omega)))
    have hAS : PW2a.AStruct a := PW2a.astruct_of_not (by omega) h5 h15
    have hαint : Int.gcd (α : ℤ) q = 1 := by rw [Int.gcd_natCast_natCast]; exact hαq
    have hχ : PW2a.chiA a q hq hq0 ((α : ℤ) : ZMod q) = 1 := by
      rw [Int.cast_natCast, PW2a.chiA_apply_nat hq hq0 hαq, hJ]; simp
    have hR1 : 3 ∣ q → ((α : ℤ) ≡ 1 [ZMOD 3] ↔ (α : ℤ) ≡ 1 [ZMOD 4]) := by
      intro h3
      have e3 : (α : ℤ) ≡ 1 [ZMOD 3] ↔ α ≡ 1 [MOD 3] := PW5.zmod_one_iff
      have e4 : (α : ℤ) ≡ 1 [ZMOD 4] ↔ α ≡ 1 [MOD 4] := PW5.zmod_one_iff
      rw [e3, e4]
      exact h1 h3
    exact PW5.kit_of_int hq hq0 (PW2a.lemma77_k LarsenShiftedCarmichael.lemma_9_4_residues hq hq0 hAS hαint hχ hR1)

end PomeranceWagstaffBases
