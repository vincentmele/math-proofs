import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWAll

namespace PomeranceWagstaffBases

open PomeranceWagstaff in
theorem characterization :
    ∀ a r m : ℕ, 2 ≤ a → 0 < m →
      ((∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) ↔
        ((¬ Even (Nat.gcd r m) → CondH a r m ∧ CondG a r m) ∧
          (Even (Nat.gcd r m) → CondH a r m ∧ CondIIIstar a r m))) ∧
      (((¬ Even (Nat.gcd r m) → CondH a r m ∧ CondG a r m) ∧
          (Even (Nat.gcd r m) → CondH a r m ∧ CondIIIstar a r m)) ↔ CountForm a r m) := by
  intro a r m ha hm
  have hA : (∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) →
      ((¬ Even (Nat.gcd r m) → CondH a r m ∧ CondG a r m) ∧
        (Even (Nat.gcd r m) → CondH a r m ∧ CondIIIstar a r m)) := by
    rintro ⟨n, hnr, hn⟩
    obtain ⟨hH, hG⟩ := PW2a.necessity ha hm hnr hn
    exact ⟨fun _ => ⟨hH, hG⟩, fun hev => ⟨hH, (PW.lemmaN a r m ha hm hev ⟨n, hnr, hn⟩).2⟩⟩
  have hB : ((¬ Even (Nat.gcd r m) → CondH a r m ∧ CondG a r m) ∧
        (Even (Nat.gcd r m) → CondH a r m ∧ CondIIIstar a r m)) → CountForm a r m := by
    rintro ⟨h1, h2⟩
    by_cases hev : Even (Nat.gcd r m)
    · exact PW2a.count_of_target_gen PW.prop74 PW.lemma78 LarsenShiftedCarmichael.lemma_9_4_residues ha hm (Or.inr ⟨hev, (h2 hev).2⟩)
    · exact PW2a.count_of_target_gen PW.prop74 PW.lemma78 LarsenShiftedCarmichael.lemma_9_4_residues ha hm (Or.inl ⟨hev, (h1 hev).1, (h1 hev).2⟩)
  have hC : CountForm a r m → ∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n := PW2a.exists_of_count
  exact ⟨⟨hA, fun h => hC (hB h)⟩, ⟨hB, fun h => hA (hC h)⟩⟩

end PomeranceWagstaffBases
