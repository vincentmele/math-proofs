import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWAll

namespace PomeranceWagstaffBases

open PomeranceWagstaff in
theorem stable_form :
    ∀ a r m : ℕ, 2 ≤ a → 0 < m →
      ((∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) ↔
        (∀ M : ℕ, 0 < M → m ∣ M → ∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' M)) ∧
      ((∀ M : ℕ, 0 < M → m ∣ M → ∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' M) ↔
        (∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' (Nat.lcm m (2 * a ^ 2 * (a - 1))))) ∧
      ((∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' (Nat.lcm m (2 * a ^ 2 * (a - 1)))) ↔
        CountForm a r m) := by
  intro a r m ha hm
  have h := PW2a.stable_form_gen (r := r) PW.prop74 PW.lemma78 LarsenShiftedCarmichael.lemma_9_4_residues ha hm
  have hA := PWS.theoremA a r m ha hm
  exact ⟨h.1, hA.1, hA.2.trans h.2.2⟩

end PomeranceWagstaffBases
