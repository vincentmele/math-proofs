import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWAll

namespace PomeranceWagstaffBases

open PomeranceWagstaff in
theorem pw_conjecture_bases :
    ∀ a : ℕ, 2 ≤ a →
      (BaseCondition a → ∀ r m : ℕ, 0 < m → PWConditions a r m → CountForm a r m) ∧
      (¬ BaseCondition a → ∃ r m : ℕ, 0 < m ∧ PWConditions a r m ∧ NoPseudoprimeInClass a r m) := by
  intro a ha
  refine ⟨fun hB r m hm hPW => ?_, fun hB => PW.printedFails a ha hB⟩
  exact PW2a.thm11a_gen PW.prop74 PW.lemma78 LarsenShiftedCarmichael.lemma_9_4_residues ha hm hB hPW

end PomeranceWagstaffBases
