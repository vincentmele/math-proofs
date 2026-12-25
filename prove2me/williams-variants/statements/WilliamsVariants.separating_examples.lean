import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

theorem separating_examples :
    (IsQTwo 8569 ∧ ¬ ShuniaWilliams.IsCarmichael 8569) ∧
    (IsSuperCarmichael 582920080863121 ∧ ¬ IsRigidOrderTwo 582920080863121) ∧
    IsRigidOrderTwo 443372888629441 := by
  sorry

end WilliamsVariants
