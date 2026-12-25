import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly

/-!
# Class-constrained assembly data (Proposition 6.3 of Shunia, *Infinitely many Williams numbers*)

`AssemblyDataIn C X cls` is `AssemblyData C X` together with the requirement that
`p₀` and every prime appearing in the pool, correction list, or pair rows lies in a
prescribed class `cls`. This is the data needed by the class-constrained assembly
(Section 6.7, Proposition 6.3). All fields of `AssemblyData` are inherited unchanged.
-/

namespace ShuniaWilliams

structure AssemblyDataIn (C X : ℝ) (cls : ℕ → Prop) extends AssemblyData C X where
  all_in : cls p₀ ∧ (∀ f ∈ pool, cls f) ∧ (∀ p ∈ corr, cls p) ∧
    (∀ r ∈ blockPrimes pairs corr.length, cls r)

end ShuniaWilliams
