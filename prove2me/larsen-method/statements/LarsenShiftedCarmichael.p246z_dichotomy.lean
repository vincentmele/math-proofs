import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246z_dichotomy {G : Type} [CommGroup G] [Fintype G] (e r : ℕ) (hr : Odd r)
    (hcard : Fintype.card G = 2 ^ e * r) (Pop : Set G) (hPop : ∀ g ∈ Pop, ∃ g' : G, g' ^ r = g) :
    (∀ h : G, (∃ g : G, g ^ r = h) →
      ∃ l : List G, (∀ s ∈ l, s ∈ Pop) ∧ l.prod = h ∧ l.length < 2 ^ e) ∨
    (∃ χ : G →* ℤˣ, χ ≠ 1 ∧ ∀ g : G, g ^ r ∈ Pop → χ g = 1) := by
  sorry

end LarsenShiftedCarmichael
