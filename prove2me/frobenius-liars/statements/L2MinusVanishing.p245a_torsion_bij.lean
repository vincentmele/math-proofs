import Mathlib
import Definitions.Def_L2MinusVanishing
open Polynomial

namespace L2MinusVanishing

theorem p245a_torsion_bij {S k : Type*} [CommRing S] [CommRing k] (π : S →+* k)
    (hsurj : Function.Surjective π) (p r m : ℕ) (hp : p.Prime) (hr : 1 ≤ r)
    (hpS : (p : S) ^ r = 0) (hker : ∀ s, π s = 0 → (p : S) ∣ s) (hm : 0 < m) (hcop : Nat.Coprime m p) :
    Set.BijOn π {x : S | x ^ m = 1} {z : k | z ^ m = 1} := by
  sorry

end L2MinusVanishing
