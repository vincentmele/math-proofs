import Mathlib
import Definitions.Def_ShuniaWilliams
import P2MRelease.Close
import Proofs.Sol_ShuniaWilliams_discard_lemma

namespace ShuniaWilliams
theorem discard_lemma {G : Type*} [CommGroup G] [Finite G] (D : Subgroup G) (l : List G) :
    ∃ l' : List G, l'.Sublist l ∧ l.length < l'.length + D.index ∧ l'.prod ∈ D := by
  p2m_close @P2MRelease.sol_ShuniaWilliams_discard_lemma
end ShuniaWilliams
