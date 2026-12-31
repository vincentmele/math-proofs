import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246u_reduce (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (p : ℕ) (hp : p.Prime)
    (H : Subgroup (ZMod (∏ q ∈ Q, q))ˣ) (hH : p ∣ H.index) :
    ∃ G : Subgroup (ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q))ˣ, p ∣ G.index ∧
      ∀ n : ℤ, (∃ u ∈ H, (u : ZMod (∏ q ∈ Q, q)) = (n : ZMod (∏ q ∈ Q, q))) →
        ∃ v ∈ G, (v : ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)) =
          (n : ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)) := by
  sorry

end LarsenShiftedCarmichael
