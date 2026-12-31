import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246u_index (M : ℕ) (hM : 0 < M) (D : Finset ℕ) (η : ℝ)
    (hD : ∀ d ∈ D, Nat.Coprime d M)
    (hequi : ∀ c : ℕ, Nat.Coprime c M →
      ((D.filter fun d => d ≡ c [MOD M]).card : ℝ) ≤ (1 + η) * D.card / Nat.totient M)
    (k : ℕ) (hk : Nat.Coprime k M) (σ : ℤ) (G : Subgroup (ZMod M)ˣ) (p : ℕ) (hp : 0 < p)
    (hG : p ≤ G.index) :
    ((D.filter fun d => ∃ u ∈ G, (u : ZMod M) = ((((d * k : ℕ) : ℤ) + σ : ℤ) : ZMod M)).card : ℝ) ≤
      (1 + η) * D.card / p := by
  sorry

end LarsenShiftedCarmichael
