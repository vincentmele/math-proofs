import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_lprime
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_lprime (c : ℕ) (a : ℤ) (w M₀ : ℕ) (hM₀ : 1 ≤ M₀) (hM₀w : Nat.Coprime M₀ w)
    (P : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (hP : ∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ Nat.Coprime ((c : ℤ) * p - a).natAbs w)
    (hq : ∀ j, ((c : ℤ) * qs j - a) ≠ 0 ∧ Nat.Coprime ((c : ℤ) * qs j - a).natAbs w)
    (L L' : ℕ) (hL : L = P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs))
    (hL' : L' = Nat.lcm (Nat.lcm M₀ L)
      ((Finset.univ : Finset (Fin k)).lcm (fun j => ((c : ℤ) * qs j - a).natAbs))) :
    0 < L' ∧ Nat.Coprime L' w ∧ M₀ ∣ L' ∧
    (∀ p ∈ P, ((c : ℤ) * p - a) ∣ (L' : ℤ)) ∧ (∀ j, ((c : ℤ) * qs j - a) ∣ (L' : ℤ)) ∧
    L' ≤ M₀ * L * ∏ j, ((c : ℤ) * qs j - a).natAbs ∧
    (∀ r : ℕ, r.Prime → ¬ r ∣ M₀ → ¬ r ∣ L → (∀ j, ¬ r ∣ ((c : ℤ) * qs j - a).natAbs) →
      Nat.Coprime r L') := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_lprime

end ABCarmichael
