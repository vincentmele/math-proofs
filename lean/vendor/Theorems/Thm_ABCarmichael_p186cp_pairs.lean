import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_pairs
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_pairs (c : ℕ) (a u v : ℤ) (M₀ : ℕ) (B₀ : ℝ)
    (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (hqs : Function.Injective qs)
    (L' : ℕ) (g : ℤ) (T : ℝ)
    (hP' : ∀ p ∈ P', p.Prime) (hq : ∀ j, (qs j).Prime) (hdisj : ∀ j, qs j ∉ P')
    (hr : ∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) →
      B₀ < r ∧ Int.gcd ((c : ℤ) * r - a) (u * v) = 1 ∧ (((c : ℤ) * r - a) ∣ (L' : ℤ)))
    (hM : M₀ ∣ L') (hg : (L' : ℤ) ∣ v * g - u)
    (S : Finset (Finset ℕ × Finset (Fin k)))
    (hS : ∀ BK ∈ S, BK.1 ⊆ P' ∧ 2 ≤ BK.1.card ∧
       ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L') = (g : ZMod L') ∧
       ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ℝ) ≤ T) :
    (S.card : ℝ) ≤ ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ T ∧ 2 ≤ n.primeFactors.card ∧
        ∀ p ∈ n.primeFactors, B₀ < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
          ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_pairs

end ABCarmichael
