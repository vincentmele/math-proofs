import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_pairs
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_pairs (c : ℕ) (a u v : ℤ) (M₀ : ℕ) (x : ℝ) (R : ℕ) (P' : Finset ℕ) {k : ℕ}
    (qs : Fin k → ℕ) (hqs : Function.Injective qs) (L' : ℕ) (g : ℤ)
    (hP' : ∀ p ∈ P', p.Prime) (hq : ∀ j, (qs j).Prime) (hdisj : ∀ j, qs j ∉ P')
    (hr : ∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) →
      Real.sqrt x < r ∧ (r : ℝ) ≤ x ∧ Int.gcd ((c : ℤ) * r - a) (u * v) = 1 ∧
        (((c : ℤ) * r - a) ∣ (L' : ℤ)))
    (hM : M₀ ∣ L') (hg : (L' : ℤ) ∣ v * g - u) :
    ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L') = (g : ZMod L') ∧
          BK.1.card + BK.2.card = R)).card : ℕ) : ℝ) ≤
      ((exactOmegaSet c a u v M₀ x R).ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_pairs

end ABCarmichaelOmega
