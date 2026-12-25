import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cu_sumell
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cu_sumell (Ls : Finset ℕ) (x β e₀ A σ Cd C₁ ζ lam : ℝ) (W : ℕ → ℝ)
    (hLs : ∀ ℓ ∈ Ls, ℓ.Prime ∧ x ^ β < ℓ) (hβ1 : 0 < x ^ β - 1)
    (hAσ : 0 ≤ A + σ) (hCd : 0 ≤ Cd) (hζ : 0 ≤ ζ) (hC₁ : 0 ≤ C₁) (hlam : 0 ≤ lam) (hx : 0 ≤ x)
    (hW : ∀ ℓ ∈ Ls, W ℓ ≤ 1 / ((ℓ : ℝ) - 1) *
      ((x + 1) * (if (ℓ : ℝ) ≤ x ^ e₀ then A + σ else Cd) + ζ * (C₁ * lam))) :
    ∑ ℓ ∈ Ls, W ℓ ≤ (1 + 1 / (x ^ β - 1)) *
      (((x + 1) * (A + σ) + ζ * (C₁ * lam)) * (∑ ℓ ∈ Ls, (1 : ℝ) / ℓ) +
        (x + 1) * Cd * (∑ ℓ ∈ Ls.filter (fun ℓ : ℕ => x ^ e₀ < ℓ), (1 : ℝ) / ℓ)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cu_sumell

end ABCarmichael
