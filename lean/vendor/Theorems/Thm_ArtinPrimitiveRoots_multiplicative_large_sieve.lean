import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_multiplicative_large_sieve

namespace ArtinPrimitiveRoots

open Finset

theorem multiplicative_large_sieve (R K H : ℕ) (hR : 1 ≤ R) (a : ℕ → ℂ) :
    ∑ d ∈ Icc 1 R, ((d : ℝ) / d.totient) *
        ∑ χ ∈ primChars d, ‖∑ n ∈ Ioc K (K + H), a n * χ n‖ ^ 2
      ≤ (2 * (R : ℝ) ^ 2 + 13 * H) * ∑ n ∈ Ioc K (K + H), ‖a n‖ ^ 2 := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_multiplicative_large_sieve

end ArtinPrimitiveRoots
