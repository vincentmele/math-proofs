import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ArtinBV
import Theorems.Thm_ABCarmichael_p186v_psi_bv
import Theorems.Thm_ABCarmichael_p186v_transfer
open Real Filter
open scoped Topology

theorem _root_.P2MRelease.sol_ABCarmichael_bombieri_vinogradov (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ (y : ℕ → ℝ) (j : ℕ → ℕ), (∀ q, 2 ≤ y q ∧ y q ≤ x) → (∀ q, Nat.Coprime (j q) q) →
        ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * (Real.log x) ^ (-B)⌋₊,
            |(((Finset.range (⌊y q⌋₊ + 1)).filter
                (fun p : ℕ => p.Prime ∧ p ≡ j q [MOD q])).card : ℝ) -
              (∫ t in (2 : ℝ)..(y q), 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
          C * x / (Real.log x) ^ A :=
  ABCarmichael.p186v_transfer ABCarmichael.p186v_psi_bv A hA
