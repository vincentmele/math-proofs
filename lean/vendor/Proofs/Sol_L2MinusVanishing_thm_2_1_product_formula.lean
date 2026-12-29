/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.thm_2_1_product_formula`, Prove2Me theorem 5805378b-c0f7-55ec-a17c-6fa69db0a052
  https://prove2.me/theorems/5805378b-c0f7-55ec-a17c-6fa69db0a052
Submission f78c1245-48dc-43a4-bf8a-515009649d16 by vincentmele,
  submitted 2026-12-27 02:20 UTC, accepted 2026-12-27 02:21 UTC.
Statement by vincentmele, published 2026-12-26 20:08 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:21 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_thm_2_1_product_formula`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_fs_lemma_14
import Theorems.Thm_L2MinusVanishing_fs_lemma_15
import Theorems.Thm_L2MinusVanishing_fs_theorem_16

open L2MinusVanishing

private lemma uP_eq (n p : ℕ) (hn : IsOddComposite n) (hp : p.Prime) (hpn : p ∣ n) :
    uP n p = (LmPlus n p : ℤ) := by
  have h14 := fs_lemma_14 n p hn hp hpn
  have h : (((AP n p : ℤ) - (aP n p : ℤ) : ℤ) : ℚ) = ((2 * (LmPlus n p : ℤ) : ℤ) : ℚ) := by
    push_cast
    unfold AP aP
    linarith [h14]
  have h' := Int.cast_injective h
  unfold uP
  rw [h']
  omega

private lemma vP_eq (n p : ℕ) (hn : IsOddComposite n) (hp : p.Prime) (hpn : p ∣ n) :
    vP n p = (LmMinus n p : ℤ) := by
  have h15 := fs_lemma_15 n p hn hp hpn
  have h : (((GP n p : ℤ) - (aP n p : ℤ) : ℤ) : ℚ) = ((2 * (LmMinus n p : ℤ) : ℤ) : ℚ) := by
    push_cast
    unfold GP aP
    rw [Nat.gcd_comm (n ^ 2 - 1) (p ^ 2 - 1)]
    linarith [h15]
  have h' := Int.cast_injective h
  unfold vP
  rw [h']
  omega

theorem _root_.P2MRelease.sol_L2MinusVanishing_thm_2_1_product_formula (n : ℕ) (hn : IsOddComposite n) :
    (L2minus n : ℚ) =
      (1 / 2) * ∏ p ∈ n.primeFactors, ((uP n p + vP n p : ℤ) : ℚ) -
        (1 / 2) * (∏ p ∈ Epart n, ((uP n p + vP n p : ℤ) : ℚ)) *
          ∏ p ∈ Opart n, ((uP n p - vP n p : ℤ) : ℚ) := by
  have hmem : ∀ p ∈ n.primeFactors, p.Prime ∧ p ∣ n := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  have hsum : ∀ p ∈ n.primeFactors, ((uP n p + vP n p : ℤ) : ℚ) = (LmPlus n p : ℚ) + LmMinus n p := by
    intro p hp
    rw [uP_eq n p hn (hmem p hp).1 (hmem p hp).2, vP_eq n p hn (hmem p hp).1 (hmem p hp).2]
    push_cast; ring
  have hdif : ∀ p ∈ n.primeFactors, ((uP n p - vP n p : ℤ) : ℚ) = (LmPlus n p : ℚ) - LmMinus n p := by
    intro p hp
    rw [uP_eq n p hn (hmem p hp).1 (hmem p hp).2, vP_eq n p hn (hmem p hp).1 (hmem p hp).2]
    push_cast; ring
  rw [fs_theorem_16 n hn]
  rw [Finset.prod_congr rfl hsum]
  rw [Finset.prod_congr rfl (fun p hp => hsum p (Finset.mem_filter.1 hp).1 : ∀ p ∈ Epart n, _ = _)]
  rw [Finset.prod_congr rfl (fun p hp => hdif p (Finset.mem_filter.1 hp).1 : ∀ p ∈ Opart n, _ = _)]
