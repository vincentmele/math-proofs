/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.ab_reduction`, Prove2Me theorem a09ce5ba-cb93-5705-a77e-dc20b299d5cd
  https://prove2.me/theorems/a09ce5ba-cb93-5705-a77e-dc20b299d5cd
Submission 7e86ec81-bd0d-451c-8e7c-92c39cdc9873 by vincentmele,
  submitted 2026-12-31 03:07 UTC, accepted 2026-12-31 03:10 UTC.
Statement by vincentmele, published 2026-12-31 02:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 03:10 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_ab_reduction`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_red_minus
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_red_plus

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_ab_reduction (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hr : IsABCompatible a b r m) :
    ∃ (P₀ : ℕ) (r' : ℤ), 0 < P₀ ∧ Squarefree P₀ ∧ Nat.Coprime P₀ (m * b.natAbs) ∧
      P₀.primeFactors.card ≤ (if a = 1 then 1 else 2) ∧
      r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD P₀] ∧ IsABCompatible a b r' (P₀ * m) ∧
      Int.gcd r' (P₀ * m) = P₀ * Int.gcd r m ∧ ∃ t : ℤ, ABClass a b r' (P₀ * m) t ∧ ABStar a t := by
  rcases ha with rfl | rfl
  · obtain ⟨P₀, r', h1, h2, h3, h4, h5⟩ := p246b_ab1_red_plus b hb m hm r hr
    exact ⟨P₀, r', h1, h2, h3, by rw [if_pos rfl]; exact h4, h5⟩
  · obtain ⟨P₀, r', h1, h2, h3, h4, h5⟩ := p246b_ab1_red_minus b hb m hm r hr
    exact ⟨P₀, r', h1, h2, h3, by rw [if_neg (by norm_num)]; exact h4, h5⟩
