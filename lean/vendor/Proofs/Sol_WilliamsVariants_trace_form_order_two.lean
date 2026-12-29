/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.trace_form_order_two`, Prove2Me theorem b1ffbe75-eb67-5783-8cae-1e532d9ea5fd
  https://prove2.me/theorems/b1ffbe75-eb67-5783-8cae-1e532d9ea5fd
Submission 60a523b7-fbd4-453b-bb7f-a9fc58bc5cdd by vincentmele,
  submitted 2026-12-24 19:34 UTC, accepted 2026-12-24 19:35 UTC.
Statement by vincentmele, published 2026-12-24 16:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 19:35 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_trace_form_order_two`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import Theorems.Thm_WilliamsVariants_p211m_trace_nec
import Theorems.Thm_WilliamsVariants_p211m_suff

open Polynomial

theorem _root_.P2MRelease.sol_WilliamsVariants_trace_form_order_two (n : ℕ) (hn : 2 ≤ n) :
    (∀ A : Matrix (Fin 2) (Fin 2) ℤ, (((A ^ n).trace : ℤ) : ZMod n) = ((A.trace : ℤ) : ZMod n)) ↔
    (n.Prime ∨ ShuniaWilliams.IsCarmichaelOfOrder 2 n) := by
  have e : ∀ B : Matrix (Fin 2) (Fin 2) ℤ,
      ((B.trace : ℤ) : ZMod n) = -(B.charpoly.map (Int.castRingHom (ZMod n))).coeff 1 := by
    intro B
    rw [Matrix.trace_eq_neg_charpoly_coeff B, coeff_map]
    simp
  constructor
  · intro H
    exact WilliamsVariants.p211m_trace_nec n hn H
  · intro h A
    rw [e, e, WilliamsVariants.p211m_suff n hn h A]
