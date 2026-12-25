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
