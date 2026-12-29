import Mathlib
import Definitions.Def_L2MinusVanishing
open Polynomial

namespace L2MinusVanishing

theorem p245a_range_card (N : ℕ) [NeZero N] (P : ZMod N → ZMod N → Prop)
    [DecidablePred fun ab : ℕ × ℕ => P (ab.1 : ZMod N) (ab.2 : ZMod N)]
    [DecidablePred fun xy : ZMod N × ZMod N => P xy.1 xy.2] :
    ((Finset.range N ×ˢ Finset.range N).filter fun ab : ℕ × ℕ => P (ab.1 : ZMod N) (ab.2 : ZMod N)).card =
      ((Finset.univ : Finset (ZMod N × ZMod N)).filter fun xy => P xy.1 xy.2).card := by
  sorry

end L2MinusVanishing
