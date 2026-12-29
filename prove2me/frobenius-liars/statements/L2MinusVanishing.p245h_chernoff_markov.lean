import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

open Classical in
theorem p245h_chernoff_markov (Y w c : ℝ) (hw : 0 ≤ w) (hc : 0 < c) :
    ∑ R ∈ (primesIcc5 Y).powerset, (if VR R < c then rhoR Y R else 0) ≤
      c ^ w * ∏ ℓ ∈ primesIcc5 Y, (1 + (((1 - 2 / ((ℓ : ℝ) - 1)) ^ (-w) - 1) / ℓ)) := by
  sorry

end L2MinusVanishing
