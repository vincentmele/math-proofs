import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

open Filter Topology

theorem lemma_4_5_kappa_limit :
    Tendsto (fun z : ℝ => Real.log z ^ 2 * Vprod z) atTop (𝓝 kappa0) := by
  sorry

end L2MinusVanishing
