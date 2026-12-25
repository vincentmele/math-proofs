import Mathlib
import Definitions.Def_TGRZ_TG17b_Zeta3

open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

open Real

noncomputable def kap1 (x U V : ℝ) : ℝ := 2 / π ^ 2 + zeta3 * √(x / V) / U

end TernaryGoldbach.MinorArcs
