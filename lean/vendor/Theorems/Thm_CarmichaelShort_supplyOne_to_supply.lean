import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_supplyOne_to_supply
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem supplyOne_to_supply (θ : ℝ) (h : SupplyOne θ) : ABCarmichael.Supply 1 1 1 θ := by
  p2m_close @P2MRelease.sol_CarmichaelShort_supplyOne_to_supply

end CarmichaelShort
