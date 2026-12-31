/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_SelbergPackBridge`, Prove2Me definition d02310a2-ae66-58fd-9ce0-ae82480f2ffb
  https://prove2.me/api/v1/definitions/d02310a2-ae66-58fd-9ce0-ae82480f2ffb
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:46 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:46 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4Selberg
import Definitions.Def_HughesCSP_SelbergPackStmt
import Aesop.Frontend.Command
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-! Bridge for Mobius: the four Props of `SelbergPackStmt` from the theorems of
A. Mellendijk's Selberg sieve (github.com/amellendijk/selberg-sieve4, Apache-2.0), as carried by
Lean Pool's SelbergSieve4 at 63b7965a, in the top-level audit's gate copy `selberg_sieve_gate` (two adaptations
only: root structure renamed `SS4SelbergSieve`, README_NS.md; the four local rules for `^`
written out as `HPow.hPow`, README_GATE.md). -/

namespace SelbergPackBridge

/-- The pack's `SS4SelbergSieve` with the same fields. -/
def toPack (s : SelbergPack.SelbergSieve) : _root_.HughesCSP.SS4SelbergSieve :=
  ⟨⟨s.support, s.prodPrimes, s.prodPrimes_squarefree, s.weights, s.weights_nonneg, s.totalMass,
    s.nu, s.nu_mult, s.nu_pos_of_prime, s.nu_lt_one_of_prime⟩, s.level, s.one_le_level⟩

end SelbergPackBridge

end HughesCSP
