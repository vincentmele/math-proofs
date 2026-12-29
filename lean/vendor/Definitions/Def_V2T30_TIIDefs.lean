/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `V2T30_TIIDefs`, Prove2Me definition fd6c53a6-f5ec-5d13-8561-a5e34d5d1a56
  https://prove2.me/api/v1/definitions/fd6c53a6-f5ec-5d13-8561-a5e34d5d1a56
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By Barry_Wu, published 2026-12-12 01:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-12 01:44 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_TGRZ_TG17b_Zeta3

open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

open Real

noncomputable def kap1 (x U V : ℝ) : ℝ := 2 / π ^ 2 + zeta3 * √(x / V) / U

end TernaryGoldbach.MinorArcs
