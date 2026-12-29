/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.howe_construction`, Prove2Me theorem 52ac97ac-916e-5501-af02-2799b8d0fd8c
  https://prove2.me/theorems/52ac97ac-916e-5501-af02-2799b8d0fd8c
Submission 3169ee04-ef6f-4e5a-a5ee-09e4a7f0eeb3 by vincentmele,
  submitted 2026-12-24 16:46 UTC, accepted 2026-12-24 17:00 UTC.
Statement by vincentmele, published 2026-12-24 16:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:00 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_howe_construction`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_howe_theorem_1
open Real Filter
open scoped Topology

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_howe_construction (m L n : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (hC : InHoweC m L n)
    (hnp : ¬ n.Prime) : IsRigidCarmichael m n := by
  obtain ⟨hsq, hn1, hnL, hP⟩ := hC
  have key : ∀ p ∈ n.primeFactors, ∀ r : ℕ, 1 ≤ r → r ≤ m → n ≡ 1 [MOD p ^ r - 1] := by
    intro p hp r hr1 hrm
    exact Nat.ModEq.of_dvd ((hP p hp).2.2 r hr1 hrm) hnL
  have hcrit : HoweCriterion m n :=
    ⟨hsq, fun p hp r hr1 hrm => ⟨0, by simpa using key p hp r hr1 hrm⟩⟩
  exact ⟨(howe_theorem_1 m n hm hn1 hnp).2 hcrit, key⟩
