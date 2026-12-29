/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.two_residues`, Prove2Me theorem b5287457-b9dd-525e-a7cc-2a1336cc8a32
  https://prove2.me/theorems/b5287457-b9dd-525e-a7cc-2a1336cc8a32
Statement by vincentmele, published 2026-12-24 16:48 UTC.
Proof used: accepted submission a18866ae-0616-4d9b-8dbb-cad6fc52f639 by vincentmele,
  submitted 2026-12-24 18:51 UTC, accepted 2026-12-24 18:54 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_two_residues.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:48 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_two_residues`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_two_residues


namespace WilliamsVariants

theorem two_residues (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (h1 : (p - 1) ∣ (n - 1)) (h2 : (p + 1) ∣ (n + 1)) :
    ((p ^ 2 - 1) / 2 ∣ (n - p)) ∧
    ((p ^ 2 - 1) ∣ (n - p) ↔ n % (p ^ 2 - 1) = p) ∧
    (¬ (p ^ 2 - 1) ∣ (n - p) ↔ n % (p ^ 2 - 1) = p + (p ^ 2 - 1) / 2) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_two_residues

end WilliamsVariants
