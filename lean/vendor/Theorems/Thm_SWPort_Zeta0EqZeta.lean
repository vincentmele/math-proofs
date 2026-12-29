/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SWPort.Zeta0EqZeta`, Prove2Me theorem 48961763-46e6-474b-8635-05d70361b6b1
  https://prove2.me/theorems/48961763-46e6-474b-8635-05d70361b6b1
Statement by dbenbenn, published 2026-10-08 19:22 UTC.
Proof used: accepted submission e65f35e1-e953-4b07-a7d5-603829ce7302 by dbenbenn,
  submitted 2026-10-08 20:33 UTC, accepted 2026-10-08 20:36 UTC;
  its module is `vendor/Proofs/Sol_SWPort_Zeta0EqZeta.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 19:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SWPort_Zeta0EqZeta`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Batteries.Tactic.Lemma
import Definitions.Def_SWPort_001
import P2MRelease.Close
import Proofs.Sol_SWPort_Zeta0EqZeta

section

namespace SWPort

set_option lang.lemmaCmd true

open Complex Topology Filter Interval Set Asymptotics

local notation "ζ" => riemannZeta
local notation "ζ'" => deriv riemannZeta

local notation "ζ₀" => riemannZeta0

theorem _root_.SWPort.Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    ζ₀ N s = riemannZeta s := by
  p2m_close @P2MRelease.sol_SWPort_Zeta0EqZeta

open ArithmeticFunction (vonMangoldt)
local notation "Λ" => vonMangoldt

end SWPort
end
