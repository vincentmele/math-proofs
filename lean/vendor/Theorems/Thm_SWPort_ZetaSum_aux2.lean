/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SWPort.ZetaSum_aux2`, Prove2Me theorem f1d12545-799c-4f8c-a3ab-936ca4d055f2
  https://prove2.me/theorems/f1d12545-799c-4f8c-a3ab-936ca4d055f2
Statement by dbenbenn, published 2026-10-08 19:21 UTC.
Proof used: accepted submission 60171846-35b4-4259-abf1-5800f8366482 by dbenbenn,
  submitted 2026-10-08 19:24 UTC, accepted 2026-10-08 19:28 UTC;
  its module is `vendor/Proofs/Sol_SWPort_ZetaSum_aux2.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 19:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SWPort_ZetaSum_aux2`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Batteries.Tactic.Lemma
import P2MRelease.Close
import Proofs.Sol_SWPort_ZetaSum_aux2

section

namespace SWPort

set_option lang.lemmaCmd true

open Complex Topology Filter Interval Set Asymptotics

local notation "ζ" => riemannZeta
local notation "ζ'" => deriv riemannZeta

theorem _root_.SWPort.ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  p2m_close @P2MRelease.sol_SWPort_ZetaSum_aux2

open ArithmeticFunction (vonMangoldt)
local notation "Λ" => vonMangoldt

end SWPort
end
