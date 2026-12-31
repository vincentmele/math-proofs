/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_9_1_square_char`, Prove2Me theorem 087c3079-9e09-5236-b353-14ec94c18c8c
  https://prove2.me/theorems/087c3079-9e09-5236-b353-14ec94c18c8c
Statement by vincentmele, published 2026-12-29 18:21 UTC.
Proof used: accepted submission d6d29164-ebfb-4efa-a7a8-75ccf2ed7e8e by vincentmele,
  submitted 2026-12-29 18:45 UTC, accepted 2026-12-29 18:46 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_9_1_square_char.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_1_square_char`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_9_1_square_char

namespace LarsenShiftedCarmichael

theorem lemma_9_1_square_char (L₁ L₂ ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (hL₁ : Squarefree L₁)
    (hL₂ : Squarefree L₂) (h3 : ∀ q ∈ (L₁ * L₂).primeFactors, q % 4 = 3)
    (χ : ((ZMod L₁)ˣ × (ZMod L₂)ˣ × Multiplicative (ZMod ℓ₀)) →* ℂ)
    (c : ℕ) (hc : c ≡ 1 [MOD 2 ^ padicValNat 2 ℓ₀]) (hc' : ℓ₀ / 2 ^ padicValNat 2 ℓ₀ ∣ c)
    (hζ : χ (1, 1, Multiplicative.ofAdd (c : ZMod ℓ₀)) ^ 2 ≠ 1)
    (u₁ : (ZMod L₁)ˣ) (u₂ : (ZMod L₂)ˣ) :
    χ (u₁, u₂, Multiplicative.ofAdd 1) ≠ 1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_1_square_char

end LarsenShiftedCarmichael
