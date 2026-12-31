import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246f_general

/-! Proposition 4.1 with exponent `1/108`: `p246f_general` asks only that `ℓ₀` be even when `a = −1`, which follows
from `ℓ₀ ≡ 2 (mod 4)`; the hypothesis `4 ∤ ℓ₀` of `SeedProperty` is not used. -/

open LarsenShiftedCarmichael

theorem solution : SeedProperty (1 / 108) := by
  intro a b m q₀ a₀ ℓ₀ ha hb hm hmo hms hbm hE hq₀ hq₀e ha₀ ha₀' hℓ₀ _h4 hpar ε hε
  have hpar' : a = -1 → Even ℓ₀ := fun h => by
    have h2 := hpar h
    rw [Nat.even_iff]
    omega
  exact LarsenShiftedCarmichael.p246f_general a b m q₀ a₀ ℓ₀ ha hb hm hmo hms hbm hE hq₀ hq₀e ha₀ ha₀' hℓ₀
    hpar' ε hε
