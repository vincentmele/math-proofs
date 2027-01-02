/-
Stage 5b of the existence chain (4): `power_residue_primes` of the Prove2Me mission (statement verbatim from
every-base/statements/Theorems/Thm_PomeranceWagstaffBases_power_residue_primes.lean),
proved without a hypothesis: `power_residue_primes_of_frobenius` (PWChebFrob) applied to the platform's Chebotarev theorem
`NumberField.exists_prime_isArithFrobAt_of_isGalois` (id 606b87ff-3296-5e01-821e-47b142c462ae; vendored in ../vendor-cheb, module
`Theorems.Thm_NumberField_exists_prime_isArithFrobAt_of_isGalois`; accepted by the platform's checker, not refereed).
Written by a session of Claude Sonnet 5.5, 1 Jan 2027.
-/
import Mathlib
import PWChebFrob
import Theorems.Thm_NumberField_exists_prime_isArithFrobAt_of_isGalois

namespace PomeranceWagstaffBases

theorem power_residue_primes (a ℓ W c : ℕ) (ha : 2 ≤ a) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hW : 0 < W) (hℓW : ℓ ∣ W) (hc : Nat.Coprime c W) (hc1 : c ≡ 1 [MOD ℓ]) :
    {p : ℕ | p.Prime ∧ (∃ j : ℕ, Nat.Coprime j (orderOf (c : ZMod W)) ∧ p ≡ c ^ j [MOD W]) ∧
      ∃ x : ZMod p, x ^ ℓ = (a : ZMod p)}.Infinite := by
  exact power_residue_primes_of_frobenius
    (fun K L _ _ _ _ _ _ σ S => NumberField.exists_prime_isArithFrobAt_of_isGalois K L σ S)
    a ℓ W c ha hℓ hℓ2 hW hℓW hc hc1

end PomeranceWagstaffBases

#print axioms PomeranceWagstaffBases.power_residue_primes
