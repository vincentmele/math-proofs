import PWChebMain

open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => liftTermElabM do
  let some ia := (← getEnv).find? a.getId | throwError m!"unknown constant {a.getId}"
  let some ib := (← getEnv).find? b.getId | throwError m!"unknown constant {b.getId}"
  if ia.levelParams.length != ib.levelParams.length then throwError m!"SAME_TYPE_FAILED: universe parameters differ"
  let us ← ia.levelParams.mapM fun _ => mkFreshLevelMVar
  let ta := ia.type.instantiateLevelParams ia.levelParams us
  let tb := ib.type.instantiateLevelParams ib.levelParams us
  if ← isDefEq ta tb then logInfo m!"SAME_TYPE {a.getId} {b.getId}"
  else throwError m!"SAME_TYPE_FAILED {a.getId} {b.getId}"

namespace Check5b


namespace PomeranceWagstaffBases

theorem kummer_cyclotomic_degree (n ℓ a : ℕ) (hn : 0 < n) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓn : ℓ ∣ n) (ha : ∀ b : ℕ, b ^ ℓ ≠ a) (K : Type*) [Field K] [NumberField K]
    [Polynomial.IsSplittingField ℚ K
      ((Polynomial.X ^ n - 1) * (Polynomial.X ^ ℓ - Polynomial.C (a : ℚ)))] :
    Module.finrank ℚ K = ℓ * n.totient := by
  sorry

end PomeranceWagstaffBases


namespace PomeranceWagstaffBases

theorem kummer_cyclotomic_automorphism (W ℓ a c : ℕ) (hW : 0 < W) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓW : ℓ ∣ W) (ha : 0 < a) (hc : Nat.Coprime c W) (hc1 : c ≡ 1 [MOD ℓ])
    (L : Type) [Field L] [NumberField L]
    [Polynomial.IsSplittingField ℚ L
      ((Polynomial.X ^ W - 1) * (Polynomial.X ^ ℓ - Polynomial.C (a : ℚ)))]
    (α ζ : L) (hα : α ^ ℓ = (a : L)) (hζ : IsPrimitiveRoot ζ W) :
    ∃ σ : L ≃ₐ[ℚ] L, σ α = α ∧ σ ζ = ζ ^ c := by
  sorry

end PomeranceWagstaffBases


namespace PomeranceWagstaffBases

theorem power_residue_primes_of_frobenius
    (hF : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
      [IsGalois K L] (σ : L ≃ₐ[K] L) (S : Finset ℕ),
      ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ ∃ P : Ideal (NumberField.RingOfIntegers L), P.IsMaximal ∧
        (p : NumberField.RingOfIntegers L) ∈ P ∧ IsArithFrobAt ℤ σ P)
    (a ℓ W c : ℕ) (ha : 2 ≤ a) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hW : 0 < W) (hℓW : ℓ ∣ W) (hc : Nat.Coprime c W) (hc1 : c ≡ 1 [MOD ℓ]) :
    {p : ℕ | p.Prime ∧ (∃ j : ℕ, Nat.Coprime j (orderOf (c : ZMod W)) ∧ p ≡ c ^ j [MOD W]) ∧
      ∃ x : ZMod p, x ^ ℓ = (a : ZMod p)}.Infinite := by
  sorry

end PomeranceWagstaffBases


namespace PomeranceWagstaffBases

theorem power_residue_primes (a ℓ W c : ℕ) (ha : 2 ≤ a) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hW : 0 < W) (hℓW : ℓ ∣ W) (hc : Nat.Coprime c W) (hc1 : c ≡ 1 [MOD ℓ]) :
    {p : ℕ | p.Prime ∧ (∃ j : ℕ, Nat.Coprime j (orderOf (c : ZMod W)) ∧ p ≡ c ^ j [MOD W]) ∧
      ∃ x : ZMod p, x ^ ℓ = (a : ZMod p)}.Infinite := by
  sorry

end PomeranceWagstaffBases

end Check5b

#same_type Check5b.PomeranceWagstaffBases.kummer_cyclotomic_degree PomeranceWagstaffBases.kummer_cyclotomic_degree
#same_type Check5b.PomeranceWagstaffBases.kummer_cyclotomic_automorphism PomeranceWagstaffBases.kummer_cyclotomic_automorphism
#same_type Check5b.PomeranceWagstaffBases.power_residue_primes_of_frobenius PomeranceWagstaffBases.power_residue_primes_of_frobenius
#same_type Check5b.PomeranceWagstaffBases.power_residue_primes PomeranceWagstaffBases.power_residue_primes
