import Mathlib
import PWChebMain

/- Stage 5b of the existence chain: must-fail control.  Each `example` below misuses a proved theorem (a corrupted conclusion, or a dropped
hypothesis) and MUST be rejected by the compiler: the log counts the errors (expected: 3). -/

namespace Control5bFail

-- 1. corrupted conclusion: the degree is ℓ φ(n), not ℓ φ(n) + 1
example (n ℓ a : ℕ) (hn : 0 < n) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓn : ℓ ∣ n) (ha : ∀ b : ℕ, b ^ ℓ ≠ a) (K : Type*) [Field K] [NumberField K]
    [Polynomial.IsSplittingField ℚ K
      ((Polynomial.X ^ n - 1) * (Polynomial.X ^ ℓ - Polynomial.C (a : ℚ)))] :
    Module.finrank ℚ K = ℓ * n.totient + 1 :=
  PomeranceWagstaffBases.kummer_cyclotomic_degree n ℓ a hn hℓ hℓ2 hℓn ha K

-- 2. dropped hypothesis `ℓ ≠ 2` of the automorphism statement (no proof of it is available)
example (W ℓ a c : ℕ) (hW : 0 < W) (hℓ : ℓ.Prime)
    (hℓW : ℓ ∣ W) (ha : 0 < a) (hc : Nat.Coprime c W) (hc1 : c ≡ 1 [MOD ℓ])
    (L : Type) [Field L] [NumberField L]
    [Polynomial.IsSplittingField ℚ L
      ((Polynomial.X ^ W - 1) * (Polynomial.X ^ ℓ - Polynomial.C (a : ℚ)))]
    (α ζ : L) (hα : α ^ ℓ = (a : L)) (hζ : IsPrimitiveRoot ζ W) :
    ∃ σ : L ≃ₐ[ℚ] L, σ α = α ∧ σ ζ = ζ ^ c :=
  PomeranceWagstaffBases.kummer_cyclotomic_automorphism W ℓ a c hW hℓ (by assumption) hℓW ha hc hc1 L α ζ hα hζ

-- 3. dropped hypothesis `c ≡ 1 (mod ℓ)` of the headline
example (a ℓ W c : ℕ) (ha : 2 ≤ a) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hW : 0 < W) (hℓW : ℓ ∣ W) (hc : Nat.Coprime c W) :
    {p : ℕ | p.Prime ∧ (∃ j : ℕ, Nat.Coprime j (orderOf (c : ZMod W)) ∧ p ≡ c ^ j [MOD W]) ∧
      ∃ x : ZMod p, x ^ ℓ = (a : ZMod p)}.Infinite :=
  PomeranceWagstaffBases.power_residue_primes a ℓ W c ha hℓ hℓ2 hW hℓW hc (by assumption)

end Control5bFail
