/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `ShuniaAssembly`, Prove2Me definition e0db033f-48aa-5be5-b7fa-f56503cf7b9b
  https://prove2.me/api/v1/definitions/e0db033f-48aa-5be5-b7fa-f56503cf7b9b
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 13:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 13:04 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams

/-!
# The data of Sections 6.1–6.4 of J. M. Shunia, *Infinitely many Williams numbers* (2026)

`AssemblyData C X` records, at scale `X`, the objects fixed before the assembly of Section 6.5:
the auxiliary prime `p₀` (common modulus `M = p₀² - 1`, Section 6.3), the free pool of
`⌊X⁶⌋` primes of `F` (Section 6.5), the correction list `corr` in drawing order with the
possible extra divisors `q p` (Sections 6.2–6.3; `q p = 1` in Case I), the subgroup
`D = D₀ ≤ (ℤ/Mℤ)ˣ` covered by subset products of the correction list (Proposition 4.1, (6.8)),
and for the `j`-th correction prime the pairs `(U, V)` of disjoint sets of primes of `F`
(Section 6.4), given by their supports.
-/

namespace ShuniaWilliams

/-- A prime `f` of the list `F` (Section 6): `f ≡ 11 (mod 24)`, `f² - 1 ∣ M` and
`p₀ ≡ f (mod f² - 1)` (from (6.2) with `q_f = 1`). -/
def IsLargePrime (p₀ f : ℕ) : Prop :=
  f.Prime ∧ f % 24 = 11 ∧ (f ^ 2 - 1) ∣ (p₀ ^ 2 - 1) ∧ p₀ ≡ f [MOD f ^ 2 - 1]

/-- The primes of the pairs of row `j`. -/
def rowPrimes (pairs : ℕ → Finset (Finset ℕ × Finset ℕ)) (j : ℕ) : Finset ℕ :=
  (pairs j).biUnion (fun uv => uv.1 ∪ uv.2)

/-- All primes of all pairs, rows `0, …, s - 1`. -/
def blockPrimes (pairs : ℕ → Finset (Finset ℕ × Finset ℕ)) (s : ℕ) : Finset ℕ :=
  (Finset.range s).biUnion (rowPrimes pairs)

/-- The data fixed in Sections 6.1–6.4 at scale `X`, with the size bounds used in Section 6.6. -/
structure AssemblyData (C X : ℝ) where
  p₀ : ℕ
  pool : Finset ℕ
  corr : List ℕ
  q : ℕ → ℕ
  pairs : ℕ → Finset (Finset ℕ × Finset ℕ)
  D : Subgroup (ZMod (p₀ ^ 2 - 1))ˣ
  two_le_X : 2 ≤ X
  -- sizes (Sections 6.5–6.6)
  pool_card : pool.card = ⌊X ^ 6⌋₊
  index_le : (D.index : ℝ) ≤ X ^ (0.6 : ℝ)
  log_pool : ∀ f ∈ pool, Real.log f ≤ C * Real.log X
  log_rest : Real.log p₀ + (corr.map (fun p : ℕ => Real.log p)).sum +
      ∑ r ∈ blockPrimes pairs corr.length, Real.log r ≤ C * X ^ 3 * Real.log X
  -- the primes and their congruences ((6.1), (6.2))
  p₀_prime : p₀.Prime
  p₀_mod : p₀ % 24 = 11
  pool_large : ∀ f ∈ pool, IsLargePrime p₀ f
  block_large : ∀ r ∈ blockPrimes pairs corr.length, IsLargePrime p₀ r
  corr_prime : ∀ p ∈ corr, p.Prime ∧ p % 24 = 11 ∧ (q p = 1 ∨ (q p).Prime) ∧ q p ∣ p + 1 ∧
    Nat.Coprime (q p) ((p ^ 2 - 1) / q p) ∧ (p ^ 2 - 1) / q p ∣ p₀ ^ 2 - 1 ∧
    p₀ ≡ p [MOD (p ^ 2 - 1) / q p]
  -- distinct primes
  corr_nodup : corr.Nodup
  p₀_not_mem : p₀ ∉ pool ∧ p₀ ∉ corr ∧ p₀ ∉ blockPrimes pairs corr.length
  disjoint_pool_corr : Disjoint pool corr.toFinset
  disjoint_pool_block : Disjoint pool (blockPrimes pairs corr.length)
  disjoint_corr_block : Disjoint corr.toFinset (blockPrimes pairs corr.length)
  pair_disjoint : ∀ j < corr.length, ∀ uv ∈ pairs j, Disjoint uv.1 uv.2
  pairs_disjoint : ∀ j < corr.length, ∀ j' < corr.length, ∀ uv ∈ pairs j, ∀ uv' ∈ pairs j',
    (j, uv) ≠ (j', uv') → Disjoint (uv.1 ∪ uv.2) (uv'.1 ∪ uv'.2)
  -- units modulo `M` and modulo every `q p`
  coprime_M : ∀ r ∈ pool ∪ corr.toFinset ∪ blockPrimes pairs corr.length, Nat.Coprime r (p₀ ^ 2 - 1)
  coprime_q : ∀ p ∈ corr, ∀ r ∈ insert p₀ (pool ∪ corr.toFinset ∪ blockPrimes pairs corr.length),
    Nat.Coprime r (q p)
  -- Proposition 4.1: subset products of the correction list cover `D`
  corr_covers : ∀ g ∈ D, ∃ T ⊆ corr.toFinset, ∏ p ∈ T, (p : ZMod (p₀ ^ 2 - 1)) = (g : ZMod (p₀ ^ 2 - 1))
  -- Section 6.4: each replacement `V ↦ U` preserves the residue modulo `M` and the earlier `q`
  pair_cong : ∀ j < corr.length, ∀ uv ∈ pairs j,
    (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r) [MOD (p₀ ^ 2 - 1) * ((corr.take j).map q).prod]
  -- Proposition 5.1 at the `j`-th modulus: coverage after deleting at most `X ^ 0.6` pairs
  pair_covers : ∀ (j : ℕ) (hj : j < corr.length), ∀ E ⊆ pairs j, (E.card : ℝ) ≤ X ^ (0.6 : ℝ) →
    ∀ a : ZMod (q (corr.get ⟨j, hj⟩)), a ≠ 0 → ∃ T ⊆ pairs j \ E,
      ∏ uv ∈ T, ((∏ r ∈ uv.1, (r : ZMod (q (corr.get ⟨j, hj⟩)))) *
        (∏ r ∈ uv.2, (r : ZMod (q (corr.get ⟨j, hj⟩))))⁻¹) = a

end ShuniaWilliams
