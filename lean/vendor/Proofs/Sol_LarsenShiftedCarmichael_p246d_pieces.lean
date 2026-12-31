/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246d_pieces`, Prove2Me theorem ab1b029f-00ef-5b8b-b8cf-d880c8c0b2da
  https://prove2.me/theorems/ab1b029f-00ef-5b8b-b8cf-d880c8c0b2da
Submission 2252cb7c-3381-4236-baa9-95efe2e5849c by vincentmele,
  submitted 2026-12-30 01:51 UTC, accepted 2026-12-30 01:52 UTC.
Statement by vincentmele, published 2026-12-30 01:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:52 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246d_pieces`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246d_hoeff
import Theorems.Thm_LarsenShiftedCarmichael_p246d_products

/-!
Pieces with at least `(1/2 - γ) J` prime factors. By the count of products (`p246d_products`) there are at least
`2^J / D` subsets `S ⊆ P` with the prescribed residues, `D = 2 ℓ₀² φ(L₂) J^(λ²)`. By the Chernoff–Hoeffding bound
(`p246d_hoeff`) at most `2^J exp (-2 γ² J)` subsets have fewer than `(1/2 - γ) J` elements. For `λ` large (in terms of `γ`
and `ℓ₀`) one has `D < exp (2 γ² J)`, because `φ(L₂) ≤ L ≤ exp λ`, `J = λ^10` and `J^(λ²) ≤ exp (10 λ³)`; so some subset
with the prescribed residues is not among the few small ones.
-/

open LarsenShiftedCarmichael Finset

namespace P246dPieces

private lemma num_ineq (ℓ₀ : ℕ) (γ : ℝ) (hγ : 0 < γ) (lam : ℕ) (hl1 : 1 ≤ lam)
    (h1 : (2 * (ℓ₀ : ℝ) ^ 2 + 11) / γ ^ 2 ≤ lam) (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ : φ ≤ Real.exp lam) :
    2 * (ℓ₀ : ℝ) ^ 2 * φ * (((lam ^ 10 : ℕ) : ℝ)) ^ (lam ^ 2) < Real.exp (2 * γ ^ 2 * ((lam ^ 10 : ℕ) : ℝ)) := by
  set x : ℝ := (lam : ℝ) with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast hl1
  have hxe : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  set a : ℝ := 2 * (ℓ₀ : ℝ) ^ 2 + 11 with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  have hγ2 : 0 < γ ^ 2 := by positivity
  have hax : a ≤ γ ^ 2 * x := by
    have := (div_le_iff₀ hγ2).1 h1
    linarith
  have hcast : (((lam ^ 10 : ℕ) : ℝ)) = x ^ 10 := by rw [hx]; push_cast; ring
  rw [hcast]
  -- the three factors
  have f1 : 2 * (ℓ₀ : ℝ) ^ 2 ≤ Real.exp (2 * (ℓ₀ : ℝ) ^ 2) := by
    linarith [Real.add_one_le_exp (2 * (ℓ₀ : ℝ) ^ 2)]
  have f3 : (x ^ 10) ^ (lam ^ 2) ≤ Real.exp (10 * x ^ 3) := by
    have e1 : x ^ 10 ≤ Real.exp (10 * x) := by
      calc x ^ 10 ≤ (Real.exp x) ^ 10 := pow_le_pow_left₀ (by linarith) hxe 10
        _ = Real.exp (10 * x) := by rw [← Real.exp_nat_mul]; norm_num
    calc (x ^ 10) ^ (lam ^ 2) ≤ (Real.exp (10 * x)) ^ (lam ^ 2) := pow_le_pow_left₀ (by positivity) e1 _
      _ = Real.exp (((lam ^ 2 : ℕ) : ℝ) * (10 * x)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (10 * x ^ 3) := by congr 1; rw [hx]; push_cast; ring
  have hprod : 2 * (ℓ₀ : ℝ) ^ 2 * φ * (x ^ 10) ^ (lam ^ 2) ≤
      Real.exp (2 * (ℓ₀ : ℝ) ^ 2) * Real.exp x * Real.exp (10 * x ^ 3) := by
    have p0 : (0 : ℝ) ≤ 2 * (ℓ₀ : ℝ) ^ 2 := by positivity
    have p3 : (0 : ℝ) ≤ (x ^ 10) ^ (lam ^ 2) := by positivity
    have h12 : 2 * (ℓ₀ : ℝ) ^ 2 * φ ≤ Real.exp (2 * (ℓ₀ : ℝ) ^ 2) * Real.exp x :=
      mul_le_mul f1 (hφ.trans (le_of_eq (by rw [hx]))) hφ0 (Real.exp_pos _).le
    exact mul_le_mul h12 f3 p3 (by positivity)
  have hexp : 2 * (ℓ₀ : ℝ) ^ 2 + x + 10 * x ^ 3 < 2 * γ ^ 2 * x ^ 10 := by
    have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
    have hx39 : x ^ 3 ≤ x ^ 9 := pow_le_pow_right₀ hx1 (by norm_num)
    have hxx3 : x ≤ x ^ 3 := by nlinarith [sq_nonneg x]
    have h2 : 2 * (ℓ₀ : ℝ) ^ 2 + x + 10 * x ^ 3 ≤ a * x ^ 3 := by
      rw [ha]; nlinarith [sq_nonneg (ℓ₀ : ℝ)]
    have h3 : a * x ^ 9 ≤ γ ^ 2 * x * x ^ 9 := mul_le_mul_of_nonneg_right hax (by positivity)
    have h4 : γ ^ 2 * x * x ^ 9 = γ ^ 2 * x ^ 10 := by ring
    have h5 : a * x ^ 3 ≤ a * x ^ 9 := mul_le_mul_of_nonneg_left hx39 ha0.le
    have h6 : 0 < a * x ^ 3 := by positivity
    nlinarith
  calc 2 * (ℓ₀ : ℝ) ^ 2 * φ * (x ^ 10) ^ (lam ^ 2)
      ≤ Real.exp (2 * (ℓ₀ : ℝ) ^ 2) * Real.exp x * Real.exp (10 * x ^ 3) := hprod
    _ = Real.exp (2 * (ℓ₀ : ℝ) ^ 2 + x + 10 * x ^ 3) := by rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp (2 * γ ^ 2 * x ^ 10) := Real.exp_lt_exp.2 hexp

end P246dPieces

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246d_pieces (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (w : ℕ) (hw : ∃ u : ℕ, w ≡ 2 * u [MOD ℓ₀])
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ l₀ : ℕ, ∀ (Q₁ Q₂ P : Finset ℕ),
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ Odd ((q - 1) / 2) ∧ Nat.Coprime ((q - 1) / 2) ℓ₀) →
      Disjoint Q₁ Q₂ → (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) →
      l₀ ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) →
      Real.log ((∏ q ∈ Q₁ ∪ Q₂, q : ℕ) : ℝ) ≤ (carLam (∏ q ∈ Q₁ ∪ Q₂, q) : ℝ) / (4 * ℓ₀) →
      P.card = carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 → (∀ p ∈ P, p.Prime ∧ Nat.Coprime p (∏ q ∈ Q₁ ∪ Q₂, q)) →
      (∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₂, q), χ ≠ 1 → Odd (orderOf χ) →
          (((P.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℕ) : ℝ) ≤ (P.card : ℝ) / 2) →
      ∀ sq : ℕ, IsSquare (sq : ZMod (∏ q ∈ Q₂, q)) → Nat.Coprime sq (∏ q ∈ Q₂, q) →
        ∃ A ∈ P.powerset, (1 / 2 - γ) * (P.card : ℝ) ≤ (A.card : ℝ) ∧ A.card ≡ w [MOD ℓ₀] ∧
          (∏ p ∈ A, p) ≡ 1 [MOD ∏ q ∈ Q₁, q] ∧ (∏ p ∈ A, p) ≡ sq [MOD ∏ q ∈ Q₂, q] := by
  classical
  obtain ⟨l₁, hl₁⟩ := LarsenShiftedCarmichael.p246d_products ℓ₀ hℓ₀ w hw
  refine ⟨max l₁ (⌈(2 * (ℓ₀ : ℝ) ^ 2 + 11) / γ ^ 2⌉₊ + 2), ?_⟩
  intro Q₁ Q₂ P hQ hdisj hcross hl hlog hPc hPp hχ sq hsq hcop
  have hl1 : l₁ ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) := (le_max_left _ _).trans hl
  have hl2 : ⌈(2 * (ℓ₀ : ℝ) ^ 2 + 11) / γ ^ 2⌉₊ + 2 ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) := (le_max_right _ _).trans hl
  have hcount := hl₁ Q₁ Q₂ P hQ hdisj hcross hl1 hlog hPc hPp hχ sq hsq hcop
  set L := ∏ q ∈ Q₁ ∪ Q₂, q with hL
  set lam := carLam L with hlam
  -- numerics
  have hlam1 : 1 ≤ lam := by omega
  have hlamreal : (2 * (ℓ₀ : ℝ) ^ 2 + 11) / γ ^ 2 ≤ lam := by
    have := Nat.le_ceil ((2 * (ℓ₀ : ℝ) ^ 2 + 11) / γ ^ 2)
    have h2 : ((⌈(2 * (ℓ₀ : ℝ) ^ 2 + 11) / γ ^ 2⌉₊ + 2 : ℕ) : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hl2
    push_cast at h2
    linarith
  -- φ(L₂) ≤ exp lam
  have hQ2 : ∀ q ∈ Q₂, q.Prime := fun q hq => (hQ q (Finset.mem_union_right _ hq)).1
  have hL₂pos : 0 < ∏ q ∈ Q₂, q := Finset.prod_pos (fun q hq => (hQ2 q hq).pos)
  have hLpos : 0 < L := Finset.prod_pos (fun q hq => (hQ q hq).1.pos)
  have hL₂L : ∏ q ∈ Q₂, q ≤ L := by
    have : ∏ q ∈ Q₂, q ∣ L := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_union_right)
    exact Nat.le_of_dvd hLpos this
  have hφL : (Nat.totient (∏ q ∈ Q₂, q) : ℝ) ≤ Real.exp lam := by
    have h1 : Nat.totient (∏ q ∈ Q₂, q) ≤ L := (Nat.totient_le _).trans hL₂L
    have h2 : (L : ℝ) = Real.exp (Real.log L) := (Real.exp_log (by exact_mod_cast hLpos)).symm
    have h3 : Real.log L ≤ lam := by
      refine hlog.trans ?_
      have hℓ : (1 : ℝ) ≤ 4 * ℓ₀ := by
        have : (1 : ℝ) ≤ ℓ₀ := by exact_mod_cast hℓ₀
        linarith
      rw [div_le_iff₀ (by linarith)]
      have : (0 : ℝ) ≤ lam := by positivity
      nlinarith
    calc (Nat.totient (∏ q ∈ Q₂, q) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
      _ = Real.exp (Real.log L) := h2
      _ ≤ Real.exp lam := Real.exp_le_exp.2 h3
  have hnum := P246dPieces.num_ineq ℓ₀ γ hγ lam hlam1 hlamreal (Nat.totient (∏ q ∈ Q₂, q) : ℝ) (by positivity) hφL
  have hPc' : (P.card : ℝ) = ((lam ^ 10 : ℕ) : ℝ) := by rw [hPc]
  rw [← hPc'] at hnum
  have hJpos : (0 : ℝ) < (P.card : ℝ) := by
    rw [hPc']; positivity
  -- the Hoeffding bound
  have hh := LarsenShiftedCarmichael.p246d_hoeff P γ hγ.le
  -- by contradiction
  by_contra hno
  push Not at hno
  set Sg : Finset (Finset ℕ) := P.powerset.filter fun S => S.card ≡ w [MOD ℓ₀] ∧ (∏ p ∈ S, p) ≡ 1 [MOD ∏ q ∈ Q₁, q] ∧
      (∏ p ∈ S, p) ≡ sq [MOD ∏ q ∈ Q₂, q] with hSg
  have hsub : Sg ⊆ P.powerset.filter fun S => (S.card : ℝ) < (1 / 2 - γ) * P.card := by
    intro S hS
    simp only [hSg, mem_filter] at hS ⊢
    refine ⟨hS.1, ?_⟩
    by_contra hge
    push Not at hge
    exact hno S hS.1 hge hS.2.1 hS.2.2.1 hS.2.2.2
  have hSgle : (Sg.card : ℝ) ≤ (2 : ℝ) ^ P.card * Real.exp (-2 * γ ^ 2 * P.card) :=
    (Nat.cast_le.2 (Finset.card_le_card hsub)).trans hh
  have hD : (0 : ℝ) < 2 * (ℓ₀ : ℝ) ^ 2 * (Nat.totient (∏ q ∈ Q₂, q) : ℝ) * (P.card : ℝ) ^ (lam ^ 2) := by
    have h1 : (0 : ℝ) < ℓ₀ := by exact_mod_cast hℓ₀
    have h2 : (0 : ℝ) < (Nat.totient (∏ q ∈ Q₂, q) : ℝ) := by exact_mod_cast Nat.totient_pos.2 hL₂pos
    positivity
  have hcount' : (2 : ℝ) ^ P.card / (2 * (ℓ₀ : ℝ) ^ 2 * (Nat.totient (∏ q ∈ Q₂, q) : ℝ) * (P.card : ℝ) ^ (lam ^ 2)) ≤
      (Sg.card : ℝ) := hcount
  have h2 : (2 : ℝ) ^ P.card * Real.exp (-2 * γ ^ 2 * P.card) <
      (2 : ℝ) ^ P.card / (2 * (ℓ₀ : ℝ) ^ 2 * (Nat.totient (∏ q ∈ Q₂, q) : ℝ) * (P.card : ℝ) ^ (lam ^ 2)) := by
    rw [lt_div_iff₀ hD]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ P.card := by positivity
    have e : Real.exp (-2 * γ ^ 2 * P.card) * Real.exp (2 * γ ^ 2 * P.card) = 1 := by
      rw [← Real.exp_add]; simp
    have hlt : 2 * (ℓ₀ : ℝ) ^ 2 * (Nat.totient (∏ q ∈ Q₂, q) : ℝ) * (P.card : ℝ) ^ (lam ^ 2) <
        Real.exp (2 * γ ^ 2 * P.card) := hnum
    calc (2 : ℝ) ^ P.card * Real.exp (-2 * γ ^ 2 * P.card) *
          (2 * (ℓ₀ : ℝ) ^ 2 * (Nat.totient (∏ q ∈ Q₂, q) : ℝ) * (P.card : ℝ) ^ (lam ^ 2))
        < (2 : ℝ) ^ P.card * Real.exp (-2 * γ ^ 2 * P.card) * Real.exp (2 * γ ^ 2 * P.card) := by
          apply mul_lt_mul_of_pos_left hlt (by positivity)
      _ = (2 : ℝ) ^ P.card := by rw [mul_assoc, e, mul_one]
  linarith
