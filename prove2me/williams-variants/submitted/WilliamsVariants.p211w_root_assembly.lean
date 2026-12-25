-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Theorems.Thm_WilliamsVariants_p211w_root_inputs
import Theorems.Thm_WilliamsVariants_p211w_root_conclusion
import Theorems.Thm_ShuniaWilliams_discard_lemma

/-!
# The assembly of Section 6.5 with the root prime in the class 23 (mod 24)

The construction of Section 6.5 of J. M. Shunia, *Infinitely many Williams numbers*, run on the data of
`p211w_root_inputs`: the root `p₀ ≡ 23 (mod 24)`, and the congruences `p₀ ≡ f` at the large and correction
primes only modulo half of the usual modulus. The integer `n = p₀ · (correction primes) · (retained pool
primes and pair products)` is built exactly as for Theorem 1.1 (labels, Lemma 4.2, coverage of `D`, the
row corrections of Section 6.4); then `n ≡ p₀ (mod p₀² - 1)` and `(p² - 1)/2 ∣ n - p` at every other prime,
and `p211w_root_conclusion` gives the Williams property, the types and the classes.
-/

namespace ShuniaWilliams.P211wAssembly

/-- A large prime for the root `p₀` with the halved congruence. -/
def IsLargePrime23 (p₀ f : ℕ) : Prop :=
  f.Prime ∧ f % 24 = 11 ∧ (f ^ 2 - 1) ∣ (p₀ ^ 2 - 1) ∧ p₀ ≡ f [MOD (f ^ 2 - 1) / 2]

/-- The data of `p211w_root_inputs` at scale `X`, with the field names of `AssemblyData`. -/
structure R23Data (C X : ℝ) where
  p₀ : ℕ
  pool : Finset ℕ
  corr : List ℕ
  q : ℕ → ℕ
  pairs : ℕ → Finset (Finset ℕ × Finset ℕ)
  D : Subgroup (ZMod (p₀ ^ 2 - 1))ˣ
  two_le_X : 2 ≤ X
  pool_card : pool.card = ⌊X ^ 6⌋₊
  index_le : (D.index : ℝ) ≤ X ^ (0.6 : ℝ)
  log_pool : ∀ f ∈ pool, Real.log f ≤ C * Real.log X
  log_rest : Real.log p₀ + (corr.map (fun p : ℕ => Real.log p)).sum +
      ∑ r ∈ blockPrimes pairs corr.length, Real.log r ≤ C * X ^ 3 * Real.log X
  p₀_prime : p₀.Prime
  p₀_mod : p₀ % 24 = 23
  pool_large : ∀ f ∈ pool, IsLargePrime23 p₀ f
  block_large : ∀ r ∈ blockPrimes pairs corr.length, IsLargePrime23 p₀ r
  corr_prime : ∀ p ∈ corr, p.Prime ∧ p % 24 = 11 ∧ (q p = 1 ∨ (q p).Prime) ∧ q p ∣ p + 1 ∧
    Nat.Coprime (q p) ((p ^ 2 - 1) / q p) ∧ (p ^ 2 - 1) / q p ∣ p₀ ^ 2 - 1 ∧
    p₀ ≡ p [MOD (p ^ 2 - 1) / q p / 2]
  corr_nodup : corr.Nodup
  p₀_not_mem : p₀ ∉ pool ∧ p₀ ∉ corr ∧ p₀ ∉ blockPrimes pairs corr.length
  disjoint_pool_corr : Disjoint pool corr.toFinset
  disjoint_pool_block : Disjoint pool (blockPrimes pairs corr.length)
  disjoint_corr_block : Disjoint corr.toFinset (blockPrimes pairs corr.length)
  pair_disjoint : ∀ j < corr.length, ∀ uv ∈ pairs j, Disjoint uv.1 uv.2
  pairs_disjoint : ∀ j < corr.length, ∀ j' < corr.length, ∀ uv ∈ pairs j, ∀ uv' ∈ pairs j',
    (j, uv) ≠ (j', uv') → Disjoint (uv.1 ∪ uv.2) (uv'.1 ∪ uv'.2)
  coprime_M : ∀ r ∈ pool ∪ corr.toFinset ∪ blockPrimes pairs corr.length, Nat.Coprime r (p₀ ^ 2 - 1)
  coprime_q : ∀ p ∈ corr, ∀ r ∈ insert p₀ (pool ∪ corr.toFinset ∪ blockPrimes pairs corr.length),
    Nat.Coprime r (q p)
  corr_covers : ∀ g ∈ D, ∃ T ⊆ corr.toFinset, ∏ p ∈ T, (p : ZMod (p₀ ^ 2 - 1)) = (g : ZMod (p₀ ^ 2 - 1))
  pair_cong : ∀ j < corr.length, ∀ uv ∈ pairs j,
    (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r) [MOD (p₀ ^ 2 - 1) * ((corr.take j).map q).prod]
  pair_covers : ∀ (j : ℕ) (hj : j < corr.length), ∀ E ⊆ pairs j, (E.card : ℝ) ≤ X ^ (0.6 : ℝ) →
    ∀ a : ZMod (q (corr.get ⟨j, hj⟩)), a ≠ 0 → ∃ T ⊆ pairs j \ E,
      ∏ uv ∈ T, ((∏ r ∈ uv.1, (r : ZMod (q (corr.get ⟨j, hj⟩)))) *
        (∏ r ∈ uv.2, (r : ZMod (q (corr.get ⟨j, hj⟩))))⁻¹) = a

variable {C X : ℝ}

/-- Labels of the free pool primes and of the V-products of all pairs. -/
abbrev LItem := ℕ ⊕ (ℕ × (Finset ℕ × Finset ℕ))

/-- The finite set of labels used in the discard step. -/
def itemFinset (d : R23Data C X) (H : Finset ℕ) : Finset LItem :=
  H.image (fun f => (Sum.inl f : LItem)) ∪
    (Finset.range d.corr.length).biUnion
      (fun j => (d.pairs j).image (fun uv => (Sum.inr (j, uv) : LItem)))

noncomputable def itemList (d : R23Data C X) (H : Finset ℕ) : List LItem :=
  (itemFinset d H).toList

def itemValid (d : R23Data C X) (H : Finset ℕ) : LItem → Prop
  | Sum.inl f => f ∈ H
  | Sum.inr p => p.1 < d.corr.length ∧ p.2 ∈ d.pairs p.1

lemma mem_itemFinset_iff (d : R23Data C X) (H : Finset ℕ) (it : LItem) :
    it ∈ itemFinset d H ↔
      (match it with
       | Sum.inl f => f ∈ H
       | Sum.inr p => p.1 < d.corr.length ∧ p.2 ∈ d.pairs p.1) := by
  rcases it with f | ⟨j, uv⟩
  · simp [itemFinset]
  · simp [itemFinset, Finset.mem_biUnion, Finset.mem_range]

lemma itemValid_of_mem_itemList (d : R23Data C X) {H : Finset ℕ} {it : LItem}
    (hit : it ∈ itemList d H) : itemValid d H it := by
  rw [itemList, Finset.mem_toList] at hit
  exact (mem_itemFinset_iff d H it).1 hit

def itemVPrimes : LItem → Finset ℕ
  | Sum.inl f => {f}
  | Sum.inr p => p.2.2

def itemVProduct (it : LItem) : ℕ := ∏ r ∈ itemVPrimes it, r

lemma mem_blockPrimes_of_mem_pairs (d : R23Data C X) {j : ℕ} {uv : Finset ℕ × Finset ℕ}
    {r : ℕ} (hj : j < d.corr.length) (huv : uv ∈ d.pairs j) (hr : r ∈ uv.1 ∪ uv.2) :
    r ∈ blockPrimes d.pairs d.corr.length := by
  unfold blockPrimes rowPrimes
  refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, ?_⟩
  exact Finset.mem_biUnion.2 ⟨uv, huv, hr⟩

noncomputable def unitPool (d : R23Data C X) (f : ℕ) : (ZMod (d.p₀ ^ 2 - 1))ˣ :=
  if h : f ∈ d.pool then
    ZMod.unitOfCoprime f (d.coprime_M f (by simp [h]))
  else 1

noncomputable def unitBlock (d : R23Data C X) (r : ℕ) : (ZMod (d.p₀ ^ 2 - 1))ˣ :=
  if h : r ∈ blockPrimes d.pairs d.corr.length then
    ZMod.unitOfCoprime r (d.coprime_M r (by simp [h]))
  else 1

lemma unitPool_coe (d : R23Data C X) {f : ℕ} (hf : f ∈ d.pool) :
    ((unitPool d f : (ZMod (d.p₀ ^ 2 - 1))ˣ) : ZMod (d.p₀ ^ 2 - 1)) = (f : ZMod (d.p₀ ^ 2 - 1)) := by
  unfold unitPool
  rw [dif_pos hf, ZMod.coe_unitOfCoprime]

lemma unitBlock_coe (d : R23Data C X) {r : ℕ} (hr : r ∈ blockPrimes d.pairs d.corr.length) :
    ((unitBlock d r : (ZMod (d.p₀ ^ 2 - 1))ˣ) : ZMod (d.p₀ ^ 2 - 1)) = (r : ZMod (d.p₀ ^ 2 - 1)) := by
  unfold unitBlock
  rw [dif_pos hr, ZMod.coe_unitOfCoprime]

noncomputable def labelPair (d : R23Data C X) (uv : Finset ℕ × Finset ℕ) :
    (ZMod (d.p₀ ^ 2 - 1))ˣ :=
  ∏ r ∈ uv.2, unitBlock d r

lemma labelPair_coe (d : R23Data C X) {uv : Finset ℕ × Finset ℕ}
    (hb : ∀ r ∈ uv.2, r ∈ blockPrimes d.pairs d.corr.length) :
    ((labelPair d uv : (ZMod (d.p₀ ^ 2 - 1))ˣ) : ZMod (d.p₀ ^ 2 - 1)) =
      ∏ r ∈ uv.2, (r : ZMod (d.p₀ ^ 2 - 1)) := by
  unfold labelPair
  rw [Units.coe_prod]
  apply Finset.prod_congr rfl
  intro r hr
  exact unitBlock_coe d (hb r hr)

noncomputable def labelOfItem (d : R23Data C X) (H : Finset ℕ) : LItem → (ZMod (d.p₀ ^ 2 - 1))ˣ
  | Sum.inl f => if h : f ∈ H then unitPool d f else 1
  | Sum.inr p => labelPair d p.2

lemma labelOfItem_coe (d : R23Data C X) {H : Finset ℕ} (hH : H ⊆ d.pool) {it : LItem}
    (hit : it ∈ itemList d H) :
    ((labelOfItem d H it : (ZMod (d.p₀ ^ 2 - 1))ˣ) : ZMod (d.p₀ ^ 2 - 1)) =
      ((itemVProduct it : ℕ) : ZMod (d.p₀ ^ 2 - 1)) := by
  have hv := itemValid_of_mem_itemList d hit
  cases it with
  | inl f =>
    simp only [itemValid] at hv
    simp only [labelOfItem, dif_pos hv, unitPool_coe d (hH hv)]
    simp [itemVProduct, itemVPrimes]
  | inr p =>
    rcases p with ⟨j, uv⟩
    simp only [itemValid] at hv
    simp only [labelOfItem, labelPair_coe d (fun r hr =>
      mem_blockPrimes_of_mem_pairs d hv.1 hv.2 (Finset.mem_union_right _ hr))]
    simp [itemVProduct, itemVPrimes, Nat.cast_prod]

def retainedFree (l₀ : List LItem) : Finset ℕ :=
  (l₀.filterMap (fun it => match it with
    | Sum.inl f => some f
    | Sum.inr _ => none)).toFinset

def retainedPairs (l₀ : List LItem) (j : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (l₀.filterMap (fun it => match it with
    | Sum.inr p => if p.1 = j then some p.2 else none
    | Sum.inl _ => none)).toFinset

lemma mem_retainedFree {l₀ : List LItem} {f : ℕ} :
    f ∈ retainedFree l₀ ↔ (Sum.inl f : LItem) ∈ l₀ := by
  rw [retainedFree, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨it, hit, hsome⟩
    cases it with
    | inl g =>
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact hit
    | inr p => simp at hsome
  · intro h
    exact ⟨Sum.inl f, h, rfl⟩

lemma mem_retainedPairs {l₀ : List LItem} {j : ℕ} {uv : Finset ℕ × Finset ℕ} :
    uv ∈ retainedPairs l₀ j ↔ (Sum.inr (j, uv) : LItem) ∈ l₀ := by
  rw [retainedPairs, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨it, hit, hsome⟩
    cases it with
    | inl f => simp at hsome
    | inr p =>
      rcases p with ⟨j', uv'⟩
      by_cases h : j' = j
      · have hsome' : uv' = uv := by simpa [h] using hsome
        subst hsome'
        subst h
        exact hit
      · simp [h] at hsome
  · intro h
    exact ⟨Sum.inr (j, uv), h, by simp⟩

lemma retainedFree_subset_H (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) : retainedFree l₀ ⊆ H := by
  intro f hf
  rw [mem_retainedFree] at hf
  have hv := itemValid_of_mem_itemList d (hl₀.subset hf)
  simpa [itemValid] using hv

lemma retainedFree_subset_pool (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hH : H ⊆ d.pool) (hl₀ : l₀.Sublist (itemList d H)) :
    retainedFree l₀ ⊆ d.pool :=
  fun f hf => hH (retainedFree_subset_H d hl₀ hf)

lemma retainedPairs_subset_pairs (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (j : ℕ) :
    retainedPairs l₀ j ⊆ d.pairs j := by
  intro uv huv
  rw [mem_retainedPairs] at huv
  have hv := itemValid_of_mem_itemList d (hl₀.subset huv)
  simpa [itemValid] using hv.2

lemma itemFinset_discard_partition (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) :
    l₀.toFinset =
      (retainedFree l₀).image (fun f => (Sum.inl f : LItem)) ∪
      (Finset.range d.corr.length).biUnion
        (fun j => (retainedPairs l₀ j).image (fun uv => (Sum.inr (j, uv) : LItem))) := by
  ext it
  rw [List.mem_toFinset]
  constructor
  · intro hit
    have hitall : it ∈ itemList d H := hl₀.subset hit
    have hv := itemValid_of_mem_itemList d hitall
    cases it with
    | inl f =>
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨f, by rw [mem_retainedFree]; exact hit, rfl⟩
    | inr p =>
      rcases p with ⟨j, uv⟩
      simp only [itemValid] at hv
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hv.1, ?_⟩
      exact Finset.mem_image.2 ⟨uv, by rw [mem_retainedPairs]; exact hit, rfl⟩
  · intro h
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range] at h
    rcases h with ⟨f, hf, rfl⟩ | ⟨j, hj, uv, huv, rfl⟩
    · rw [mem_retainedFree] at hf
      exact hf
    · rw [mem_retainedPairs] at huv
      exact huv

lemma prod_itemFinset_eq (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) :
    ∏ it ∈ l₀.toFinset, itemVProduct it =
      (∏ f ∈ retainedFree l₀, f) *
      (∏ j ∈ Finset.range d.corr.length,
        ∏ uv ∈ retainedPairs l₀ j, ∏ r ∈ uv.2, r) := by
  rw [itemFinset_discard_partition d hl₀]
  have hdisjAB : Disjoint ((retainedFree l₀).image (fun f => (Sum.inl f : LItem)))
      ((Finset.range d.corr.length).biUnion
        (fun j => (retainedPairs l₀ j).image (fun uv => (Sum.inr (j, uv) : LItem)))) := by
    rw [Finset.disjoint_left]
    intro it h1 h2
    rw [Finset.mem_image] at h1
    rcases h1 with ⟨f, _, rfl⟩
    simp only [Finset.mem_biUnion, Finset.mem_image] at h2
    rcases h2 with ⟨j, hj, uv, huv, hEq⟩
    simp at hEq
  rw [Finset.prod_union hdisjAB]
  congr 1
  · rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro f hf
      simp [itemVProduct, itemVPrimes]
    · intro f _ g _ h
      simpa using h
  · rw [Finset.prod_biUnion]
    · apply Finset.prod_congr rfl
      intro j hj
      rw [Finset.prod_image]
      · apply Finset.prod_congr rfl
        intro uv huv
        simp [itemVProduct, itemVPrimes]
      · intro uv _ uv' _ h
        simp at h
        exact h
    · intro j hj j' hj' hne
      change Disjoint (Finset.image (fun uv => (Sum.inr (j, uv) : LItem)) (retainedPairs l₀ j))
        (Finset.image (fun uv => (Sum.inr (j', uv) : LItem)) (retainedPairs l₀ j'))
      rw [Finset.disjoint_left]
      intro it h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨uv, _, rfl⟩
      rcases h2 with ⟨uv', _, hEq⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
      exact hne hEq.1.symm

def rowSelSet (d : R23Data C X) (l₀ : List LItem) (k : ℕ)
    (T : ℕ → Finset (Finset ℕ × Finset ℕ)) (j : ℕ) : Finset ℕ :=
  (retainedPairs l₀ j).biUnion (fun uv => if j < k ∧ uv ∈ T j then uv.1 else uv.2)

def rowsSet (d : R23Data C X) (l₀ : List LItem) (k : ℕ)
    (T : ℕ → Finset (Finset ℕ × Finset ℕ)) : Finset ℕ :=
  (Finset.range d.corr.length).biUnion (rowSelSet d l₀ k T)

def baseSet (d : R23Data C X) (l₀ : List LItem) (Tcorr : Finset ℕ) : Finset ℕ :=
  ({d.p₀} ∪ Tcorr) ∪ retainedFree l₀

def primeSet (d : R23Data C X) (l₀ : List LItem) (Tcorr : Finset ℕ) (k : ℕ)
    (T : ℕ → Finset (Finset ℕ × Finset ℕ)) : Finset ℕ :=
  baseSet d l₀ Tcorr ∪ rowsSet d l₀ k T

def nOf (d : R23Data C X) (l₀ : List LItem) (Tcorr : Finset ℕ) (k : ℕ)
    (T : ℕ → Finset (Finset ℕ × Finset ℕ)) : ℕ :=
  ∏ r ∈ primeSet d l₀ Tcorr k T, r

lemma disjoint_mono' {α : Type*} [DecidableEq α] {a b c d : Finset α}
    (h : Disjoint a b) (hc : c ⊆ a) (hd : d ⊆ b) : Disjoint c d := by
  rw [Finset.disjoint_left] at h ⊢
  exact fun x hx hx' => h (hc hx) (hd hx')

lemma selSupport_subset (j k : ℕ) (T : ℕ → Finset (Finset ℕ × Finset ℕ))
    (uv : Finset ℕ × Finset ℕ) :
    (if j < k ∧ uv ∈ T j then uv.1 else uv.2) ⊆ uv.1 ∪ uv.2 := by
  split_ifs <;> intro r hr <;> simp [hr]

lemma rowSelSet_subset_blockPrimes (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)}
    {j : ℕ} (hj : j < d.corr.length) :
    rowSelSet d l₀ k T j ⊆ blockPrimes d.pairs d.corr.length := by
  intro r hr
  rw [rowSelSet, Finset.mem_biUnion] at hr
  rcases hr with ⟨uv, huv, hrsel⟩
  exact mem_blockPrimes_of_mem_pairs d hj (retainedPairs_subset_pairs d hl₀ j huv)
    (selSupport_subset j k T uv hrsel)

lemma rowsSet_subset_blockPrimes (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)} :
    rowsSet d l₀ k T ⊆ blockPrimes d.pairs d.corr.length := by
  intro r hr
  rw [rowsSet, Finset.mem_biUnion] at hr
  rcases hr with ⟨j, hj, hrj⟩
  exact rowSelSet_subset_blockPrimes d hl₀ (Finset.mem_range.1 hj) hrj

lemma retainedPairs_support_disjoint_same (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) {j : ℕ} (hj : j < d.corr.length)
    {uv uv' : Finset ℕ × Finset ℕ} (huv : uv ∈ retainedPairs l₀ j)
    (huv' : uv' ∈ retainedPairs l₀ j) (hne : uv ≠ uv') :
    Disjoint (uv.1 ∪ uv.2) (uv'.1 ∪ uv'.2) := by
  refine d.pairs_disjoint j hj j hj uv (retainedPairs_subset_pairs d hl₀ j huv)
    uv' (retainedPairs_subset_pairs d hl₀ j huv') ?_
  intro hEq
  exact hne (by simpa using congrArg Prod.snd hEq)

lemma rowSelSet_prod (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)}
    {j : ℕ} (hj : j < d.corr.length) :
    (∏ r ∈ rowSelSet d l₀ k T j, r) =
      ∏ uv ∈ retainedPairs l₀ j,
        ∏ r ∈ (if j < k ∧ uv ∈ T j then uv.1 else uv.2), r := by
  rw [rowSelSet, Finset.prod_biUnion]
  intro uv huv uv' huv' hne
  exact disjoint_mono' (retainedPairs_support_disjoint_same d hl₀ hj huv huv' hne)
    (selSupport_subset j k T uv) (selSupport_subset j k T uv')

lemma rowSelSet_disjoint_of_ne (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)}
    {j j' : ℕ} (hj : j < d.corr.length) (hj' : j' < d.corr.length) (hne : j ≠ j') :
    Disjoint (rowSelSet d l₀ k T j) (rowSelSet d l₀ k T j') := by
  rw [Finset.disjoint_left]
  intro r h1 h2
  rw [rowSelSet, Finset.mem_biUnion] at h1 h2
  rcases h1 with ⟨uv, huv, hr1⟩
  rcases h2 with ⟨uv', huv', hr2⟩
  have hr1u : r ∈ uv.1 ∪ uv.2 := selSupport_subset j k T uv hr1
  have hr2u : r ∈ uv'.1 ∪ uv'.2 := selSupport_subset j' k T uv' hr2
  have hdisj := d.pairs_disjoint j hj j' hj' uv (retainedPairs_subset_pairs d hl₀ j huv)
    uv' (retainedPairs_subset_pairs d hl₀ j' huv') ?_
  · exact (Finset.disjoint_left.mp hdisj) hr1u hr2u
  · intro hEq
    exact hne (congrArg Prod.fst hEq)

lemma rowsSet_prod (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)} :
    (∏ r ∈ rowsSet d l₀ k T, r) =
      ∏ j ∈ Finset.range d.corr.length, ∏ r ∈ rowSelSet d l₀ k T j, r := by
  rw [rowsSet, Finset.prod_biUnion]
  intro j hj j' hj' hne
  exact rowSelSet_disjoint_of_ne d hl₀ (Finset.mem_range.1 hj) (Finset.mem_range.1 hj') hne

lemma baseSet_disjoint_rowsSet (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)} :
    Disjoint (baseSet d l₀ Tcorr) (rowsSet d l₀ k T) := by
  rw [Finset.disjoint_left]
  intro r hb hr
  simp only [baseSet, Finset.mem_union, Finset.mem_singleton] at hb
  have hrblock : r ∈ blockPrimes d.pairs d.corr.length := rowsSet_subset_blockPrimes d hl₀ hr
  rcases hb with (rfl | hcorr) | hfree
  · exact d.p₀_not_mem.2.2 hrblock
  · exact (Finset.disjoint_left.mp d.disjoint_corr_block (hTcorr hcorr) hrblock)
  · exact (Finset.disjoint_left.mp d.disjoint_pool_block
      (hH (retainedFree_subset_H d hl₀ hfree)) hrblock)

lemma baseSet_prod (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset) :
    (∏ r ∈ baseSet d l₀ Tcorr, r) =
      d.p₀ * (∏ r ∈ Tcorr, r) * (∏ f ∈ retainedFree l₀, f) := by
  have h1 : Disjoint ({d.p₀} : Finset ℕ) Tcorr := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_singleton] at hx
    subst hx
    exact d.p₀_not_mem.2.1 (List.mem_toFinset.mp (hTcorr hy))
  have h2 : Disjoint (({d.p₀} : Finset ℕ) ∪ Tcorr) (retainedFree l₀) := by
    rw [Finset.disjoint_left]
    intro x hx hf
    have hx' : x = d.p₀ ∨ x ∈ Tcorr := by
      simpa [Finset.mem_union, Finset.mem_singleton] using hx
    have hfreeH : x ∈ H := retainedFree_subset_H d hl₀ hf
    have hpool : x ∈ d.pool := hH hfreeH
    rcases hx' with rfl | hcorr
    · exact d.p₀_not_mem.1 hpool
    · exact (Finset.disjoint_left.mp d.disjoint_pool_corr hpool (hTcorr hcorr))
  unfold baseSet
  rw [Finset.prod_union h2, Finset.prod_union h1]
  simp

lemma nOf_eq_base_mul_rows (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)} :
    nOf d l₀ Tcorr k T =
      (∏ r ∈ baseSet d l₀ Tcorr, r) * (∏ r ∈ rowsSet d l₀ k T, r) := by
  unfold nOf primeSet
  exact Finset.prod_union (baseSet_disjoint_rowsSet d hl₀ hH hTcorr)

lemma rowSelSet_update_of_ne (d : R23Data C X) (l₀ : List LItem) {k j : ℕ}
    {T : ℕ → Finset (Finset ℕ × Finset ℕ)} {S : Finset (Finset ℕ × Finset ℕ)}
    (hne : j ≠ k) :
    rowSelSet d l₀ (k + 1) (Function.update T k S) j = rowSelSet d l₀ k T j := by
  ext r
  simp only [rowSelSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨uv, huv, hr⟩
    refine ⟨uv, huv, ?_⟩
    have hupd : Function.update T k S j = T j := (Function.update_of_ne hne) S T
    by_cases hjk : j < k
    · have hjk1 : j < k + 1 := by omega
      simpa [hjk, hjk1, hupd] using hr
    · have hjk1 : ¬ j < k + 1 := by omega
      simpa [hjk, hjk1] using hr
  · rintro ⟨uv, huv, hr⟩
    refine ⟨uv, huv, ?_⟩
    have hupd : Function.update T k S j = T j := (Function.update_of_ne hne) S T
    by_cases hjk : j < k
    · have hjk1 : j < k + 1 := by omega
      simpa [hjk, hjk1, hupd] using hr
    · have hjk1 : ¬ j < k + 1 := by omega
      simpa [hjk, hjk1] using hr

lemma rowSelSet_self (d : R23Data C X) (l₀ : List LItem) (k : ℕ)
    (T : ℕ → Finset (Finset ℕ × Finset ℕ)) :
    rowSelSet d l₀ k T k = (retainedPairs l₀ k).biUnion (fun uv => uv.2) := by
  unfold rowSelSet
  simp

lemma rowSelSet_update_self (d : R23Data C X) (l₀ : List LItem) (k : ℕ)
    (T : ℕ → Finset (Finset ℕ × Finset ℕ)) (S : Finset (Finset ℕ × Finset ℕ)) :
    rowSelSet d l₀ (k + 1) (Function.update T k S) k =
      (retainedPairs l₀ k).biUnion (fun uv => if uv ∈ S then uv.1 else uv.2) := by
  unfold rowSelSet
  have hk : k < k + 1 := Nat.lt_succ_self k
  simp [hk, Function.update_self]

lemma prod_eq_prod_sdiff_mul {α : Type*} [DecidableEq α] {R S : Finset α}
    (f : α → ℕ) (hS : S ⊆ R) :
    (∏ x ∈ R, f x) = (∏ x ∈ S, f x) * (∏ x ∈ R \ S, f x) := by
  rw [← Finset.prod_sdiff hS]
  exact mul_comm _ _

lemma modEq_prod_finset {ι : Type*} {s : Finset ι} {f g : ι → ℕ} {m : ℕ}
    (h : ∀ x ∈ s, f x ≡ g x [MOD m]) :
    (∏ x ∈ s, f x) ≡ (∏ x ∈ s, g x) [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Nat.ModEq.refl 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

lemma rowProd_allV (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) {k : ℕ} (hk : k < d.corr.length)
    {T : ℕ → Finset (Finset ℕ × Finset ℕ)} :
    (∏ r ∈ rowSelSet d l₀ k T k, r) =
      ∏ uv ∈ retainedPairs l₀ k, ∏ r ∈ uv.2, r := by
  rw [rowSelSet_prod d hl₀ hk]
  apply Finset.prod_congr rfl
  intro uv huv
  simp

lemma rowProd_old_split (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) {k : ℕ} (hk : k < d.corr.length)
    {T : ℕ → Finset (Finset ℕ × Finset ℕ)}
    {S : Finset (Finset ℕ × Finset ℕ)} (hS : S ⊆ retainedPairs l₀ k) :
    (∏ r ∈ rowSelSet d l₀ k T k, r) =
      (∏ uv ∈ S, ∏ r ∈ uv.2, r) *
      (∏ uv ∈ retainedPairs l₀ k \ S, ∏ r ∈ uv.2, r) := by
  rw [rowProd_allV d hl₀ hk]
  exact prod_eq_prod_sdiff_mul (fun uv => ∏ r ∈ uv.2, r) hS

lemma rowProd_new_split (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) {k : ℕ} (hk : k < d.corr.length)
    {T : ℕ → Finset (Finset ℕ × Finset ℕ)}
    {S : Finset (Finset ℕ × Finset ℕ)} (hS : S ⊆ retainedPairs l₀ k) :
    (∏ r ∈ rowSelSet d l₀ (k + 1) (Function.update T k S) k, r) =
      (∏ uv ∈ S, ∏ r ∈ uv.1, r) *
      (∏ uv ∈ retainedPairs l₀ k \ S, ∏ r ∈ uv.2, r) := by
  rw [rowSelSet_update_self]
  have hpdisj : Set.PairwiseDisjoint
      ((retainedPairs l₀ k : Finset (Finset ℕ × Finset ℕ)) : Set (Finset ℕ × Finset ℕ))
      (fun uv => if uv ∈ S then uv.1 else uv.2) := by
    intro uv huv uv' huv' hne
    exact disjoint_mono' (retainedPairs_support_disjoint_same d hl₀ hk huv huv' hne)
      (by dsimp only; split_ifs <;> simp) (by dsimp only; split_ifs <;> simp)
  rw [Finset.prod_biUnion hpdisj]
  rw [prod_eq_prod_sdiff_mul (fun uv => ∏ r ∈ (if uv ∈ S then uv.1 else uv.2), r) hS]
  congr 1
  · apply Finset.prod_congr rfl
    intro uv huv
    simp [huv]
  · apply Finset.prod_congr rfl
    intro uv huv
    have hnot : uv ∉ S := (Finset.mem_sdiff.mp huv).2
    simp [hnot]

lemma rowsSet_zero_prod (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (T : ℕ → Finset (Finset ℕ × Finset ℕ)) :
    (∏ r ∈ rowsSet d l₀ 0 T, r) =
      ∏ j ∈ Finset.range d.corr.length,
        ∏ uv ∈ retainedPairs l₀ j, ∏ r ∈ uv.2, r := by
  rw [rowsSet_prod d hl₀]
  apply Finset.prod_congr rfl
  intro j hj
  rw [rowSelSet_prod d hl₀ (Finset.mem_range.1 hj)]
  apply Finset.prod_congr rfl
  intro uv huv
  simp

def retainedVProduct (l₀ : List LItem) : ℕ :=
  ∏ it ∈ l₀.toFinset, itemVProduct it

lemma nOf_zero_modEq (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {T : ℕ → Finset (Finset ℕ × Finset ℕ)}
    (hprod : (∏ r ∈ Tcorr, (r : ZMod (d.p₀ ^ 2 - 1))) *
      (retainedVProduct l₀ : ZMod (d.p₀ ^ 2 - 1)) = 1) :
    (nOf d l₀ Tcorr 0 T : ZMod (d.p₀ ^ 2 - 1)) = (d.p₀ : ZMod (d.p₀ ^ 2 - 1)) := by
  have hn := nOf_eq_base_mul_rows d hl₀ hH hTcorr (k := 0) (T := T)
  have hbase := baseSet_prod d hl₀ hH hTcorr
  have hrows := rowsSet_zero_prod d hl₀ T
  have hpart := prod_itemFinset_eq d hl₀
  have hneq : nOf d l₀ Tcorr 0 T =
      d.p₀ * (∏ r ∈ Tcorr, r) * retainedVProduct l₀ := by
    rw [hn, hbase, hrows]
    unfold retainedVProduct
    rw [hpart]
    ring
  have hcast : ((nOf d l₀ Tcorr 0 T : ℕ) : ZMod (d.p₀ ^ 2 - 1)) =
      (d.p₀ : ZMod (d.p₀ ^ 2 - 1)) *
        (∏ r ∈ Tcorr, (r : ZMod (d.p₀ ^ 2 - 1))) *
        (retainedVProduct l₀ : ZMod (d.p₀ ^ 2 - 1)) := by
    rw [hneq, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod]
  rw [hcast, mul_assoc, hprod, mul_one]

lemma discarded_card_lt_index (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H))
    (hlen : (itemList d H).length < l₀.length + d.D.index) :
    (itemFinset d H \ l₀.toFinset).card < d.D.index := by
  have hsub : l₀.toFinset ⊆ itemFinset d H := by
    intro it hit
    rw [List.mem_toFinset] at hit
    have hitlist : it ∈ itemList d H := hl₀.subset hit
    simpa [itemList] using hitlist
  have hcard : (itemFinset d H \ l₀.toFinset).card =
      (itemFinset d H).card - l₀.toFinset.card := Finset.card_sdiff_of_subset hsub
  have hcardItem : (itemFinset d H).card = (itemList d H).length := by
    simp [itemList, Finset.length_toList]
  have hcardL0 : l₀.toFinset.card = l₀.length :=
    List.toFinset_card_of_nodup (hl₀.nodup (Finset.nodup_toList _))
  have hlenle : l₀.length ≤ (itemList d H).length := hl₀.length_le
  rw [hcard, hcardItem, hcardL0]
  omega

lemma card_pair_discard_le (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) {k : ℕ} (hk : k < d.corr.length) :
    (d.pairs k \ retainedPairs l₀ k).card ≤
      (itemFinset d H \ l₀.toFinset).card := by
  refine Finset.card_le_card_of_injOn
    (fun uv : Finset ℕ × Finset ℕ => (Sum.inr (k, uv) : LItem)) ?_ ?_
  · intro uv huv
    rw [Finset.mem_coe, Finset.mem_sdiff] at huv
    rw [Finset.mem_coe, Finset.mem_sdiff]
    constructor
    · have hmemF : (Sum.inr (k, uv) : LItem) ∈ itemFinset d H := by
        simp [itemFinset, Finset.mem_biUnion, Finset.mem_range, huv.1, hk]
      simpa [itemList] using hmemF
    · intro hmem
      rw [List.mem_toFinset] at hmem
      exact huv.2 ((mem_retainedPairs).2 hmem)
  · intro uv1 _ uv2 _ heq
    simpa using heq

lemma card_free_discard_le (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) :
    (H \ retainedFree l₀).card ≤ (itemFinset d H \ l₀.toFinset).card := by
  refine Finset.card_le_card_of_injOn (fun f : ℕ => (Sum.inl f : LItem)) ?_ ?_
  · intro f hf
    rw [Finset.mem_coe, Finset.mem_sdiff] at hf ⊢
    constructor
    · simp [itemFinset, hf.1]
    · intro hmem
      rw [List.mem_toFinset] at hmem
      exact hf.2 ((mem_retainedFree).2 hmem)
  · intro a _ b _ heq
    simpa using heq

lemma primeSet_subset_all (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)} :
    primeSet d l₀ Tcorr k T ⊆
      insert d.p₀ (d.pool ∪ d.corr.toFinset ∪ blockPrimes d.pairs d.corr.length) := by
  intro r hr
  rw [primeSet, Finset.mem_union] at hr
  rcases hr with hr | hr
  · rw [baseSet, Finset.mem_union] at hr
    rcases hr with hr | hfree
    · rw [Finset.mem_union] at hr
      rcases hr with hr | hcorr
      · rw [Finset.mem_singleton] at hr
        rw [hr]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (by simp [hTcorr hcorr])
    · exact Finset.mem_insert_of_mem (by
        have hpool : r ∈ d.pool := hH (retainedFree_subset_H d hl₀ hfree)
        simp [hpool])
  · exact Finset.mem_insert_of_mem (by
      have hblock := rowsSet_subset_blockPrimes d hl₀ hr
      simp [hblock])

lemma prime_of_mem_primeSet (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)}
    {r : ℕ} (hr : r ∈ primeSet d l₀ Tcorr k T) : r.Prime := by
  rw [primeSet, Finset.mem_union] at hr
  rcases hr with hr | hr
  · rw [baseSet, Finset.mem_union] at hr
    rcases hr with hr | hfree
    · rw [Finset.mem_union] at hr
      rcases hr with hr | hcorr
      · rw [Finset.mem_singleton] at hr
        rw [hr]
        exact d.p₀_prime
      · exact (d.corr_prime r (List.mem_toFinset.mp (hTcorr hcorr))).1
    · exact (d.pool_large r (hH (retainedFree_subset_H d hl₀ hfree))).1
  · exact (d.block_large r (rowsSet_subset_blockPrimes d hl₀ hr)).1

lemma coprime_nOf_q (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)}
    {j : ℕ} (hj : j < d.corr.length) :
    Nat.Coprime (nOf d l₀ Tcorr k T) (d.q (d.corr.get ⟨j, hj⟩)) := by
  unfold nOf
  apply Nat.Coprime.prod_left
  intro r hr
  exact d.coprime_q (d.corr.get ⟨j, hj⟩) (List.get_mem _ _)
    r (primeSet_subset_all d hl₀ hH hTcorr hr)

lemma primeFactors_nOf (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)} :
    (nOf d l₀ Tcorr k T).primeFactors = primeSet d l₀ Tcorr k T := by
  unfold nOf
  exact Nat.primeFactors_prod (fun r hr => prime_of_mem_primeSet d hl₀ hH hTcorr hr)

lemma squarefree_nOf (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)} :
    Squarefree (nOf d l₀ Tcorr k T) := by
  unfold nOf
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro p hp q hq hpq
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (prime_of_mem_primeSet d hl₀ hH hTcorr hp)
      (prime_of_mem_primeSet d hl₀ hH hTcorr hq)).mpr hpq
  · intro p hp
    exact Irreducible.squarefree (show Irreducible p from prime_of_mem_primeSet d hl₀ hH hTcorr hp)

def pairVProd (S : Finset (Finset ℕ × Finset ℕ)) : ℕ :=
  ∏ uv ∈ S, ∏ r ∈ uv.2, r

def pairUProd (S : Finset (Finset ℕ × Finset ℕ)) : ℕ :=
  ∏ uv ∈ S, ∏ r ∈ uv.1, r

lemma zmod_natCast_ne_zero_of_coprime {a b : ℕ} (h : Nat.Coprime a b) (hb : b ≠ 1) :
    (a : ZMod b) ≠ 0 := by
  intro h0
  have hdvd : b ∣ a := (ZMod.natCast_eq_zero_iff a b).mp h0
  exact hb (h.symm.eq_one_of_dvd hdvd)

lemma nOf_update_factor (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} (hk : k < d.corr.length)
    {T : ℕ → Finset (Finset ℕ × Finset ℕ)}
    {S : Finset (Finset ℕ × Finset ℕ)} (hS : S ⊆ retainedPairs l₀ k) :
    ∃ Rest : ℕ,
      nOf d l₀ Tcorr k T = Rest * pairVProd S ∧
      nOf d l₀ Tcorr (k + 1) (Function.update T k S) = Rest * pairUProd S := by
  set P := ∏ r ∈ baseSet d l₀ Tcorr, r
  set ERn := ∏ j ∈ (Finset.range d.corr.length).erase k,
    ∏ r ∈ rowSelSet d l₀ k T j, r
  set Vrem := ∏ uv ∈ retainedPairs l₀ k \ S, ∏ r ∈ uv.2, r
  have hEr : ∀ j ∈ (Finset.range d.corr.length).erase k,
      (∏ r ∈ rowSelSet d l₀ (k + 1) (Function.update T k S) j, r) =
      (∏ r ∈ rowSelSet d l₀ k T j, r) := by
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    rw [rowSelSet_update_of_ne d l₀ hjk]
  have hupper : (∏ r ∈ rowSelSet d l₀ (k + 1) (Function.update T k S) k, r) =
      pairUProd S * Vrem := by
    simpa [pairUProd, Vrem] using rowProd_new_split d hl₀ hk (T := T) hS
  have hold : (∏ r ∈ rowSelSet d l₀ k T k, r) = pairVProd S * Vrem := by
    simpa [pairVProd, Vrem] using rowProd_old_split d hl₀ hk (T := T) hS
  have hkrange : k ∈ Finset.range d.corr.length := Finset.mem_range.mpr hk
  have hsplitn : (∏ j ∈ Finset.range d.corr.length,
      ∏ r ∈ rowSelSet d l₀ (k + 1) (Function.update T k S) j, r) =
      ERn * (pairUProd S * Vrem) := by
    rw [← Finset.prod_erase_mul (Finset.range d.corr.length)
      (fun j => ∏ r ∈ rowSelSet d l₀ (k + 1) (Function.update T k S) j, r) hkrange]
    rw [show (∏ j ∈ (Finset.range d.corr.length).erase k,
        ∏ r ∈ rowSelSet d l₀ (k + 1) (Function.update T k S) j, r) = ERn from by
      apply Finset.prod_congr rfl
      intro j hj
      exact hEr j hj]
    rw [hupper]
  have hsplito : (∏ j ∈ Finset.range d.corr.length,
      ∏ r ∈ rowSelSet d l₀ k T j, r) = ERn * (pairVProd S * Vrem) := by
    rw [← Finset.prod_erase_mul (Finset.range d.corr.length)
      (fun j => ∏ r ∈ rowSelSet d l₀ k T j, r) hkrange]
    rw [show (∏ j ∈ (Finset.range d.corr.length).erase k,
        ∏ r ∈ rowSelSet d l₀ k T j, r) = ERn from rfl]
    rw [hold]
  have hnk : nOf d l₀ Tcorr k T = P * (ERn * (pairVProd S * Vrem)) := by
    rw [nOf_eq_base_mul_rows d hl₀ hH hTcorr, rowsSet_prod d hl₀, hsplito]
  have hnn : nOf d l₀ Tcorr (k + 1) (Function.update T k S) =
      P * (ERn * (pairUProd S * Vrem)) := by
    rw [nOf_eq_base_mul_rows d hl₀ hH hTcorr, rowsSet_prod d hl₀, hsplitn]
  refine ⟨P * (ERn * Vrem), ?_, ?_⟩
  · rw [hnk]; ring
  · rw [hnn]; ring

lemma nOf_update_mod_q (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} (hk : k < d.corr.length)
    {T : ℕ → Finset (Finset ℕ × Finset ℕ)}
    {S : Finset (Finset ℕ × Finset ℕ)} (hS : S ⊆ retainedPairs l₀ k)
    (hq1 : d.q (d.corr.get ⟨k, hk⟩) ≠ 1)
    (hcop : Nat.Coprime (nOf d l₀ Tcorr k T) (d.q (d.corr.get ⟨k, hk⟩)))
    (hpair : ∏ uv ∈ S,
      ((∏ r ∈ uv.1, (r : ZMod (d.q (d.corr.get ⟨k, hk⟩)))) *
        (∏ r ∈ uv.2, (r : ZMod (d.q (d.corr.get ⟨k, hk⟩))))⁻¹) =
      -((nOf d l₀ Tcorr k T : ZMod (d.q (d.corr.get ⟨k, hk⟩)))⁻¹)) :
    (nOf d l₀ Tcorr (k + 1) (Function.update T k S) :
      ZMod (d.q (d.corr.get ⟨k, hk⟩))) = -1 := by
  let qk := d.q (d.corr.get ⟨k, hk⟩)
  have hqprime : qk.Prime :=
    ((d.corr_prime (d.corr.get ⟨k, hk⟩) (List.get_mem _ _)).2.2.1).resolve_left hq1
  haveI : Fact qk.Prime := ⟨hqprime⟩
  obtain ⟨Rest, hOld, hNew⟩ := nOf_update_factor d hl₀ hH hTcorr hk (T := T) hS
  have hOldNe : (nOf d l₀ Tcorr k T : ZMod qk) ≠ 0 :=
    zmod_natCast_ne_zero_of_coprime hcop hq1
  have hUcast : (pairUProd S : ZMod qk) =
      ∏ uv ∈ S, ∏ r ∈ uv.1, (r : ZMod qk) := by
    simp [pairUProd, Nat.cast_prod]
  have hVcast : (pairVProd S : ZMod qk) =
      ∏ uv ∈ S, ∏ r ∈ uv.2, (r : ZMod qk) := by
    simp [pairVProd, Nat.cast_prod]
  have hVne_each : ∀ uv ∈ S, (∏ r ∈ uv.2, (r : ZMod qk)) ≠ 0 := by
    intro uv huv
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have huvpairs := retainedPairs_subset_pairs d hl₀ k (hS huv)
    have hrblock : r ∈ blockPrimes d.pairs d.corr.length :=
      mem_blockPrimes_of_mem_pairs d hk huvpairs (Finset.mem_union_right _ hr)
    have hrins : r ∈ insert d.p₀ (d.pool ∪ d.corr.toFinset ∪ blockPrimes d.pairs d.corr.length) := by
      simp [hrblock]
    have hcopr : Nat.Coprime r qk :=
      d.coprime_q (d.corr.get ⟨k, hk⟩) (List.get_mem _ _) r hrins
    exact zmod_natCast_ne_zero_of_coprime hcopr hq1
  have hVne : (pairVProd S : ZMod qk) ≠ 0 := by
    rw [hVcast]
    exact Finset.prod_ne_zero_iff.mpr hVne_each
  have hpair' : (pairUProd S : ZMod qk) * (pairVProd S : ZMod qk)⁻¹ =
      -((nOf d l₀ Tcorr k T : ZMod qk)⁻¹) := by
    rw [hUcast, hVcast, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact hpair
  have hUeq : (pairUProd S : ZMod qk) =
      -((nOf d l₀ Tcorr k T : ZMod qk)⁻¹) * (pairVProd S : ZMod qk) := by
    have h := congrArg (fun x : ZMod qk => x * (pairVProd S : ZMod qk)) hpair'
    rw [mul_assoc, inv_mul_cancel₀ hVne, mul_one] at h
    exact h
  have hOldZ : (nOf d l₀ Tcorr k T : ZMod qk) =
      (Rest : ZMod qk) * (pairVProd S : ZMod qk) := by
    rw [hOld, Nat.cast_mul]
  have hNewZ : (nOf d l₀ Tcorr (k + 1) (Function.update T k S) : ZMod qk) =
      (Rest : ZMod qk) * (pairUProd S : ZMod qk) := by
    rw [hNew, Nat.cast_mul]
  rw [hNewZ, hUeq]
  calc
    (Rest : ZMod qk) * (-((nOf d l₀ Tcorr k T : ZMod qk)⁻¹) * (pairVProd S : ZMod qk))
        = -((Rest : ZMod qk) * (pairVProd S : ZMod qk)) *
            (nOf d l₀ Tcorr k T : ZMod qk)⁻¹ := by ring
    _ = -((nOf d l₀ Tcorr k T : ZMod qk)) *
            (nOf d l₀ Tcorr k T : ZMod qk)⁻¹ := by rw [← hOldZ]
    _ = -1 := by rw [neg_mul, mul_inv_cancel₀ hOldNe]

lemma q_get_dvd_take_prod (d : R23Data C X) {j k : ℕ} (hjk : j < k)
    (hk : k ≤ d.corr.length) :
    d.q (d.corr.get ⟨j, lt_of_lt_of_le hjk hk⟩) ∣
      ((d.corr.take k).map d.q).prod := by
  apply List.dvd_prod
  rw [List.mem_map]
  refine ⟨d.corr.get ⟨j, lt_of_lt_of_le hjk hk⟩, ?_, rfl⟩
  rw [List.mem_iff_getElem]
  have hjlen : j < (d.corr.take k).length := by
    rw [List.length_take]
    omega
  refine ⟨j, hjlen, ?_⟩
  rw [List.getElem_take]
  rfl

lemma dvd_sub_of_zmod_eq {a b m : ℕ} (hab : a ≤ b)
    (h : (b : ZMod m) = (a : ZMod m)) : m ∣ b - a := by
  have hmod : b ≡ a [MOD m] := (ZMod.natCast_eq_natCast_iff b a m).mp h
  exact (Nat.modEq_iff_dvd' hab).mp hmod.symm

lemma mem_retainedFree_of_mem_primeSet_mem_pool (d : R23Data C X)
    {H : Finset ℕ} {l₀ : List LItem} (hl₀ : l₀.Sublist (itemList d H))
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)}
    {p : ℕ} (hpS : p ∈ primeSet d l₀ Tcorr k T) (hpool : p ∈ d.pool) :
    p ∈ retainedFree l₀ := by
  rw [primeSet, Finset.mem_union] at hpS
  rcases hpS with hbase | hrows
  · rw [baseSet, Finset.mem_union] at hbase
    rcases hbase with hbase | hfree
    · rw [Finset.mem_union] at hbase
      rcases hbase with hp0 | hcorr
      · rw [Finset.mem_singleton] at hp0
        rw [hp0] at hpool
        exact absurd hpool d.p₀_not_mem.1
      · exact (Finset.disjoint_left.mp d.disjoint_pool_corr hpool (hTcorr hcorr)).elim
    · exact hfree
  · have hblock := rowsSet_subset_blockPrimes d hl₀ hrows
    exact (Finset.disjoint_left.mp d.disjoint_pool_block hpool hblock).elim

lemma primeFactors_inter_pool_eq (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)} :
    (nOf d l₀ Tcorr k T).primeFactors ∩ d.pool = retainedFree l₀ := by
  ext p
  constructor
  · intro hp
    rw [Finset.mem_inter] at hp
    have hpS : p ∈ primeSet d l₀ Tcorr k T := by
      rw [← primeFactors_nOf d hl₀ hH hTcorr]
      exact hp.1
    exact mem_retainedFree_of_mem_primeSet_mem_pool d hl₀ hTcorr hpS hp.2
  · intro hf
    rw [Finset.mem_inter]
    constructor
    · rw [primeFactors_nOf d hl₀ hH hTcorr]
      unfold primeSet baseSet
      simp [hf]
    · exact hH (retainedFree_subset_H d hl₀ hf)

lemma log_nOf_le_two_C (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hCpos : 0 < C)
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    (hHcard : H.card = ⌊X ^ 3⌋₊)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)} :
    Real.log (nOf d l₀ Tcorr k T) ≤ 2 * C * X ^ 3 * Real.log X := by
  have hX1 : (1 : ℝ) ≤ X := by linarith [d.two_le_X]
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  let U : Finset ℕ := ((insert d.p₀ d.corr.toFinset) ∪
    blockPrimes d.pairs d.corr.length) ∪ H
  have hU_one : ∀ r ∈ U, (1 : ℝ) ≤ (r : ℝ) := by
    intro r hr
    simp only [U, Finset.mem_union, Finset.mem_insert] at hr
    rcases hr with ((rfl | hcorr) | hblock) | hHr
    · have h2 := d.p₀_prime.two_le
      exact_mod_cast (show 1 ≤ d.p₀ by omega)
    · have hpr := (d.corr_prime r (List.mem_toFinset.mp hcorr)).1
      have h2 := hpr.two_le
      exact_mod_cast (show 1 ≤ r by omega)
    · have hpr := (d.block_large r hblock).1
      have h2 := hpr.two_le
      exact_mod_cast (show 1 ≤ r by omega)
    · have hpr := (d.pool_large r (hH hHr)).1
      have h2 := hpr.two_le
      exact_mod_cast (show 1 ≤ r by omega)
  have hsub : primeSet d l₀ Tcorr k T ⊆ U := by
    intro r hr
    rw [primeSet, Finset.mem_union] at hr
    rcases hr with hr | hr
    · rw [baseSet, Finset.mem_union] at hr
      rcases hr with hr | hfree
      · rw [Finset.mem_union] at hr
        rcases hr with hp0 | hcorr
        · rw [Finset.mem_singleton] at hp0
          simp [U, hp0]
        · have hc : r ∈ d.corr.toFinset := hTcorr hcorr
          simp [U, hc]
      · have hHr : r ∈ H := retainedFree_subset_H d hl₀ hfree
        simp [U, hHr]
    · have hb := rowsSet_subset_blockPrimes d hl₀ hr
      simp [U, hb]
  have hcastprod : ((nOf d l₀ Tcorr k T : ℕ) : ℝ) =
      ∏ r ∈ primeSet d l₀ Tcorr k T, (r : ℝ) := by
    unfold nOf
    rw [Nat.cast_prod]
  have hlog_eq : Real.log (nOf d l₀ Tcorr k T) =
      ∑ r ∈ primeSet d l₀ Tcorr k T, Real.log (r : ℝ) := by
    rw [hcastprod, Real.log_prod]
    intro r hr
    exact_mod_cast (prime_of_mem_primeSet d hl₀ hH hTcorr hr).ne_zero
  have hsum_le : ∑ r ∈ primeSet d l₀ Tcorr k T, Real.log (r : ℝ) ≤
      ∑ r ∈ U, Real.log (r : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro r hr _
    exact Real.log_nonneg (hU_one r hr)
  have hd1 : d.p₀ ∉ d.corr.toFinset := by
    intro hcorr
    exact d.p₀_not_mem.2.1 (List.mem_toFinset.mp hcorr)
  have hd2 : Disjoint (insert d.p₀ d.corr.toFinset)
      (blockPrimes d.pairs d.corr.length) := by
    rw [Finset.disjoint_left]
    intro x hx hb
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hcorr
    · exact d.p₀_not_mem.2.2 hb
    · exact (Finset.disjoint_left.mp d.disjoint_corr_block hcorr hb).elim
  have hd3 : Disjoint ((insert d.p₀ d.corr.toFinset) ∪
      blockPrimes d.pairs d.corr.length) H := by
    rw [Finset.disjoint_left]
    intro x hx hHx
    rw [Finset.mem_union] at hx
    have hpool : x ∈ d.pool := hH hHx
    rcases hx with hx | hb
    · rw [Finset.mem_insert] at hx
      rcases hx with rfl | hcorr
      · exact d.p₀_not_mem.1 hpool
      · exact (Finset.disjoint_left.mp d.disjoint_pool_corr hpool hcorr).elim
    · exact (Finset.disjoint_left.mp d.disjoint_pool_block hpool hb).elim
  have hsumU : ∑ r ∈ U, Real.log (r : ℝ) =
      Real.log d.p₀ + (∑ r ∈ d.corr.toFinset, Real.log (r : ℝ)) +
        (∑ r ∈ blockPrimes d.pairs d.corr.length, Real.log (r : ℝ)) +
        (∑ r ∈ H, Real.log (r : ℝ)) := by
    dsimp [U]
    rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_insert hd1]
  have hcorr_sum : ∑ r ∈ d.corr.toFinset, Real.log (r : ℝ) =
      (d.corr.map (fun p : ℕ => Real.log (p : ℝ))).sum :=
    List.sum_toFinset (fun p : ℕ => Real.log (p : ℝ)) d.corr_nodup
  have hrest := d.log_rest
  rw [← hcorr_sum] at hrest
  have hH_bound : ∑ r ∈ H, Real.log (r : ℝ) ≤ C * X ^ 3 * Real.log X := by
    have hle1 : ∑ r ∈ H, Real.log (r : ℝ) ≤
        ∑ r ∈ H, C * Real.log X := by
      apply Finset.sum_le_sum
      intro f hf
      exact d.log_pool f (hH hf)
    have hconst : ∑ r ∈ H, C * Real.log X = (H.card : ℝ) * (C * Real.log X) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (H.card : ℝ) ≤ X ^ 3 := by
      rw [hHcard]
      exact Nat.floor_le (by positivity)
    have hCX : 0 ≤ C * Real.log X := mul_nonneg (le_of_lt hCpos) hlogX0
    calc
      ∑ r ∈ H, Real.log (r : ℝ) ≤ (H.card : ℝ) * (C * Real.log X) := by
        simpa [hconst] using hle1
      _ ≤ X ^ 3 * (C * Real.log X) := mul_le_mul_of_nonneg_right hcard_le hCX
      _ = C * X ^ 3 * Real.log X := by ring
  calc
    Real.log (nOf d l₀ Tcorr k T) =
        ∑ r ∈ primeSet d l₀ Tcorr k T, Real.log (r : ℝ) := hlog_eq
    _ ≤ ∑ r ∈ U, Real.log (r : ℝ) := hsum_le
    _ = Real.log d.p₀ + (∑ r ∈ d.corr.toFinset, Real.log (r : ℝ)) +
        (∑ r ∈ blockPrimes d.pairs d.corr.length, Real.log (r : ℝ)) +
        (∑ r ∈ H, Real.log (r : ℝ)) := hsumU
    _ ≤ C * X ^ 3 * Real.log X + C * X ^ 3 * Real.log X := by
      linarith [hrest, hH_bound]
    _ = 2 * C * X ^ 3 * Real.log X := by ring

lemma nOf_transition_modEq (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} (hk : k < d.corr.length)
    {T : ℕ → Finset (Finset ℕ × Finset ℕ)}
    {S : Finset (Finset ℕ × Finset ℕ)} (hS : S ⊆ retainedPairs l₀ k) {m : ℕ}
    (hcong : ∀ uv ∈ S, (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r) [MOD m]) :
    nOf d l₀ Tcorr (k + 1) (Function.update T k S) ≡ nOf d l₀ Tcorr k T [MOD m] := by
  set P := ∏ r ∈ baseSet d l₀ Tcorr, r
  set ERn := ∏ j ∈ (Finset.range d.corr.length).erase k,
    ∏ r ∈ rowSelSet d l₀ k T j, r
  set Vrem := ∏ uv ∈ retainedPairs l₀ k \ S, ∏ r ∈ uv.2, r
  set VS := ∏ uv ∈ S, ∏ r ∈ uv.2, r
  set US := ∏ uv ∈ S, ∏ r ∈ uv.1, r
  have hEr : ∀ j ∈ (Finset.range d.corr.length).erase k,
      (∏ r ∈ rowSelSet d l₀ (k + 1) (Function.update T k S) j, r) =
      (∏ r ∈ rowSelSet d l₀ k T j, r) := by
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    rw [rowSelSet_update_of_ne d l₀ hjk]
  have hupper : (∏ r ∈ rowSelSet d l₀ (k + 1) (Function.update T k S) k, r) = US * Vrem := by
    simpa [US, Vrem] using rowProd_new_split d hl₀ hk (T := T) hS
  have hold : (∏ r ∈ rowSelSet d l₀ k T k, r) = VS * Vrem := by
    simpa [VS, Vrem] using rowProd_old_split d hl₀ hk (T := T) hS
  have hkrange : k ∈ Finset.range d.corr.length := Finset.mem_range.mpr hk
  have hsplitn : (∏ j ∈ Finset.range d.corr.length,
      ∏ r ∈ rowSelSet d l₀ (k + 1) (Function.update T k S) j, r) =
      ERn * (US * Vrem) := by
    rw [← Finset.prod_erase_mul (Finset.range d.corr.length)
      (fun j => ∏ r ∈ rowSelSet d l₀ (k + 1) (Function.update T k S) j, r) hkrange]
    rw [show (∏ j ∈ (Finset.range d.corr.length).erase k,
        ∏ r ∈ rowSelSet d l₀ (k + 1) (Function.update T k S) j, r) = ERn from by
      apply Finset.prod_congr rfl
      intro j hj
      exact hEr j hj]
    rw [hupper]
  have hsplito : (∏ j ∈ Finset.range d.corr.length,
      ∏ r ∈ rowSelSet d l₀ k T j, r) = ERn * (VS * Vrem) := by
    rw [← Finset.prod_erase_mul (Finset.range d.corr.length)
      (fun j => ∏ r ∈ rowSelSet d l₀ k T j, r) hkrange]
    rw [show (∏ j ∈ (Finset.range d.corr.length).erase k,
        ∏ r ∈ rowSelSet d l₀ k T j, r) = ERn from rfl]
    rw [hold]
  have hnk : nOf d l₀ Tcorr k T = P * (ERn * (VS * Vrem)) := by
    rw [nOf_eq_base_mul_rows d hl₀ hH hTcorr, rowsSet_prod d hl₀, hsplito]
  have hnn : nOf d l₀ Tcorr (k + 1) (Function.update T k S) =
      P * (ERn * (US * Vrem)) := by
    rw [nOf_eq_base_mul_rows d hl₀ hH hTcorr, rowsSet_prod d hl₀, hsplitn]
  have hprod : US ≡ VS [MOD m] := by
    simpa [US, VS] using modEq_prod_finset (s := S) (f := fun uv => ∏ r ∈ uv.1, r)
      (g := fun uv => ∏ r ∈ uv.2, r) hcong
  have hmul : (P * (ERn * Vrem)) * US ≡ (P * (ERn * Vrem)) * VS [MOD m] :=
    Nat.ModEq.mul_left (P * (ERn * Vrem)) hprod
  rw [hnn, hnk]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul

lemma nOf_pos (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {k : ℕ} {T : ℕ → Finset (Finset ℕ × Finset ℕ)} :
    0 < nOf d l₀ Tcorr k T := by
  unfold nOf
  exact Finset.prod_pos (fun r hr =>
    (prime_of_mem_primeSet d hl₀ hH hTcorr hr).pos)

lemma succ_dvd_sq_sub_one' (a : ℕ) : a + 1 ∣ a ^ 2 - 1 := by
  rcases a with _ | b
  · simp
  · refine ⟨b, ?_⟩
    have h : (b + 1) ^ 2 = (b + 1 + 1) * b + 1 := by ring
    omega

/-- `2 ∣ (p² - 1)/q` for a correction prime: `q` is odd (it is `1`, or a prime coprime to `(p² - 1)/q`,
and `(p² - 1)/2` is even), and `8 ∣ p² - 1`. -/
lemma two_dvd_d {p q : ℕ} (hpmod : p % 24 = 11) (hq : q = 1 ∨ q.Prime) (hqdvd : q ∣ p + 1)
    (hcop : Nat.Coprime q ((p ^ 2 - 1) / q)) : 2 ∣ (p ^ 2 - 1) / q := by
  have hp16 : p ^ 2 % 16 = 9 := by
    have h : p % 16 = 3 ∨ p % 16 = 11 := by omega
    rcases h with h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hqodd : q % 2 = 1 := by
    rcases hq with rfl | hqp
    · rfl
    · rcases hqp.eq_two_or_odd with h2 | h2
      · subst h2
        exfalso
        have hodd : Odd ((p ^ 2 - 1) / 2) := Nat.coprime_two_left.mp hcop
        have : ((p ^ 2 - 1) / 2) % 2 = 0 := by omega
        rw [Nat.odd_iff] at hodd
        omega
      · exact h2
  have hqN : q ∣ p ^ 2 - 1 := by
    have h1 : p + 1 ∣ p ^ 2 - 1 := succ_dvd_sq_sub_one' p
    exact hqdvd.trans h1
  have hmul : q * ((p ^ 2 - 1) / q) = p ^ 2 - 1 := Nat.mul_div_cancel' hqN
  have h2N : 2 ∣ q * ((p ^ 2 - 1) / q) := by rw [hmul]; omega
  have hcop2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hqodd)
  exact hcop2.dvd_of_dvd_mul_left h2N

lemma others_divide (d : R23Data C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (hH : H ⊆ d.pool)
    {Tcorr : Finset ℕ} (hTcorr : Tcorr ⊆ d.corr.toFinset)
    {T : ℕ → Finset (Finset ℕ × Finset ℕ)}
    (hM : (nOf d l₀ Tcorr d.corr.length T : ZMod (d.p₀ ^ 2 - 1)) =
      (d.p₀ : ZMod (d.p₀ ^ 2 - 1)))
    (hq : ∀ j (hj : j < d.corr.length),
      (nOf d l₀ Tcorr d.corr.length T : ZMod (d.q (d.corr.get ⟨j, hj⟩))) = -1)
    {p : ℕ} (hpS : p ∈ primeSet d l₀ Tcorr d.corr.length T) (hpne : p ≠ d.p₀) :
    p % 24 = 11 ∧ (p ^ 2 - 1) / 2 ∣ (nOf d l₀ Tcorr d.corr.length T - p) := by
  let N := nOf d l₀ Tcorr d.corr.length T
  have hM' : (N : ZMod (d.p₀ ^ 2 - 1)) = (d.p₀ : ZMod (d.p₀ ^ 2 - 1)) := hM
  have hq' : ∀ j (hj : j < d.corr.length),
      (N : ZMod (d.q (d.corr.get ⟨j, hj⟩))) = -1 := hq
  have hNpos : 0 < N := nOf_pos d hl₀ hH hTcorr
  have hp_dvd : p ∣ N := by
    change p ∣ ∏ r ∈ primeSet d l₀ Tcorr d.corr.length T, r
    exact Finset.dvd_prod_of_mem (fun r : ℕ => r) hpS
  have hp_le : p ≤ N := Nat.le_of_dvd hNpos hp_dvd
  have hMmod : N ≡ d.p₀ [MOD d.p₀ ^ 2 - 1] :=
    (ZMod.natCast_eq_natCast_iff N d.p₀ (d.p₀ ^ 2 - 1)).mp hM'
  -- the common step for a large prime (pool or block)
  have large : IsLargePrime23 d.p₀ p → p % 24 = 11 ∧ (p ^ 2 - 1) / 2 ∣ N - p := by
    intro hl
    have hmod : p % 24 = 11 := hl.2.1
    have h2 : 2 ∣ p ^ 2 - 1 := by
      have hp2 : p % 2 = 1 := by omega
      have : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hp2] <;> norm_num
      omega
    have hdvdM : (p ^ 2 - 1) / 2 ∣ d.p₀ ^ 2 - 1 := (Nat.div_dvd_of_dvd h2).trans hl.2.2.1
    have hnmod : N ≡ d.p₀ [MOD (p ^ 2 - 1) / 2] := Nat.ModEq.of_dvd hdvdM hMmod
    have hnmodp : N ≡ p [MOD (p ^ 2 - 1) / 2] := hnmod.trans hl.2.2.2
    exact ⟨hmod, (Nat.modEq_iff_dvd' hp_le).mp hnmodp.symm⟩
  rw [primeSet, Finset.mem_union] at hpS
  rcases hpS with hbase | hrows
  · rw [baseSet, Finset.mem_union] at hbase
    rcases hbase with hbase | hfree
    · rw [Finset.mem_union] at hbase
      rcases hbase with hp0 | hcorr
      · rw [Finset.mem_singleton] at hp0
        exact absurd hp0 hpne
      · have hpcorr : p ∈ d.corr := List.mem_toFinset.mp (hTcorr hcorr)
        obtain ⟨hpprime, hpmod, hqclause, hq_dvd_p1, hcop, hdvdM, hp0mod⟩ := d.corr_prime p hpcorr
        have h2d : 2 ∣ (p ^ 2 - 1) / d.q p := two_dvd_d hpmod hqclause hq_dvd_p1 hcop
        have hAmod0 : N ≡ d.p₀ [MOD (p ^ 2 - 1) / d.q p / 2] :=
          Nat.ModEq.of_dvd ((Nat.div_dvd_of_dvd h2d).trans hdvdM) hMmod
        have hAmod : N ≡ p [MOD (p ^ 2 - 1) / d.q p / 2] := hAmod0.trans hp0mod
        have hA : (p ^ 2 - 1) / d.q p / 2 ∣ N - p :=
          (Nat.modEq_iff_dvd' hp_le).mp hAmod.symm
        obtain ⟨j, hj, hpget⟩ := List.mem_iff_getElem.mp hpcorr
        have hp_eq : d.corr.get ⟨j, hj⟩ = p := by simpa using hpget
        have hq_at : (N : ZMod (d.q p)) = -1 := by
          have h := hq' j hj
          rw [hp_eq] at h
          exact h
        have hp_neg : (p : ZMod (d.q p)) = -1 := by
          have h0 : ((p + 1 : ℕ) : ZMod (d.q p)) = 0 :=
            (ZMod.natCast_eq_zero_iff (p + 1) (d.q p)).mpr hq_dvd_p1
          push_cast at h0
          exact eq_neg_of_add_eq_zero_left h0
        have hq_mod : (N : ZMod (d.q p)) = (p : ZMod (d.q p)) := by
          rw [hq_at, hp_neg]
        have hB : d.q p ∣ N - p := dvd_sub_of_zmod_eq hp_le hq_mod
        have hp1_dvd : p + 1 ∣ p ^ 2 - 1 := succ_dvd_sq_sub_one' p
        have hq_dvd_p2 : d.q p ∣ p ^ 2 - 1 := dvd_trans hq_dvd_p1 hp1_dvd
        have hmul : d.q p * ((p ^ 2 - 1) / d.q p) = p ^ 2 - 1 := Nat.mul_div_cancel' hq_dvd_p2
        have hhalf : d.q p * ((p ^ 2 - 1) / d.q p / 2) = (p ^ 2 - 1) / 2 := by
          obtain ⟨e, he⟩ := h2d
          rw [he, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
          rw [he] at hmul
          have h3 : p ^ 2 - 1 = 2 * (d.q p * e) := by rw [← hmul]; ring
          rw [h3, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        have hcop' : Nat.Coprime (d.q p) ((p ^ 2 - 1) / d.q p / 2) :=
          Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h2d) hcop
        refine ⟨hpmod, ?_⟩
        rw [← hhalf]
        exact hcop'.mul_dvd_of_dvd_of_dvd hB hA
    · exact large (d.pool_large p (hH (retainedFree_subset_H d hl₀ hfree)))
  · exact large (d.block_large p (rowsSet_subset_blockPrimes d hl₀ hrows))

lemma data_of_inputs :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → Nonempty (R23Data C X) := by
  obtain ⟨C, hC, X₀, hX⟩ := WilliamsVariants.p211w_root_inputs
  refine ⟨C, hC, X₀, fun X hXle => ?_⟩
  obtain ⟨p₀, pool, corr, q, pairs, D, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22⟩ := hX X hXle
  exact ⟨⟨p₀, pool, corr, q, pairs, D, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22⟩⟩

end ShuniaWilliams.P211wAssembly

open ShuniaWilliams ShuniaWilliams.P211wAssembly

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∃ pool : Finset ℕ, pool.card = ⌊X ^ 6⌋₊ ∧
        ∀ H ⊆ pool, H.card = ⌊X ^ 3⌋₊ →
          ∃ n : ℕ,
            (ShuniaWilliams.IsWilliamsNumber n ∧ n % 24 = 23 ∧ Odd n.primeFactors.card ∧
              ∃ p₀ ∈ n.primeFactors, p₀ % 24 = 23 ∧ (p₀ ^ 2 - 1) ∣ (n - p₀) ∧
                ∀ p ∈ n.primeFactors, p ≠ p₀ → p % 24 = 11 ∧ ¬ (p ^ 2 - 1) ∣ (n - p)) ∧
            Real.log n ≤ C * X ^ 3 * Real.log X ∧
            n.primeFactors ∩ pool ⊆ H ∧
            (H.card : ℝ) < ((n.primeFactors ∩ pool).card : ℝ) + X ^ (0.6 : ℝ) := by
  classical
  obtain ⟨C0, hC0pos, X0, hX0⟩ := data_of_inputs
  refine ⟨2 * C0, by positivity, max X0 2, ?_⟩
  intro X hX
  have hX0le : X0 ≤ X := le_trans (le_max_left X0 2) hX
  have hX2 : (2 : ℝ) ≤ X := le_trans (le_max_right X0 2) hX
  let d : R23Data C0 X := Classical.choice (hX0 X hX0le)
  refine ⟨d.pool, d.pool_card, ?_⟩
  intro H hHsub hHcard
  let lLab : List (ZMod (d.p₀ ^ 2 - 1))ˣ :=
    (itemList d H).map (labelOfItem d H)
  obtain ⟨l', hl'sub, hlen_lab, hprodD⟩ := discard_lemma d.D lLab
  have hl'sub' : l'.Sublist (List.map (labelOfItem d H) (itemList d H)) := by
    simpa [lLab] using hl'sub
  obtain ⟨l₀, hl₀sub, hl'eq⟩ := List.sublist_map_iff.mp hl'sub'
  have hlablen : (itemList d H).length < l₀.length + d.D.index := by
    have h := hlen_lab
    have hlen_map : l'.length = l₀.length := by
      rw [hl'eq]
      simp
    dsimp [lLab] at h
    rw [List.length_map] at h
    rwa [hlen_map] at h
  have hl₀nodup : l₀.Nodup := hl₀sub.nodup (Finset.nodup_toList _)
  have hval_l' : ((l'.prod : (ZMod (d.p₀ ^ 2 - 1))ˣ) : ZMod (d.p₀ ^ 2 - 1)) =
      (retainedVProduct l₀ : ZMod (d.p₀ ^ 2 - 1)) := by
    rw [hl'eq]
    rw [← List.prod_toFinset (labelOfItem d H) hl₀nodup]
    rw [Units.coe_prod]
    have hterm : ∀ it ∈ l₀.toFinset,
        ((labelOfItem d H it : (ZMod (d.p₀ ^ 2 - 1))ˣ) : ZMod (d.p₀ ^ 2 - 1)) =
          (itemVProduct it : ZMod (d.p₀ ^ 2 - 1)) := by
      intro it hit
      exact labelOfItem_coe d hHsub (hl₀sub.subset (List.mem_toFinset.mp hit))
    rw [Finset.prod_congr rfl hterm]
    rw [← Nat.cast_prod]
    rfl
  obtain ⟨Tcorr, hTcorr_sub, hTcorr_eq⟩ :=
    d.corr_covers (l'.prod)⁻¹ (d.D.inv_mem hprodD)
  have hprod_cond : (∏ r ∈ Tcorr, (r : ZMod (d.p₀ ^ 2 - 1))) *
      (retainedVProduct l₀ : ZMod (d.p₀ ^ 2 - 1)) = 1 := by
    rw [hTcorr_eq, ← hval_l']
    have hinv : (l'.prod)⁻¹ * l'.prod = 1 := inv_mul_cancel _
    have hcast := congrArg
      (fun u : (ZMod (d.p₀ ^ 2 - 1))ˣ => (u : ZMod (d.p₀ ^ 2 - 1))) hinv
    simpa using hcast
  have hM0 : (nOf d l₀ Tcorr 0 (fun _ => ∅) : ZMod (d.p₀ ^ 2 - 1)) =
      (d.p₀ : ZMod (d.p₀ ^ 2 - 1)) :=
    nOf_zero_modEq d hl₀sub hHsub hTcorr_sub (T := fun _ => ∅) hprod_cond
  have hfloor_gt : X ^ (0.6 : ℝ) < (⌊X ^ 3⌋₊ : ℝ) := by
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hrpow : X ^ (0.6 : ℝ) ≤ X := by
      calc
        X ^ (0.6 : ℝ) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X := Real.rpow_one X
    have hX2sq : 4 ≤ X ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X - 2)
        (by linarith : (0 : ℝ) ≤ X + 2)]
    have h4X : 4 * X ≤ X ^ 3 := by
      calc
        4 * X ≤ X ^ 2 * X := mul_le_mul_of_nonneg_right hX2sq (by linarith)
        _ = X ^ 3 := by ring
    have hXplus : X + 1 < X ^ 3 := by nlinarith
    have hX3lt : X ^ 3 - 1 < (⌊X ^ 3⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (X ^ 3)
      linarith
    linarith
  have hdisc_lt_H : (itemFinset d H \ l₀.toFinset).card < H.card := by
    have hltidx := discarded_card_lt_index d hl₀sub hlablen
    have hreal1 : (((itemFinset d H \ l₀.toFinset).card : ℕ) : ℝ) < (d.D.index : ℝ) := by
      exact_mod_cast hltidx
    have hreal2 : (((itemFinset d H \ l₀.toFinset).card : ℕ) : ℝ) < (H.card : ℝ) := by
      have hXr : (((itemFinset d H \ l₀.toFinset).card : ℕ) : ℝ) < X ^ (0.6 : ℝ) :=
        lt_of_lt_of_le hreal1 d.index_le
      have hHr : X ^ (0.6 : ℝ) < (H.card : ℝ) := by
        rw [hHcard]
        exact hfloor_gt
      exact lt_trans hXr hHr
    exact_mod_cast hreal2
  have hFret_pos : 0 < (retainedFree l₀).card := by
    have hmiss_le : (H \ retainedFree l₀).card ≤
        (itemFinset d H \ l₀.toFinset).card := card_free_discard_le d hl₀sub
    have hmiss_lt : (H \ retainedFree l₀).card < H.card := lt_of_le_of_lt hmiss_le hdisc_lt_H
    have hadd := Finset.card_sdiff_add_card_eq_card (retainedFree_subset_H d hl₀sub)
    omega
  obtain ⟨f0, hf0Fret⟩ := Finset.card_pos.mp hFret_pos
  have key : ∀ k, k ≤ d.corr.length →
      ∃ T : ℕ → Finset (Finset ℕ × Finset ℕ),
        (∀ j < d.corr.length, T j ⊆ retainedPairs l₀ j) ∧
        (nOf d l₀ Tcorr k T : ZMod (d.p₀ ^ 2 - 1)) = (d.p₀ : ZMod (d.p₀ ^ 2 - 1)) ∧
        (∀ j (hj : j < d.corr.length), j < k →
          (nOf d l₀ Tcorr k T : ZMod (d.q (d.corr.get ⟨j, hj⟩))) = -1) := by
    intro k
    induction k with
    | zero =>
      intro hk0
      refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
      · intro j hj
        exact Finset.empty_subset _
      · exact hM0
      · intro j hj hj0
        omega
    | succ k ih =>
      intro hk
      have hklt : k < d.corr.length := Nat.lt_of_succ_le hk
      obtain ⟨T, hTsub, hTM, hTq⟩ := ih (Nat.le_of_succ_le hk)
      by_cases hq1 : d.q (d.corr.get ⟨k, hklt⟩) = 1
      · have hcong : ∀ uv ∈ (∅ : Finset (Finset ℕ × Finset ℕ)),
            (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r)
              [MOD (d.p₀ ^ 2 - 1) * ((d.corr.take k).map d.q).prod] := by
          intro uv huv
          simp at huv
        have htrans := nOf_transition_modEq d hl₀sub hHsub hTcorr_sub hklt
          (T := T) (S := (∅ : Finset (Finset ℕ × Finset ℕ)))
          (Finset.empty_subset _) hcong
        refine ⟨Function.update T k ∅, ?_, ?_, ?_⟩
        · intro j hj
          by_cases hjk : j = k
          · subst j
            simpa using hTsub k hklt
          · have hupd : Function.update T k ∅ j = T j :=
              (Function.update_of_ne hjk) ∅ T
            rw [hupd]
            exact hTsub j hj
        · have hmodM : nOf d l₀ Tcorr (k + 1) (Function.update T k ∅) ≡
              nOf d l₀ Tcorr k T [MOD d.p₀ ^ 2 - 1] :=
            Nat.ModEq.of_dvd (by
              exact ⟨((d.corr.take k).map d.q).prod, rfl⟩) htrans
          have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodM
          rw [hz, hTM]
        · intro j hj hjlt
          by_cases hjklt : j < k
          · have hqQ := q_get_dvd_take_prod d hjklt (le_of_lt hklt)
            have hqQ' : d.q (d.corr.get ⟨j, hj⟩) ∣
                ((d.corr.take k).map d.q).prod := by simpa using hqQ
            have hmodq : nOf d l₀ Tcorr (k + 1) (Function.update T k ∅) ≡
                nOf d l₀ Tcorr k T [MOD d.q (d.corr.get ⟨j, hj⟩)] :=
              Nat.ModEq.of_dvd (dvd_mul_of_dvd_right hqQ' _) htrans
            have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodq
            rw [hz, hTq j hj hjklt]
          · have hjeq : j = k := by omega
            subst j
            have hq_same : d.q (d.corr.get ⟨k, hj⟩) =
                d.q (d.corr.get ⟨k, hklt⟩) := by congr 1
            rw [hq_same]
            haveI : Subsingleton (ZMod (d.q (d.corr.get ⟨k, hklt⟩))) :=
              ZMod.subsingleton_iff.mpr hq1
            exact Subsingleton.elim _ _
      · let Rk := retainedPairs l₀ k
        let E := d.pairs k \ Rk
        have hRsub : Rk ⊆ d.pairs k := retainedPairs_subset_pairs d hl₀sub k
        have hEsub : E ⊆ d.pairs k := Finset.sdiff_subset
        have hEcard : (E.card : ℝ) ≤ X ^ (0.6 : ℝ) := by
          have hle : E.card ≤ (itemFinset d H \ l₀.toFinset).card :=
            card_pair_discard_le d hl₀sub hklt
          have hlt := discarded_card_lt_index d hl₀sub hlablen
          have hreal : (((itemFinset d H \ l₀.toFinset).card : ℕ) : ℝ) <
              (d.D.index : ℝ) := by exact_mod_cast hlt
          have hdisc_le : (((itemFinset d H \ l₀.toFinset).card : ℕ) : ℝ) ≤
              X ^ (0.6 : ℝ) := le_of_lt (lt_of_lt_of_le hreal d.index_le)
          have hEle : (E.card : ℝ) ≤
              ((itemFinset d H \ l₀.toFinset).card : ℝ) := by exact_mod_cast hle
          exact le_trans hEle hdisc_le
        have hcop := coprime_nOf_q d hl₀sub hHsub hTcorr_sub
          (k := k) (T := T) (j := k) hklt
        have hqprime : (d.q (d.corr.get ⟨k, hklt⟩)).Prime :=
          ((d.corr_prime (d.corr.get ⟨k, hklt⟩) (List.get_mem _ _)).2.2.1).resolve_left hq1
        haveI : Fact (d.q (d.corr.get ⟨k, hklt⟩)).Prime := ⟨hqprime⟩
        let a : ZMod (d.q (d.corr.get ⟨k, hklt⟩)) :=
          -((nOf d l₀ Tcorr k T : ZMod (d.q (d.corr.get ⟨k, hklt⟩)))⁻¹)
        have hOldNe : (nOf d l₀ Tcorr k T : ZMod (d.q (d.corr.get ⟨k, hklt⟩))) ≠ 0 :=
          zmod_natCast_ne_zero_of_coprime hcop hq1
        have ha_ne : a ≠ 0 := by
          dsimp [a]
          exact neg_ne_zero.mpr (inv_ne_zero hOldNe)
        obtain ⟨S, hSsubdiff, hSprod⟩ :=
          d.pair_covers k hklt E hEsub hEcard a ha_ne
        have hdiff_eq : d.pairs k \ E = Rk := by
          simpa [E, Rk] using Finset.sdiff_sdiff_eq_self hRsub
        have hS_R : S ⊆ Rk := by
          rw [← hdiff_eq]
          exact hSsubdiff
        have hcong : ∀ uv ∈ S,
            (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r)
              [MOD (d.p₀ ^ 2 - 1) * ((d.corr.take k).map d.q).prod] := by
          intro uv huv
          exact d.pair_cong k hklt uv (hRsub (hS_R huv))
        have htrans := nOf_transition_modEq d hl₀sub hHsub hTcorr_sub hklt
          (T := T) (S := S) hS_R hcong
        refine ⟨Function.update T k S, ?_, ?_, ?_⟩
        · intro j hj
          by_cases hjk : j = k
          · subst j
            simpa using hS_R
          · have hupd : Function.update T k S j = T j :=
              (Function.update_of_ne hjk) S T
            rw [hupd]
            exact hTsub j hj
        · have hmodM : nOf d l₀ Tcorr (k + 1) (Function.update T k S) ≡
              nOf d l₀ Tcorr k T [MOD d.p₀ ^ 2 - 1] :=
            Nat.ModEq.of_dvd (by
              exact ⟨((d.corr.take k).map d.q).prod, rfl⟩) htrans
          have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodM
          rw [hz, hTM]
        · intro j hj hjlt
          by_cases hjklt : j < k
          · have hqQ := q_get_dvd_take_prod d hjklt (le_of_lt hklt)
            have hqQ' : d.q (d.corr.get ⟨j, hj⟩) ∣
                ((d.corr.take k).map d.q).prod := by simpa using hqQ
            have hmodq : nOf d l₀ Tcorr (k + 1) (Function.update T k S) ≡
                nOf d l₀ Tcorr k T [MOD d.q (d.corr.get ⟨j, hj⟩)] :=
              Nat.ModEq.of_dvd (dvd_mul_of_dvd_right hqQ' _) htrans
            have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodq
            rw [hz, hTq j hj hjklt]
          · have hjeq : j = k := by omega
            subst j
            have hq_same : d.q (d.corr.get ⟨k, hj⟩) =
                d.q (d.corr.get ⟨k, hklt⟩) := by congr 1
            rw [hq_same]
            exact nOf_update_mod_q d hl₀sub hHsub hTcorr_sub hklt
              (T := T) hS_R hq1 hcop hSprod
  obtain ⟨Tfin, hTfin_sub, hTfin_M, hTfin_q⟩ := key d.corr.length (le_refl _)
  let n := nOf d l₀ Tcorr d.corr.length Tfin
  have hsquare : Squarefree n :=
    squarefree_nOf d hl₀sub hHsub hTcorr_sub (k := d.corr.length) (T := Tfin)
  have hnpos : 0 < n := nOf_pos d hl₀sub hHsub hTcorr_sub
  have hp0_mem : d.p₀ ∈ primeSet d l₀ Tcorr d.corr.length Tfin := by
    unfold primeSet baseSet
    simp
  have hp0_dvd : d.p₀ ∣ n := by
    change d.p₀ ∣ ∏ r ∈ primeSet d l₀ Tcorr d.corr.length Tfin, r
    exact Finset.dvd_prod_of_mem (fun r : ℕ => r) hp0_mem
  have hn1 : 1 < n := by
    have hle := Nat.le_of_dvd hnpos hp0_dvd
    have h2 := d.p₀_prime.two_le
    omega
  have hf0_mem : f0 ∈ primeSet d l₀ Tcorr d.corr.length Tfin := by
    unfold primeSet baseSet
    simp [hf0Fret]
  have hf0_dvd : f0 ∣ n := by
    change f0 ∣ ∏ r ∈ primeSet d l₀ Tcorr d.corr.length Tfin, r
    exact Finset.dvd_prod_of_mem (fun r : ℕ => r) hf0_mem
  have hf0_pool : f0 ∈ d.pool := hHsub (retainedFree_subset_H d hl₀sub hf0Fret)
  have hf0_prime : f0.Prime := (d.pool_large f0 hf0_pool).1
  have hp0_ne_one : d.p₀ ≠ 1 := by
    have h2 := d.p₀_prime.two_le
    omega
  have hf0_ne_one : f0 ≠ 1 := by
    have h2 := hf0_prime.two_le
    omega
  have hncomp : ¬ n.Prime := by
    intro hnp
    have h1 : n = d.p₀ := (hnp.dvd_iff_eq hp0_ne_one).mp hp0_dvd
    have h2 : n = f0 := (hnp.dvd_iff_eq hf0_ne_one).mp hf0_dvd
    have hpf : f0 = d.p₀ := by rw [← h2, h1]
    have : d.p₀ ∈ d.pool := by rwa [← hpf]
    exact d.p₀_not_mem.1 this
  have hrest : ∀ p ∈ n.primeFactors, p ≠ d.p₀ →
      p % 24 = 11 ∧ (p ^ 2 - 1) / 2 ∣ n - p := by
    intro p hp hpne
    have hpS : p ∈ primeSet d l₀ Tcorr d.corr.length Tfin := by
      rw [← primeFactors_nOf d hl₀sub hHsub hTcorr_sub
        (k := d.corr.length) (T := Tfin)]
      exact hp
    exact others_divide d hl₀sub hHsub hTcorr_sub hTfin_M
      (fun j hj => hTfin_q j hj hj) hpS hpne
  have hMmod : n ≡ d.p₀ [MOD d.p₀ ^ 2 - 1] :=
    (ZMod.natCast_eq_natCast_iff n d.p₀ (d.p₀ ^ 2 - 1)).mp hTfin_M
  have hne : n ≠ d.p₀ := by
    intro h
    have h3 : f0 ∣ d.p₀ := by rw [← h]; exact hf0_dvd
    have h4 : f0 = d.p₀ := (Nat.prime_dvd_prime_iff_eq hf0_prime d.p₀_prime).mp h3
    exact d.p₀_not_mem.1 (h4 ▸ hf0_pool)
  have hcond := WilliamsVariants.p211w_root_conclusion n d.p₀ hsquare d.p₀_prime hp0_dvd
    d.p₀_mod hne hMmod hrest
  have hlog : Real.log n ≤ 2 * C0 * X ^ 3 * Real.log X :=
    log_nOf_le_two_C d hC0pos hl₀sub hHsub hHcard hTcorr_sub
  have hsubpool : n.primeFactors ∩ d.pool ⊆ H := by
    intro p hp
    rw [Finset.mem_inter] at hp
    have hpS : p ∈ primeSet d l₀ Tcorr d.corr.length Tfin := by
      rw [← primeFactors_nOf d hl₀sub hHsub hTcorr_sub
        (k := d.corr.length) (T := Tfin)]
      exact hp.1
    have hFret : p ∈ retainedFree l₀ :=
      mem_retainedFree_of_mem_primeSet_mem_pool d hl₀sub hTcorr_sub hpS hp.2
    exact retainedFree_subset_H d hl₀sub hFret
  have hinter_eq : n.primeFactors ∩ d.pool = retainedFree l₀ :=
    primeFactors_inter_pool_eq d hl₀sub hHsub hTcorr_sub
      (k := d.corr.length) (T := Tfin)
  have hineq : (H.card : ℝ) <
      ((n.primeFactors ∩ d.pool).card : ℝ) + X ^ (0.6 : ℝ) := by
    rw [hinter_eq]
    have hmiss_le : (H \ retainedFree l₀).card ≤
        (itemFinset d H \ l₀.toFinset).card := card_free_discard_le d hl₀sub
    have hdisc_lt_idx := discarded_card_lt_index d hl₀sub hlablen
    have hdisc_lt_X : (((itemFinset d H \ l₀.toFinset).card : ℕ) : ℝ) <
        X ^ (0.6 : ℝ) := by
      have h1 : (((itemFinset d H \ l₀.toFinset).card : ℕ) : ℝ) <
          (d.D.index : ℝ) := by exact_mod_cast hdisc_lt_idx
      exact lt_of_lt_of_le h1 d.index_le
    have hmiss_lt_X : ((H \ retainedFree l₀).card : ℝ) < X ^ (0.6 : ℝ) := by
      have hle : ((H \ retainedFree l₀).card : ℝ) ≤
          ((itemFinset d H \ l₀.toFinset).card : ℝ) := by exact_mod_cast hmiss_le
      exact lt_of_le_of_lt hle hdisc_lt_X
    have hadd : (H \ retainedFree l₀).card + (retainedFree l₀).card = H.card :=
      Finset.card_sdiff_add_card_eq_card (retainedFree_subset_H d hl₀sub)
    have hadd_real : ((H \ retainedFree l₀).card : ℝ) +
        ((retainedFree l₀).card : ℝ) = (H.card : ℝ) := by
      exact_mod_cast hadd
    linarith
  exact ⟨n, hcond, hlog, hsubpool, hineq⟩

