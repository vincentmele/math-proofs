import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_counting_proposition
import Theorems.Thm_ABCarmichael_published_supply
open Real Filter
open scoped Topology

namespace ABCarmichael

lemma p186_sub (a b m : ℤ) (hm : m ≠ 0) (B : ℕ) (hbB : b.natAbs ≤ B) (hmB : m.natAbs ≤ B) (T : ℝ) :
    ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ T ∧ 2 ≤ n.primeFactors.card ∧
        ∀ p ∈ n.primeFactors, (B : ℝ) < p ∧ Int.gcd (((1 : ℕ) : ℤ) * p - a) (b * 1) = 1 ∧
          ((Nat.lcm 1 (((1 : ℕ) : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ 1 * n - b}.ncard) ≤
    ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n m.natAbs ∧ (n : ℝ) ≤ T}.ncard) := by
  apply Set.ncard_le_ncard
  · rintro n ⟨hsq, hT, hcard, hall⟩
    have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    obtain ⟨hpp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
    have hpn' : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn
    have hBp : B < p := by exact_mod_cast (hall p hp).1
    have h2 := hpp.two_le
    refine ⟨⟨by omega, ?_, hsq, ?_, ?_⟩, ?_, hT⟩
    · intro hpr
      rw [hpr.primeFactors] at hcard
      simp at hcard
    · intro h
      have : b.natAbs = n := by rw [← h]; simp
      omega
    · intro q hq
      have h := (hall q hq).2.2
      rw [Nat.lcm_one_left] at h
      have h' := Int.natAbs_dvd.mp h
      simpa using h'
    · apply Nat.coprime_of_dvd
      intro ℓ hℓ hℓn hℓm
      have hℓmem : ℓ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hℓn, hn0⟩
      have hBl : B < ℓ := by exact_mod_cast (hall ℓ hℓmem).1
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hℓm
      omega
  · refine (Set.finite_Iic ⌈T⌉₊).subset ?_
    rintro n ⟨_, _, hn⟩
    exact (Nat.cast_le (α := ℝ)).mp (hn.trans (Nat.le_ceil T))

lemma p186_count_both (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (α : ℝ)
    (h0 : 0 < α) (h1 : α < 1 / 2) (hS : Supply 1 a b.natAbs α) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε) ≤ countCoprime a b T ∧
      T ^ (1 - α - ε) ≤ countPrimeTo a b (2 * a * b) T := by
  have h2ab : (2 * a * b) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha) hb
  have hB1 : 1 ≤ (2 * a * b).natAbs := Int.natAbs_pos.mpr h2ab
  have hbB : b.natAbs ≤ (2 * a * b).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr h2ab) (Int.natAbs_dvd_natAbs.mpr ⟨2 * a, by ring⟩)
  have := counting_proposition hGRH 1 le_rfl a b 1 ha hb one_ne_zero 1 le_rfl
    (Nat.coprime_one_left _) (((2 * a * b).natAbs : ℕ) : ℝ) (by exact_mod_cast hB1) α h0 h1
    (by simpa using hS) ε hε
  filter_upwards [this] with T hT
  constructor
  · exact hT.trans (Nat.cast_le.mpr (p186_sub a b b hb _ hbB hbB T))
  · exact hT.trans (Nat.cast_le.mpr (p186_sub a b (2 * a * b) h2ab _ hbB le_rfl T))

lemma p186_one_le (T : ℝ) (e f : ℝ) (hef : e ≤ f) (hT : 1 ≤ T) : T ^ e ≤ T ^ f :=
  Real.rpow_le_rpow_of_exponent_le hT hef

lemma p186_lich_lt : lichtmanExp < 3 / 10 := by
  have hs : (8 : ℝ) / 5 < Real.sqrt (Real.exp 1) := by
    apply Real.lt_sqrt_of_sq_lt
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  unfold lichtmanExp
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

lemma p186_lich_pos : 0 < lichtmanExp := by
  unfold lichtmanExp; positivity

theorem p186_count_rad_main (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hrad : ∀ p ∈ b.natAbs.primeFactors, (p : ℤ) ∣ a) (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ T : ℝ in atTop,
      T ^ ((7039 : ℝ) / 10000 - ε) ≤ countCoprime a b T ∧
      T ^ ((7039 : ℝ) / 10000 - ε) ≤ countPrimeTo a b (2 * a * b) T) ∧
    (0 < a → ∀ᶠ T : ℝ in atTop,
      T ^ (1 - lichtmanExp - ε) ≤ countCoprime a b T ∧
      T ^ (1 - lichtmanExp - ε) ≤ countPrimeTo a b (2 * a * b) T) := by
  have hb1 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
  have hpub := published_supply a ha b.natAbs hb1 hrad
  constructor
  · have h0 : (0 : ℝ) < 2961 / 10000 := by norm_num
    filter_upwards [p186_count_both hGRH a b ha hb (2961 / 10000) h0 (by norm_num)
      (hpub.1 _ le_rfl (by norm_num)) ε hε] with T hT
    have e : 1 - (2961 : ℝ) / 10000 - ε = 7039 / 10000 - ε := by ring
    rw [e] at hT
    exact hT
  · intro hapos
    have hL := p186_lich_lt
    have hL0 := p186_lich_pos
    set δ := min (ε / 2) (1 / 10) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ 1 / 10 := min_le_right _ _
    have hS := hpub.2 hapos (lichtmanExp + δ) (by linarith) (by linarith)
    filter_upwards [p186_count_both hGRH a b ha hb (lichtmanExp + δ) (by linarith) (by linarith)
      hS (ε / 2) (by linarith), eventually_ge_atTop (1 : ℝ)] with T hT hT1
    have hexp : 1 - lichtmanExp - ε ≤ 1 - (lichtmanExp + δ) - ε / 2 := by linarith
    exact ⟨(p186_one_le T _ _ hexp hT1).trans hT.1, (p186_one_le T _ _ hexp hT1).trans hT.2⟩

end ABCarmichael

theorem solution (hGRH : ABCarmichael.GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hrad : ∀ p ∈ b.natAbs.primeFactors, (p : ℤ) ∣ a) (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ T : ℝ in Filter.atTop,
      T ^ ((7039 : ℝ) / 10000 - ε) ≤ ABCarmichael.countCoprime a b T ∧
      T ^ ((7039 : ℝ) / 10000 - ε) ≤ ABCarmichael.countPrimeTo a b (2 * a * b) T) ∧
    (0 < a → ∀ᶠ T : ℝ in Filter.atTop,
      T ^ (1 - ABCarmichael.lichtmanExp - ε) ≤ ABCarmichael.countCoprime a b T ∧
      T ^ (1 - ABCarmichael.lichtmanExp - ε) ≤ ABCarmichael.countPrimeTo a b (2 * a * b) T) :=
  ABCarmichael.p186_count_rad_main hGRH a b ha hb hrad ε hε
