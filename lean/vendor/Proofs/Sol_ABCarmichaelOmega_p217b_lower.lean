import Mathlib

namespace ABCarmichaelOmega

/-- The `j`-th smallest element `q` of a finite set `s` of primes is at least the `j`-th prime. -/
private lemma p217b_nth_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ℕ) (hk : s.card = k) (j : Fin k) :
    Nat.nth Nat.Prime (j : ℕ) ≤ s.orderEmbOfFin hk j := by
  set f := s.orderEmbOfFin hk with hf
  have hq : f j ∈ s := Finset.orderEmbOfFin_mem s hk j
  have hqp : (f j).Prime := hs _ hq
  have hcount : (j : ℕ) ≤ Nat.count Nat.Prime (f j) := by
    rw [Nat.count_eq_card_filter_range]
    have hsub : (Finset.Iio j).map f.toEmbedding ⊆ (Finset.range (f j)).filter Nat.Prime := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hy
      rw [Finset.mem_Iio] at hi
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (f.strictMono hi), ?_⟩
      exact hs _ (Finset.orderEmbOfFin_mem s hk i)
    have := Finset.card_le_card hsub
    rwa [Finset.card_map, Fin.card_Iio] at this
  calc Nat.nth Nat.Prime (j : ℕ) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (f j)) :=
        Nat.nth_monotone Nat.infinite_setOf_prime hcount
    _ = f j := Nat.nth_count hqp

private theorem p217b_lower_main (n k : ℕ) (hsq : Squarefree n) (hk : n.primeFactors.card = k) :
    ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
  set s := n.primeFactors with hs
  have hprime : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hlog : Real.log (n : ℝ) = ∑ p ∈ s, Real.log (p : ℝ) := by
    have h1 : (n : ℝ) = ∏ p ∈ s, (p : ℝ) := by
      rw [← Nat.cast_prod, hs, Nat.prod_primeFactors_of_squarefree hsq]
    rw [h1, Real.log_prod]
    intro p hp
    exact_mod_cast (hprime p hp).ne_zero
  rw [hlog, ← Finset.image_orderEmbOfFin_univ s hk,
    Finset.sum_image (fun i _ j _ h => (s.orderEmbOfFin hk).injective h), Finset.sum_range]
  apply Finset.sum_le_sum
  intro j _
  have hpos : (0 : ℝ) < ((Nat.nth Nat.Prime (j : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime (j : ℕ)).pos
  exact Real.log_le_log hpos (by exact_mod_cast p217b_nth_le s hprime k hk j)

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217b_lower (n k : ℕ) (hsq : Squarefree n) (hk : n.primeFactors.card = k) :
    ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
  ABCarmichaelOmega.p217b_lower_main n k hsq hk
