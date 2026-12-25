import Mathlib.Analysis.Fourier.AddCircle

open scoped BigOperators

namespace Helfgott

noncomputable def expSum (a : ℕ → ℂ) (α : AddCircle (1 : ℝ)) : ℂ :=
  ∑' n : ℕ, a n * fourier (n : ℤ) α

def tripleIndices (N : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)) ×ˢ Finset.range (N + 1)).filter
    (fun t => t.1.1 + t.1.2 + t.2 = N)

noncomputable def tripleCount (a b c : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ t ∈ tripleIndices N, a t.1.1 * b t.1.2 * c t.2

end Helfgott
