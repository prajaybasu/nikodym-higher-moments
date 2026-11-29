module

public import Mathlib

public section

/-!
# Advertised statement: uniform random-quadric Nikodym bound

For every fixed dimension `d ≥ 3` and every `η > 0`, there is a single threshold `q₀`
such that every finite field `F` of odd cardinality `q ≥ q₀` admits a Nikodym set
`N ⊆ F^d` of size at most `q^d - ((d - 1) / log 2 - η) q^(d - 1) log q`.
-/

/-- Uniform upper bound on the minimum cardinality of a Nikodym set in `F^d`
for all sufficiently large finite fields `F` of odd cardinality. -/
theorem Nikodym.main (d : ℕ) (hd : 3 ≤ d) (η : ℝ) (hη : 0 < η) :
    ∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) → q₀ ≤ Fintype.card F →
      ∃ N : Finset (Fin d → F),
        (∀ x : Fin d → F, ∃ v : Fin d → F, v ≠ 0 ∧ ∀ t : F, t ≠ 0 → x + t • v ∈ N) ∧
        (N.card : ℝ) ≤ (Fintype.card F : ℝ) ^ d -
          (((d : ℝ) - 1) / Real.log 2 - η) *
            (Fintype.card F : ℝ) ^ (d - 1) * Real.log (Fintype.card F) := by
  sorry
