module
public import Mathlib

@[expose] public section
namespace NikodymEndpoint

def Statement : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (η : ℝ), 0 < η →
    ∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Odd (Fintype.card F) → q₀ ≤ Fintype.card F →
      ∃ N : Finset (Fin d → F),
        (∀ x : Fin d → F, ∃ v : Fin d → F, v ≠ 0 ∧ ∀ t : F, t ≠ 0 → x + t • v ∈ N) ∧
        (N.card : ℝ) ≤ (Fintype.card F : ℝ) ^ d -
          (((d - 1 : ℕ) : ℝ) / Real.log 2 - η) *
            (Fintype.card F : ℝ) ^ (d - 1) * Real.log (Fintype.card F)

end NikodymEndpoint
