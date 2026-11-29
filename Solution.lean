module

public import NikodymEndpoint

public section

/-!
# Proved solution: uniform random-quadric Nikodym bound

Comparator checks that `Nikodym.main` matches `Challenge.lean` identically
and depends only on `propext`, `Quot.sound`, and `Classical.choice`.
-/

theorem Nikodym.main (d : ℕ) (hd : 3 ≤ d) (η : ℝ) (hη : 0 < η) :
    ∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) → q₀ ≤ Fintype.card F →
      ∃ N : Finset (Fin d → F),
        (∀ x : Fin d → F, ∃ v : Fin d → F, v ≠ 0 ∧ ∀ t : F, t ≠ 0 → x + t • v ∈ N) ∧
        (N.card : ℝ) ≤ (Fintype.card F : ℝ) ^ d -
          (((d : ℝ) - 1) / Real.log 2 - η) *
            (Fintype.card F : ℝ) ^ (d - 1) * Real.log (Fintype.card F) :=
  NikodymEndpoint.main d hd η hη
