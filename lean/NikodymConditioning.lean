module
public import NikodymOrigin

@[expose] public noncomputable section
namespace NikodymUniform
open Finset
open scoped BigOperators

/-- A uniform family of pairs can be sampled as two independent families. -/
theorem expect_split_coefficients {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    [Fintype B] (f : (I → A × B) → ℝ) :
    (𝔼 w, f w) = 𝔼 a : I → A, 𝔼 b : I → B, f (fun i => (a i,b i)) := by
  classical
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => B)
  have h := Fintype.expect_equiv e f (fun v => f (fun i => (v.1 i,v.2 i))) (fun _ => rfl)
  rwa [← univ_product_univ,expect_product] at h

/-- Split out any specified zero-constant slot before averaging its linear
and quadratic parts. -/
theorem expect_split_slot {A : Type*} [Fintype A] {k : ℕ} (i : Fin (k + 1))
    (f : (Fin (k + 1) → A) → ℝ) :
    (𝔼 w, f w) = 𝔼 p : A, 𝔼 w : Fin k → A, f (i.insertNth p w) := by
  classical
  let e := Fin.insertNthEquiv (fun _ : Fin (k+1) => A) i
  have h := Fintype.expect_equiv e (fun v => f (i.insertNth v.1 v.2)) f (fun _ => rfl)
  rw [← univ_product_univ,expect_product] at h
  exact h.symm

theorem failsAtOrigin_reindex {F V C I J : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [DecidableEq V] (e : J ≃ I)
    (forms : I → AffineQuad F V) (mask : V → C) (G : Finset C) :
    failsAtOrigin (forms ∘ e) mask G ↔ failsAtOrigin forms mask G := by
  classical
  have hit (x : V) : (∃ j, affineValue (forms (e j)) x = 0) ↔
      ∃ i, affineValue (forms i) x = 0 := by
    constructor
    · rintro ⟨j,h⟩
      exact ⟨e j,h⟩
    · rintro ⟨i,h⟩
      exact ⟨e.symm i,by simpa using h⟩
  simp only [failsAtOrigin,Function.comp_apply,hit]

open scoped Classical in
/-- The origin failure in the original draw is the average of the conditional
failures obtained by fixing all constant terms. -/
theorem origin_probability_by_constants {F V C I : Type*} [Fintype I] [DecidableEq I]
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup V] [Module F V] [Fintype V]
    [DecidableEq V] [Fintype (Module.Dual F V)] [Fintype (QuadraticForm F V)]
    [Fintype C] (G : Finset C) :
    (𝔼 draw : (I → AffineQuad F V) × (V → C),
      if failsAtOrigin draw.1 draw.2 G then (1:ℝ) else 0) =
    𝔼 c : I → F, 𝔼 p : I → Module.Dual F V × QuadraticForm F V, 𝔼 mask : V → C,
      if failsAtOrigin (fun i => (c i,p i)) mask G then (1:ℝ) else 0 := by
  classical
  rw [← univ_product_univ,expect_product]
  exact expect_split_coefficients (fun forms : I → AffineQuad F V =>
    𝔼 mask : V → C, if failsAtOrigin forms mask G then (1:ℝ) else 0)

end NikodymUniform
