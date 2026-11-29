module
public import NikodymScale

/-! The origin failures and the rescue experiment use the same mask. -/
@[expose] public noncomputable section
namespace NikodymUniform
open Finset
open scoped BigOperators

def failsAtOrigin {F V C ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [DecidableEq V] (forms : ι → AffineQuad F V)
    (mask : V → C) (G : Finset C) : Prop :=
  ∀ v : Projectivization F V, ∃ x ∈ puncturedLine (0:V) v,
    (∃ i, affineValue (forms i) x=0) ∧ mask x ∉ G

open scoped Classical in
theorem origin_failure_iff {F V C ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] [DecidableEq C]
    (forms : ι → AffineQuad F V) (mask : V → C) (G : Finset C) :
    (∀ v : Projectivization F V, ¬ puncturedLine (0:V) v ⊆
      (univ.filter (fun x => (∃ i, affineValue (forms i) x=0) ∧ mask x ∉ G))ᶜ) ↔
      failsAtOrigin forms mask G := by
  classical
  simp [failsAtOrigin,Finset.subset_iff]

theorem no_punctured_hit_of_discriminant {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [DecidableEq V]
    (P : AffineQuad F V) (v : Projectivization F V)
    (avoid : quadraticChar F ((P.2.1 v.rep) ^ 2 - 4 * P.1 * P.2.2 v.rep) = -1)
    {x : V} (onLine : x ∈ puncturedLine (0 : V) v) : affineValue P x ≠ 0 := by
  classical
  intro hit
  obtain ⟨t,_,rfl⟩ := mem_image.mp onLine
  simp only [affineValue,zero_add,map_smul,QuadraticMap.map_smul,smul_eq_mul,← sq] at hit
  apply quadraticChar_neg_one_iff_not_isSquare.mp avoid
  refine ⟨P.2.1 v.rep+2*P.2.2 v.rep*(t:F),?_⟩
  linear_combination -4*P.2.2 v.rep*hit

theorem one_zero_failure_implies_rescue_failure {F V C ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup V] [Module F V] [DecidableEq V] (i₀ : ι)
    (forms : ι → AffineQuad F V) (zero : (forms i₀).1 = 0) (mask : V → C) (G : Finset C)
    (bad : failsAtOrigin forms mask G) :
    ∀ v : Projectivization F V,
      (∀ i, i ≠ i₀ → quadraticChar F (((forms i).2.1 v.rep) ^ 2 - 4 * (forms i).1 * (forms
          i).2.2 v.rep) = -1) →
      ∃ x ∈ (puncturedLine (0:V) v).filter (fun x => (forms i₀).2.1 x+(forms i₀).2.2 x=0),
        mask x ∉ G := by
  classical
  intro v survive
  obtain ⟨x,hx,⟨i,hit⟩,miss⟩ := bad v
  have h : i=i₀ := by
    by_contra ne
    exact no_punctured_hit_of_discriminant (forms i) v (survive i ne) hx hit
  subst i
  exact ⟨x,mem_filter.mpr ⟨hx,by simpa [affineValue,zero] using hit⟩,miss⟩

open scoped Classical in
/-- With no vanishing constant the failure in the actual masked experiment
is bounded by the centered direction moment, uniformly over all linear
parts. Integration over the mask preserves the inequality. -/
theorem masked_zero_case_probability {F V C : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] [Fintype (QuadraticForm F V)]
    [Fintype (Projectivization F V)] [Fintype C] [Nonempty C]
    (four : (4 : F) ≠ 0) (k r : ℕ) (c : Fin k → F) (hc : ∀ i, c i ≠ 0)
    (l : Fin k → Module.Dual F V) (G : Finset C) (μ : ℝ) (hp : 0 < μ) :
    let X (Q : Fin k → QuadraticForm F V) : ℝ := (univ.filter (fun v : Projectivization F V =>
      ∀ i, quadraticChar F (Q i v.rep) = -1)).card
    (𝔼 R : Fin k → QuadraticForm F V, 𝔼 mask : V → C,
      if failsAtOrigin (fun i => (c i,l i,R i)) mask G then (1:ℝ) else 0) ≤
      (𝔼 Q, (X Q-μ)^(2*r))/(μ/2)^(2*r) := by
  classical
  intro X
  apply le_trans _ (zero_case_probability four k r c hc l μ hp)
  apply expect_le_expect
  intro R _
  apply expect_le univ_nonempty
  intro mask _
  split_ifs with bad root root <;> norm_num
  exfalso; apply root
  intro v
  obtain ⟨x,hx,⟨i,hit⟩,_⟩ := bad v
  obtain ⟨t,_,rfl⟩ := mem_image.mp hx
  refine ⟨i,(t:F),t.ne_zero,?_⟩
  simpa [affineValue,QuadraticMap.map_smul,smul_eq_mul,pow_two,mul_assoc] using hit

open scoped Classical in
/-- Conditional failure when only the distinguished polynomial has zero
constant. The comparison is pointwise in the mask and the discriminant
change of variables is applied only to the other quadrics. -/
theorem masked_one_case_probability {F V C : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [Fintype (Module.Dual F V)] [Fintype (QuadraticForm F V)] [Fintype (Projectivization F V)]
    [Fintype C] [Nonempty C] (four : (4 : F) ≠ 0)
    (k r n : ℕ) (c : Fin k → F) (hc : ∀ i, c i ≠ 0) (l : Fin k → Module.Dual F V)
    (G : Finset C) (μ : ℝ) (hn : 0 < n) (cut : 4 * (n : ℝ) ≤ μ) :
    let S (Q : Fin k → QuadraticForm F V) := univ.filter (fun v : Projectivization F V =>
      ∀ i, quadraticChar F (Q i v.rep) = -1)
    (𝔼 R : Fin k → QuadraticForm F V, 𝔼 p : Module.Dual F V × QuadraticForm F V,
      𝔼 mask : V → C, if failsAtOrigin (Fin.cons ((0,p):AffineQuad F V)
        (fun i => (c i,l i,R i))) mask G then (1:ℝ) else 0) ≤
      (𝔼 Q, ((S Q).card-μ)^(2*r))/(μ/2)^(2*r) + 2/(Fintype.card F:ℝ)^2 +
        (1-(G.card:ℝ)/Fintype.card C)^n := by
  classical
  intro S
  let D (R : Fin k → QuadraticForm F V) (i : Fin k) :=
    QuadraticMap.linMulLin (l i) (l i)-(4*c i) • R i
  let cost (Q : Fin k → QuadraticForm F V) :=
    𝔼 p : Module.Dual F V × QuadraticForm F V, 𝔼 mask : V → C,
      if ∀ v ∈ S Q, ∃ x ∈ (puncturedLine (0:V) v).filter (fun x => p.1 x+p.2 x=0),
        mask x ∉ G then (1:ℝ) else 0
  have comparison : (𝔼 R : Fin k → QuadraticForm F V, 𝔼 p : Module.Dual F V × QuadraticForm F V,
      𝔼 mask : V → C, if failsAtOrigin (Fin.cons ((0,p):AffineQuad F V)
        (fun i => (c i,l i,R i))) mask G then (1:ℝ) else 0) ≤ 𝔼 R, cost (D R) := by
    apply expect_le_expect
    intro R _
    dsimp only [cost]
    apply expect_le_expect
    intro p _
    apply expect_le_expect
    intro mask _
    split_ifs with bad rescued rescued <;> norm_num
    exfalso
    apply rescued
    intro v survive
    apply one_zero_failure_implies_rescue_failure (0:Fin (k+1))
      (Fin.cons ((0,p):AffineQuad F V) (fun i => (c i,l i,R i))) (by rfl) mask G bad v
    intro i ne
    refine Fin.cases (fun impossible => (impossible rfl).elim) (fun i _ => ?_) i ne
    have h := (mem_filter.mp survive).2 i
    simpa [D,QuadraticMap.linMulLin_apply,pow_two,smul_eq_mul] using h
  have law := discriminant_family four c hc l cost
  apply (comparison.trans_eq law).trans
  apply le_trans _ (one_zero_average S G μ n r hn cut)
  dsimp only [cost]
  apply expect_le_expect
  intro Q _
  apply expect_le_expect
  intro p _
  apply expect_le_expect
  intro mask _
  split_ifs <;> norm_num
end NikodymUniform
