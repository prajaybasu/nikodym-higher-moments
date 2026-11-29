module
public import NikodymConditioning

@[expose] public noncomputable section
namespace NikodymUniform
open Finset
open scoped BigOperators

variable {F V C : Type*} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
  [Fintype (Module.Dual F V)] [Fintype (QuadraticForm F V)]
  [Fintype (Projectivization F V)] [Fintype C] [Nonempty C] [DecidableEq C]

open scoped Classical in
def momentRatio (F V : Type*) [Field F] [AddCommGroup V] [Module F V] [Fintype F]
    [DecidableEq F] [Fintype (QuadraticForm F V)] [Fintype (Projectivization F V)]
    (k r : ℕ) (μ : ℝ) : ℝ :=
  (𝔼 Q : Fin k → QuadraticForm F V, (((univ.filter (fun v : Projectivization F V =>
    ∀ i, quadraticChar F (Q i v.rep) = -1)).card : ℝ)-μ)^(2*r))/(μ/2)^(2*r)

open scoped Classical in
def conditionalFailure {k : ℕ} (c : Fin k → F) (G : Finset C) : ℝ :=
  𝔼 p : Fin k → Module.Dual F V × QuadraticForm F V, 𝔼 mask : V → C,
    if failsAtOrigin (fun i => (c i,p i)) mask G then (1:ℝ) else 0

omit [DecidableEq V] [Fintype V] [Fintype (Module.Dual F V)] in
theorem momentRatio_nonneg (k r : ℕ) (μ : ℝ) : 0 ≤ momentRatio F V k r μ := by
  classical
  unfold momentRatio
  simp only [Nat.mul_comm 2 r,pow_mul]
  exact div_nonneg (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

omit [DecidableEq C] in
theorem conditionalFailure_none {k r : ℕ} (four : (4 : F) ≠ 0) (c : Fin k → F)
    (hc : ∀ i, c i ≠ 0) (G : Finset C) {μ : ℝ} (hp : 0 < μ) :
    conditionalFailure (V:=V) c G ≤ momentRatio F V k r μ := by
  classical
  unfold conditionalFailure
  rw [expect_split_coefficients]
  apply expect_le univ_nonempty
  intro l _
  exact masked_zero_case_probability four k r c hc l G μ hp

omit [Fintype (Projectivization F V)] [Nonempty C] [DecidableEq C] in
theorem conditionalFailure_perm {k : ℕ} (c : Fin k → F) (e : Equiv.Perm (Fin k))
    (G : Finset C) : conditionalFailure (V:=V) c G = conditionalFailure (V:=V) (c ∘ e) G := by
  classical
  unfold conditionalFailure
  let iso := e.symm.arrowCongr (Equiv.refl (Module.Dual F V × QuadraticForm F V))
  apply Fintype.expect_equiv iso
  intro p
  apply expect_congr rfl
  intro mask _
  have h := failsAtOrigin_reindex e (fun i => (c i,p i)) mask G
  change (if _ then _ else _) = (if failsAtOrigin ((fun i => (c i,p i)) ∘ e) mask G then _ else _)
  rw [propext h]

omit [DecidableEq C] in
theorem conditionalFailure_head {k r n : ℕ} (four : (4 : F) ≠ 0) (c : Fin (k + 1) → F)
    (zero : c 0 = 0) (hc : ∀ i : Fin k, c i.succ ≠ 0) (G : Finset C)
    {μ : ℝ} (hn : 0<n) (cut : 4*(n:ℝ)≤μ) :
    conditionalFailure (V:=V) c G ≤ momentRatio F V k r μ + 2/(Fintype.card F:ℝ)^2 +
      (1-(G.card:ℝ)/Fintype.card C)^n := by
  classical
  let U := Module.Dual F V × QuadraticForm F V
  let cost (w : Fin k → U) (p : U) := 𝔼 mask : V → C, if
    failsAtOrigin (Fin.cons ((0, p) : AffineQuad F V) (fun i => (c i.succ,
        w i))) mask G then (1 : ℝ) else 0
  have split : conditionalFailure (V:=V) c G = 𝔼 w : Fin k → U, 𝔼 p : U, cost w p := by
    unfold conditionalFailure
    rw [expect_split_slot (0:Fin (k+1)),expect_comm]
    apply expect_congr rfl
    intro w _
    apply expect_congr rfl
    intro p _
    have eqn : (fun i : Fin (k + 1) => ((c i, Fin.insertNth (α := fun _ =>
        U) 0 p w i) : AffineQuad F V)) =
        Fin.cons ((0,p):AffineQuad F V) (fun i => (c i.succ,w i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [zero]
      · simp [Fin.insertNth_zero']
    simp only [eqn,cost]
  rw [split,expect_split_coefficients]
  apply expect_le univ_nonempty
  intro l _
  exact masked_one_case_probability four k r n (fun i => c i.succ) hc l G μ hn cut

omit [DecidableEq C] in
theorem conditionalFailure_one {k r n : ℕ} (four : (4 : F) ≠ 0) (c : Fin (k + 1) → F)
    (one : (univ.filter (fun i => c i = 0)).card = 1) (G : Finset C)
    {μ : ℝ} (hn : 0 < n) (cut : 4 * (n : ℝ) ≤ μ) :
    conditionalFailure (V:=V) c G ≤ momentRatio F V k r μ + 2/(Fintype.card F:ℝ)^2 +
      (1-(G.card:ℝ)/Fintype.card C)^n := by
  classical
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  have unique (j : Fin (k+1)) : c j = 0 ↔ j=i := by
    have := Finset.ext_iff.mp hi j
    simpa using this
  let e := Equiv.swap (0:Fin (k+1)) i
  rw [conditionalFailure_perm c e G]
  apply conditionalFailure_head four _ _ _ G hn cut
  · simp [e,Function.comp_apply,unique]
  · intro j h
    have bad := (unique _).mp h
    have z : e 0=i := Equiv.swap_apply_left ..
    exact Fin.succ_ne_zero j (e.injective (bad.trans z.symm))

open scoped Classical in
omit [DecidableEq C] in
theorem origin_failure_budget {k r n : ℕ} (four : (4 : F) ≠ 0) (G : Finset C)
    {μ ν : ℝ} (hp : 0 < μ) (hn : 0 < n) (cut : 4 * (n : ℝ) ≤ ν) :
    (𝔼 draw : (Fin (k+1) → AffineQuad F V) × (V → C),
      if failsAtOrigin draw.1 draw.2 G then (1:ℝ) else 0) ≤
      momentRatio F V (k+1) r μ +
      (momentRatio F V k r ν + 2/(Fintype.card F:ℝ)^2 + (1-(G.card:ℝ)/Fintype.card C)^n)*
      ((k+1:ℕ)/ (Fintype.card F:ℝ)) + ((k+1).choose 2:ℝ)/(Fintype.card F:ℝ)^2 := by
  classical
  rw [origin_probability_by_constants]
  apply constant_pattern_average (conditionalFailure (V:=V) · G)
  · exact momentRatio_nonneg _ _ _
  · have a : 0 ≤ 1-(G.card:ℝ)/Fintype.card C :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast card_le_univ G))
    have h : 0 ≤ momentRatio F V k r ν := momentRatio_nonneg _ _ _
    positivity
  · intro c hc; exact conditionalFailure_none four c hc G hp
  · intro c h; exact conditionalFailure_one four c h G hn cut
  · intro c; exact expect_le univ_nonempty fun p _ => expect_le univ_nonempty fun mask _ => by
      split <;> norm_num

end NikodymUniform
