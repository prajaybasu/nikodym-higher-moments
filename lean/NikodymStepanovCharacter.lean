module
public import Mathlib

/-! Reduction of the split quadratic character sum to positive fibres. -/
@[expose] public section
namespace NikodymUniform

open Finset Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem character_sum_le_pos (f : F[X]) (hf : f ≠ 0) :
    (∑ x : F, (quadraticChar F (f.eval x) : ℝ)) ≤
      2 * ((univ.filter fun x : F ↦ quadraticChar F (f.eval x) = 1).card : ℝ) +
        f.natDegree - Fintype.card F := by
  classical
  have point (x : F) : (quadraticChar F (f.eval x) : ℝ) =
      2 * (if quadraticChar F (f.eval x) = 1 then 1 else 0) +
        (if f.eval x = 0 then 1 else 0) - 1 := by
    by_cases h : f.eval x = 0
    · simp [h]
    · rcases quadraticChar_dichotomy h with e | e <;> norm_num [e, h]
  have incl : (univ.filter fun x : F ↦ f.eval x = 0) ⊆ f.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hf).mpr (mem_filter.mp hx).2)
  have hc := (card_le_card incl).trans (f.roots.toFinset_card_le.trans (card_roots' f))
  simp only [point, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_boole, sum_const,
    card_univ, nsmul_eq_mul, mul_one]
  gcongr

/-- Twisting by a nonsquare converts the lower character bound to a second upper bound.
A translation places one of the distinct roots at the origin. -/
theorem split_sum_of_count (odd : Odd (Fintype.card F)) (S : Finset F) (hS : S.Nonempty)
    (h : ∀ f : F[X], f.rootMultiplicity 0 = 1 →
      2 * ((univ.filter fun x : F ↦ quadraticChar F (f.eval x) = 1).card : ℝ) +
        f.natDegree - Fintype.card F ≤ (128 * f.natDegree : ℝ) * Real.sqrt (Fintype.card F)) :
    |(∑ c : F, ∏ a ∈ S, (quadraticChar F (c + a) : ℝ))| ≤
      (128 * S.card : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  obtain ⟨b, hb⟩ := hS
  let R := S.image (fun a ↦ b - a)
  let f : F[X] := ∏ a ∈ R, (X - C a)
  have hinj : Function.Injective (fun a : F ↦ b - a) := sub_right_injective
  have h0 : (0 : F) ∈ R := mem_image.mpr ⟨b, hb, sub_self b⟩
  have hm : f.rootMultiplicity 0 = 1 := by
    rw [← count_roots, show f.roots = R.val from roots_prod_X_sub_C R]
    exact Multiset.count_eq_one_of_mem R.nodup h0
  have hd : f.natDegree = S.card := by
    dsimp only [f]
    rw [natDegree_prod_of_monic _ _ (fun a _ ↦ monic_X_sub_C a)]
    simpa only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one] using
      card_image_of_injective S hinj
  have upper (g : F[X]) (hg : g.rootMultiplicity 0 = 1) :
      (∑ x : F, (quadraticChar F (g.eval x) : ℝ)) ≤
        (128 * g.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
    have hne : g ≠ 0 := by rintro rfl; simp at hg
    exact (character_sum_le_pos g hne).trans (h g hg)
  have hchar : ringChar F ≠ 2 := by
    intro e
    have hz := FiniteField.even_card_of_char_two e
    obtain ⟨k, hk⟩ := odd
    omega
  obtain ⟨n, hn⟩ := quadraticChar_exists_neg_one' hchar
  have lower := upper (C (n : F) * f) (by rwa [rootMultiplicity_C_mul n.ne_zero])
  simp only [natDegree_C_mul n.ne_zero, eval_mul, eval_C, map_mul, hn, neg_one_mul,
    Int.cast_neg, sum_neg_distrib] at lower
  have eqsum : (∑ c : F, ∏ a ∈ S, (quadraticChar F (c + a) : ℝ)) =
      ∑ x : F, (quadraticChar F (f.eval x) : ℝ) := by
    rw [← Equiv.sum_comp (Equiv.addRight b) (fun x ↦ (quadraticChar F (f.eval x) : ℝ))]
    refine sum_congr rfl fun c _ ↦ ?_
    simp only [f, eval_prod, eval_sub, eval_X, eval_C, Equiv.coe_addRight]
    rw [show R = _ from rfl, prod_image hinj.injOn, map_prod, Int.cast_prod]
    apply prod_congr rfl
    intro a _
    rw [show c + b - (b - a) = c + a by abel]
  rw [eqsum, ← hd, abs_le]
  exact ⟨neg_le.mp lower, upper f hm⟩

end NikodymUniform
