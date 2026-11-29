module
public import NikodymUniform
public import NikodymStepanovCharacter
public import NikodymStepanovCount
public import NikodymStepanovRank
public import NikodymStepanovZeros

/-! Unconditional Stepanov character-sum estimate for shifted quadratic products. -/
@[expose] public noncomputable section
namespace NikodymUniform
open Finset Polynomial

/-- Stepanov's construction bounds the excess of the positive character fibre.
Translation and a nonsquare twist then control both signs of the split sum. -/
theorem splitCharacterEstimate (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    SplitCharacterEstimate F := by
  classical
  constructor
  intro odd S hS
  apply split_sum_of_count odd S hS
  intro f hs
  let q := Fintype.card F
  let H := univ.filter fun x : F ↦ quadraticChar F (f.eval x) = 1
  have hm : 1 ≤ f.natDegree := by
    rw [← hs, rootMultiplicity_eq_natTrailingDegree']
    exact f.natTrailingDegree_le_natDegree
  have hf : f ≠ 0 := by rintro rfl; simp at hs
  apply stepanov_fibre_error (q := q) (H := H.card) Fintype.card_pos hm
    (card_filter_le .. |>.trans_eq (card_univ : (univ : Finset F).card = q))
  intro large
  let n := q.sqrt / 4
  let A := q / 2
  let B := n + 2 * f.natDegree + 2
  obtain ⟨_, hD, hdim, _⟩ := stepanov_parameters (m := f.natDegree) large
  obtain ⟨c₀, c₁, hc, hj⟩ := stepanov_auxiliary f hf A B (2*n) A hD hdim
  have hr := stepanov_rank (q := q) hs (le_refl A) (show A + A ≤ q by dsimp [A]; omega)
    c₀ c₁ hc
  have hchar : ringChar F ≠ 2 := by
    intro he
    have even := FiniteField.even_card_of_char_two he
    obtain ⟨k, hk⟩ := odd
    omega
  refine (stepanov_root_budget H hr (2*n) ?_).trans (stepanov_degree f A B q A c₀ c₁)
  intro x hx
  have hp := (mem_filter.mp hx).2
  have hn : f.eval x ≠ 0 := by intro hz; simp [hz] at hp
  apply hj x hn
  change f.eval x ^ (Fintype.card F / 2) = 1
  rw [← quadraticChar_eq_pow_of_char_ne_two' hchar, hp, Int.cast_one]

end NikodymUniform
