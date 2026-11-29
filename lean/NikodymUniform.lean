module
public import Mathlib

@[expose] public section
namespace NikodymUniform
open Finset
open scoped BigOperators

/-- The split character-sum estimate used by the moment calculation. -/
structure SplitCharacterEstimate (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Prop where
  shifts : Odd (Fintype.card F) → ∀ (S : Finset F), S.Nonempty →
    |(∑ c : F, ∏ a ∈ S, (quadraticChar F (c + a) : ℝ))| ≤
      (128 * S.card : ℝ) * Real.sqrt (Fintype.card F)

def IsNikodym {F : Type*} [Field F] (d : ℕ) (N : Set (Fin d → F)) : Prop :=
  ∀ x, ∃ v : Fin d → F, v ≠ 0 ∧ ∀ t : F, t ≠ 0 → x + t • v ∈ N

/-- A uniform quadric separates two normalized directions even on a prescribed
complement of the common shift. The functional is onto by rescaling a witness. -/
theorem onto_complement {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (f : V →ₗ[F] F) (U W : Submodule F V) (hs : U ⊔ W = ⊤)
    (hU : U ≤ LinearMap.ker f) (hw : ∃ x, f x ≠ 0) :
    Function.Surjective (f.domRestrict W) := by
  obtain ⟨x, hx⟩ := hw
  have hx' : x ∈ U ⊔ W := by rw [hs]; trivial
  obtain ⟨u, hu, w, hw', heq⟩ := Submodule.mem_sup.mp hx'
  have hfw : f w ≠ 0 := by
    rwa [← heq, map_add, (LinearMap.mem_ker.mp (hU hu)), zero_add] at hx
  intro t
  refine ⟨(t / f w) • (⟨w, hw'⟩ : W), ?_⟩
  simp [LinearMap.domRestrict, hfw]

/-- A nonsquare discriminant excludes all roots, also when the quadratic
coefficient vanishes. -/
theorem nonsquare_no_root {F : Type*} [Field F] (L R t : F)
    (h : ¬ IsSquare (L^2 - 4*R)) : 1 + L*t + R*t^2 ≠ 0 := by
  intro hzero
  apply h
  refine ⟨L+2*R*t, ?_⟩
  linear_combination -4*R*hzero

/-- Number of injective tuples in the surviving directions. -/
theorem surviving_tuples {α : Type*} (S : Finset α) (m : ℕ) :
    Fintype.card (Fin m ↪ S) = S.card.descFactorial m := by
  simp [Fintype.card_embedding_eq]

theorem centered_expand {α : Type*} [Fintype α] (Y : α → ℝ) (ρ : ℝ) (n : ℕ) :
    (∑ i, (Y i - ρ))^n = ∑ t : Fin n → α, ∏ j, (Y (t j) - ρ) :=
  Fintype.sum_pow _ _

theorem indicator_power {Y : ℝ} (h : Y = 0 ∨ Y = 1) (ρ : ℝ) (e : ℕ) :
    (Y-ρ)^e = ((1-ρ)^e - (-ρ)^e)*Y + (-ρ)^e := by
  rcases h with rfl | rfl <;> simp

theorem singleton_cancellation {ι : Type*} (I : Finset ι) (e : ι → ℕ) (ρ : ℝ)
    (hs : ∃ i ∈ I, e i = 1) :
    ∏ i ∈ I, (((1-ρ)^(e i) - (-ρ)^(e i))*ρ + (-ρ)^(e i)) = 0 := by
  obtain ⟨i, hi, he⟩ := hs
  exact prod_eq_zero hi (by rw [he]; ring)

theorem retained_power {ι : Type*} [DecidableEq ι] {J I : Finset ι} (hJ : J ⊆ I)
    (e : ι → ℕ) (he : ∀ i ∈ I, 1 ≤ e i) {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    ρ^(J.card + ∑ i ∈ I \ J, e i) ≤ ρ^I.card := by
  apply pow_le_pow_of_le_one h₀ h₁
  have h := sum_le_sum (s := I \ J) (f := fun _ ↦ (1 : ℕ)) (g := e)
    (fun i hi ↦ he i (mem_sdiff.mp hi).1)
  simp only [sum_const, smul_eq_mul, mul_one] at h
  have := card_sdiff_add_card_eq_card hJ
  omega

theorem repeated_labels {ι : Type*} (I : Finset ι) (e : ι → ℕ) (r : ℕ)
    (he : ∀ i ∈ I, 2 ≤ e i) (ht : ∑ i ∈ I, e i = 2 * r) : I.card ≤ r := by
  have h := sum_le_sum (s := I) (f := fun _ ↦ (2 : ℕ)) he
  simp [ht] at h
  omega

/-- Incidences of an ordered injective tuple of directions with a list of
independent trials can be counted in either order, for any list length. -/
theorem tuple_incidence {α Ω : Type*} [Fintype α] [Fintype Ω]
    (hit : Ω → α → Prop) [DecidableRel hit] (m j : ℕ) :
    (∑ T : Fin m ↪ α, (univ.filter (fun w : Ω ↦ ∀ i, hit w (T i))).card ^ j) =
    ∑ w : Fin j → Ω, (univ.filter (fun a : α ↦ ∀ l, hit (w l) a)).card.descFactorial m := by
  classical
  let A (T : Fin m ↪ α) := {w : Ω // ∀ i, hit w (T i)}
  let B (w : Fin j → Ω) := {a : α // ∀ l, hit (w l) a}
  let equiv : (Σ T : Fin m ↪ α, Fin j → A T) ≃ (Σ w : Fin j → Ω, Fin m ↪ B w) :=
    { toFun := fun ⟨T,v⟩ ↦ ⟨fun l ↦ (v l).val,
        ⟨fun i ↦ ⟨T i, fun l ↦ (v l).property i⟩,
         fun _ _ h ↦ T.injective (congrArg Subtype.val h)⟩⟩
      invFun := fun ⟨w,T⟩ ↦ ⟨⟨fun i ↦ (T i).val, fun _ _ h ↦ T.injective (Subtype.ext h)⟩,
        fun l ↦ ⟨w l, fun i ↦ (T i).property l⟩⟩
      left_inv := fun ⟨_,_⟩ ↦ rfl
      right_inv := fun ⟨_,_⟩ ↦ rfl }
  simpa [A, B, Fintype.card_subtype] using Fintype.card_congr equiv

/-- If the bad events each occupy at most C possibilities, their union misses
some choice as soon as the total number of choices exceeds m C. -/
theorem avoid_union {α ι : Type*} [Fintype α]
    (I : Finset ι) (bad : ι → Finset α) (C : ℕ)
    (hb : ∀ i ∈ I, (bad i).card ≤ C) (h : I.card * C < Fintype.card α) :
    ∃ a : α, ∀ i ∈ I, a ∉ bad i := by
  classical
  have h' : (I.biUnion bad).card < Fintype.card α :=
    (card_biUnion_le.trans ((sum_le_sum hb).trans_eq (by simp))).trans_lt h
  by_contra! hc
  have hall : I.biUnion bad = univ := eq_univ_of_forall (fun x ↦ mem_biUnion.mpr (hc x))
  simp [hall] at h'

/-- The repair is valid in every finite incidence space with disjoint
punctured lines through each centre. The cost is stated without division. -/
theorem repair {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [Nonempty ι]
    (line : α → ι → Finset α) (disj : ∀ x, Pairwise (fun i j ↦ Disjoint (line x i) (line x j)))
    (N₀ : Finset α) :
    ∃ N : Finset α, N₀ ⊆ N ∧ (∀ x, ∃ i, line x i ⊆ N) ∧
      (N \ N₀).card * Fintype.card ι ≤
        (univ.filter (fun x ↦ ∀ i, ¬ line x i ⊆ N₀)).card * (univ \ N₀).card := by
  classical
  let holes (x : α) (i : ι) := line x i \ N₀
  have small (x : α) : ∃ i, (holes x i).card * Fintype.card ι ≤ (univ \ N₀).card := by
    obtain ⟨i, _, hi⟩ := exists_min_image univ (fun i ↦ (holes x i).card) univ_nonempty
    refine ⟨i, ?_⟩
    have hd : ((univ : Finset ι) : Set ι).PairwiseDisjoint (holes x) :=
      fun _ _ _ _ h ↦ (disj x h).mono (sdiff_subset ..) (sdiff_subset ..)
    calc
      _ = ∑ _j : ι, (holes x i).card := by simp [Nat.mul_comm]
      _ ≤ ∑ j : ι, (holes x j).card := sum_le_sum hi
      _ = (univ.biUnion (holes x)).card := (card_biUnion hd).symm
      _ ≤ _ := card_le_card (by intro y hy; obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
                                exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hj).2⟩)
  choose idx cost using small
  let bad := univ.filter (fun x ↦ ∀ i, ¬ line x i ⊆ N₀)
  let added := bad.biUnion (fun x ↦ holes x (idx x))
  refine ⟨N₀ ∪ added, subset_union_left, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ bad
    · refine ⟨idx x, fun y hy ↦ ?_⟩
      by_cases h₀ : y ∈ N₀
      · exact mem_union_left _ h₀
      · exact mem_union_right _ (mem_biUnion.mpr ⟨x,h,mem_sdiff.mpr ⟨hy,h₀⟩⟩)
    · simp only [mem_filter, mem_univ, true_and, not_forall, Decidable.not_not, bad] at h
      obtain ⟨i,hi⟩ := h
      exact ⟨i,hi.trans subset_union_left⟩
  · have hsubset : (N₀ ∪ added) \ N₀ ⊆ added := by
      intro y hy
      exact (mem_union.mp (mem_sdiff.mp hy).1).resolve_left (mem_sdiff.mp hy).2
    calc
      _ ≤ added.card * Fintype.card ι := by exact Nat.mul_le_mul_right _ (card_le_card hsubset)
      _ ≤ (∑ x ∈ bad, (holes x (idx x)).card) * Fintype.card ι :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ _ := by rw [sum_mul]; simpa [bad] using sum_le_sum (s := bad) (fun x _ ↦ cost x)

/-- Telescoping powers on the unit interval. -/
theorem power_lipschitz {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (m : ℕ) :
    |x^m-y^m| ≤ m*|x-y| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hb : |y^m| ≤ 1 := by simpa [abs_pow] using pow_le_one₀ (abs_nonneg y) hy (n := m)
    calc
      _ = |x*(x^m-y^m) + y^m*(x-y)| := by congr 1; ring
      _ ≤ |x| * |x ^ m - y ^ m| + |y ^ m| * |x - y| := by
        simpa [abs_mul] using abs_add_le (x * (x ^ m - y ^ m)) (y ^ m * (x - y))
      _ ≤ 1*(m*|x-y|) + 1*|x-y| := by gcongr
      _ = _ := by push_cast; ring

/-- The quadratic Taylor remainder with its exact binomial coefficient. -/
theorem power_taylor {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (m : ℕ) :
    |x^m-y^m-(m:ℝ)*y^(m-1)*(x-y)| ≤ (m.choose 2 : ℝ)*(x-y)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ n =>
      let m := n+1
      let R := x^m-y^m-(m:ℝ)*y^(m-1)*(x-y)
      have idn : x^(m+1)-y^(m+1)-((m+1:ℕ):ℝ)*y^m*(x-y) =
          y*R + (x-y)*(x^m-y^m) := by
        dsimp [R,m]; simp only [pow_succ, Nat.cast_add, Nat.cast_one]; ring
      change |x^(m+1)-y^(m+1)-((m+1:ℕ):ℝ)*y^m*(x-y)| ≤ _
      rw [idn]
      calc
        _ ≤ |y| * |R| + |x - y| * |x ^ m - y ^ m| := by
          simpa [abs_mul] using abs_add_le (y * R) ((x - y) * (x ^ m - y ^ m))
        _ ≤ 1*((m.choose 2 : ℝ)*(x-y)^2) + |x-y| *(m*|x-y|) :=
          add_le_add (mul_le_mul hy ih (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left (power_lipschitz hx hy m) (abs_nonneg _))
        _ = _ := by
          change _ = ((m+1).choose (1+1) : ℝ)*_
          rw [show (m + 1).choose (1 + 1) = m + m.choose 2 by rw [Nat.choose_succ_succ m 1,
              Nat.choose_one_right], Nat.cast_add]
          push_cast
          dsimp [m]
          push_cast
          linear_combination ((n:ℝ)+1) * sq_abs (x-y)

/-- Unnormalized common-shift count, with the zero arguments still carrying
their character weight. Only the split character-sum estimate is used here. -/
theorem shift_character_product {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : SplitCharacterEstimate F) (odd : Odd (Fintype.card F)) (S : Finset F) :
    |(∑ c : F, ∏ a ∈ S, (1-(quadraticChar F (c+a) : ℝ))) - Fintype.card F| ≤
      2^S.card * (128 * S.card) * Real.sqrt (Fintype.card F) := by
  classical
  let U := S.powerset.erase ∅
  let χ (c a : F) : ℝ := quadraticChar F (c+a)
  let term (J : Finset F) : ℝ := (-1)^J.card * ∑ c : F, ∏ a ∈ J, χ c a
  have hsplit : (∑ c : F, ∏ a ∈ S, (1-χ c a)) = ∑ J ∈ S.powerset, term J := by
    simp_rw [prod_sub (fun _ ↦ (1 : ℝ))]; simp only [prod_const_one, mul_one]
    rw [sum_comm]; simp [term, mul_sum]
  have empty : (∅ : Finset F) ∈ S.powerset := by simp
  have rem := sum_erase_add _ term empty
  have bound (J : Finset F) (hJ : J ∈ U) :
      |term J| ≤ (128 * S.card)*Real.sqrt (Fintype.card F) := by
    have hj := mem_erase.mp hJ
    have w := W.shifts odd J (ne_empty_iff_nonempty.mp hj.1)
    dsimp [term,χ]
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact w.trans (mul_le_mul_of_nonneg_right (by
      have : (J.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card (mem_powerset.mp hj.2)
      linarith) (Real.sqrt_nonneg _))
  have eqn : (∑ c : F, ∏ a ∈ S, (1-χ c a)) - Fintype.card F = ∑ J ∈ U, term J := by
    rw [hsplit]; simpa only [U, term, card_empty, pow_zero, prod_empty, sum_const, card_univ,
        nsmul_eq_mul, mul_one, one_mul] using (eq_sub_of_add_eq rem).symm
  change |(∑ c : F, ∏ a ∈ S, (1-χ c a)) - Fintype.card F| ≤ _
  rw [eqn]
  calc
    _ ≤ ∑ J ∈ U, |term J| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _J ∈ U, (128 * S.card:ℝ)*Real.sqrt (Fintype.card F) := sum_le_sum bound
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast ((card_le_card (erase_subset ∅ S.powerset)).trans_eq (card_powerset S))

/-- Birthday bound before normalising. Multiplying by H avoids a separate
formula at tuple length zero. -/
theorem collision_count (H m : ℕ) :
    H * H^m ≤ H * H.descFactorial m + m.choose 2 * H^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m+1).choose 2 = m + m.choose 2 by
      rw [Nat.choose_succ_succ m 1, Nat.choose_one_right], Nat.descFactorial_succ, pow_succ]
    have hsub : H ≤ H-m+m := by omega
    have hmiss := Nat.mul_le_mul_right (H.descFactorial m) hsub
    have hfall := Nat.mul_le_mul_left m (H.descFactorial_le_pow m)
    have hl : H*H.descFactorial m ≤ (H-m)*H.descFactorial m + m*H^m := by
      nlinarith only [hmiss,hfall]
    nlinarith only [Nat.mul_le_mul_left H ih, Nat.mul_le_mul_left H hl]

theorem fraction_comparison {H M : ℕ} (h : H ≤ M) (m : ℕ) :
    H.descFactorial m * M^m ≤ H^m * M.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : (H-m)*M ≤ H*(M-m) := by
      by_cases hm : m ≤ H
      · have h1 := Nat.sub_add_cancel hm
        have h2 := Nat.sub_add_cancel (hm.trans h)
        nlinarith only [Nat.mul_le_mul_right M h1.le, Nat.mul_le_mul_left H h2.ge,
          Nat.mul_le_mul_left m h]
      · simp [Nat.sub_eq_zero_of_le (by omega : H ≤ m)]
    simpa only [Nat.descFactorial_succ,pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      using Nat.mul_le_mul ih step

/-- Sampling with and without replacement, with the sharp union-bound constant. -/
theorem sampling {H M m : ℕ} (h : H ≤ M) (hm : m ≤ M) (hM : 0 < M) :
    |(H.descFactorial m : ℝ)/(M.descFactorial m) - ((H:ℝ)/M)^m| ≤ (m.choose 2 : ℝ)/M := by
  have hpos : (0:ℝ) < M := by exact_mod_cast hM
  have hden : (0:ℝ) < M.descFactorial m := by exact_mod_cast Nat.descFactorial_pos.mpr hm
  have h1 : (H.descFactorial m : ℝ)*M^m ≤ (H:ℝ)^m*(M.descFactorial m) := by
    exact_mod_cast fraction_comparison h m
  rw [div_pow, abs_of_nonpos (sub_nonpos.mpr ((div_le_div_iff₀ hden (pow_pos hpos m)).mpr h1)),
      neg_sub]
  by_cases hz : H = 0
  · subst H
    cases m with
    | zero => simp
    | succ n =>
      have hn : (0 : ℝ) ≤ ((n + 1).choose 2 : ℝ) / M := by positivity
      simpa [Nat.descFactorial_succ] using hn
  have hH : (0:ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero hz
  cases m with
  | zero => simp
  | succ n =>
    have col : (H:ℝ)*H^(n+1) ≤ H*H.descFactorial (n+1)+(n+1).choose 2*H^(n+1) := by
      exact_mod_cast collision_count H (n+1)
    have he : (H:ℝ)^(n+1) ≤ (H.descFactorial (n+1) : ℝ) + (n+1).choose 2 * (H:ℝ)^n := by
      apply le_of_mul_le_mul_left _ hH
      calc
        _ ≤ _ := col
        _ = _ := by ring
    have hpow : (H:ℝ)^n ≤ (M:ℝ)^n := by gcongr
    have hden' : (M.descFactorial (n + 1) : ℝ) ≤ (M : ℝ) ^ (n + 1) := by
      exact_mod_cast M.descFactorial_le_pow _
    have hlow := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤
        H.descFactorial (n + 1)) hden hden'
    have hmain : (H:ℝ)^(n+1) ≤ H.descFactorial (n+1)+(n+1).choose 2*(M:ℝ)^n :=
      he.trans (by gcongr)
    have hd : (H:ℝ)^(n+1)/(M:ℝ)^(n+1) ≤
        H.descFactorial (n+1)/(M:ℝ)^(n+1) + (n+1).choose 2/(M:ℝ) := by
      field_simp
      have e := mul_le_mul_of_nonneg_right hmain hpos.le
      rw [add_mul] at e
      simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using e
    linarith

/-- Exact size of each fibre of a surjective additive map. -/
theorem fibre_count {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    [DecidableEq B] (f : A →+ B) (hf : Function.Surjective f) (b : B) :
    (univ.filter (fun x ↦ f x = b)).card * Fintype.card B = Fintype.card A := by
  classical
  have hs := sum_card_fiberwise_eq_card_filter (univ : Finset A) (univ : Finset B) f
  have he (y : B) := AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf b)
  simpa only [he, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, mem_univ, filter_true,
    Nat.mul_comm] using hs

theorem avoiding_linear_form {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Finite V] {m : ℕ} (v : Fin m → V) (hv : ∀ i, v i ≠ 0)
    (hm : m < Fintype.card F) : ∃ l : Module.Dual F V, ∀ i, l (v i) ≠ 0 := by
  classical
  let D := Module.Dual F V
  let : Finite D := Finite.of_injective (fun f : D ↦ (f : V → F)) DFunLike.coe_injective
  let := Fintype.ofFinite D
  let B (i : Fin m) := univ.filter (fun l : D ↦ l (v i) = 0)
  have cnt (i : Fin m) : (B i).card * Fintype.card F = Fintype.card D := by
    let E := Module.Dual.eval F V (v i)
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F (hv i)
    apply fibre_count E.toAddMonoidHom _ 0
    intro t
    exact ⟨t • l, by change t * l (v i) = t; rw [hl,mul_one]⟩
  by_cases h : m = 0
  · subst m; exact ⟨0,fun i ↦ i.elim0⟩
  let i : Fin m := ⟨0,Nat.pos_of_ne_zero h⟩
  have hc : 0 < (B i).card := by
    apply card_pos.mpr; exact ⟨0, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have bound : m*(B i).card < Fintype.card D := by
    rw [← cnt i, Nat.mul_comm (B i).card]; exact Nat.mul_lt_mul_of_pos_right hm hc
  obtain ⟨l,hl⟩ := avoid_union (univ : Finset (Fin m)) B (B i).card
    (fun j _ ↦ Nat.le_of_mul_le_mul_right (by rw [cnt j, cnt i]) Fintype.card_pos)
    (by simpa using bound)
  exact ⟨l,fun j h' ↦ hl j (mem_univ _) (by simp [B,h'])⟩

theorem normalized_quadrics_surject {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {v w : V} (hne : v ≠ w) (l : Module.Dual F V)
    (hv : l v = 1) (hw : l w = 1) :
    Function.Surjective (fun Q : QuadraticForm F V ↦ (Q v, Q w)) := by
  obtain ⟨s,hs⟩ := Module.Projective.exists_dual_eq_one F (sub_ne_zero.mpr hne)
  rw [map_sub] at hs
  rintro ⟨a,b⟩
  let f := (a-b) • s + (b-(a-b)*s w) • l
  refine ⟨QuadraticMap.linMulLin l f, ?_⟩
  apply Prod.ext <;> simp [QuadraticMap.linMulLin_apply, f, hv, hw]
  · linear_combination (a-b)*hs

open scoped BigOperators in
theorem averaged_factorial_moment {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (H : Ω → ℕ) {M m : ℕ} (hM : 0 < M) (hm : m ≤ M) (hH : ∀ w, H w ≤ M)
    (u : ℝ) (hu : |u| ≤ 1)
    (hmean : (𝔼 w, (H w : ℝ) / M) = u)
    (hvar : (𝔼 w, ((H w : ℝ) / M - u) ^ 2) ≤ 1 / (4 * M)) :
    |(𝔼 w, ((H w).descFactorial m : ℝ)/(M.descFactorial m)) - u^m| ≤
      5/(4*M)*(m.choose 2) := by
  let X (w : Ω) := (H w : ℝ)/M
  let Y (w : Ω) := ((H w).descFactorial m : ℝ)/(M.descFactorial m)
  let c := (m : ℝ)*u^(m-1)
  let b := (m.choose 2 : ℝ)
  have hpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hx w : |X w| ≤ 1 := by
    dsimp [X]; rw [abs_of_nonneg (by positivity), div_le_one hpos]; exact_mod_cast hH w
  have hr := (abs_expect_le univ (fun w ↦ X w^m-u^m-c*(X w-u))).trans
    (expect_le_expect (s := univ) (fun w _ ↦ power_taylor (hx w) hu m))
  simp only [expect_sub_distrib, ← mul_expect, expect_const univ_nonempty] at hr
  change (𝔼 w, X w) = u at hmean
  rw [hmean, sub_self, mul_zero, sub_zero] at hr
  have hs := (abs_expect_le univ (fun w ↦ Y w-X w^m)).trans
    (expect_le univ_nonempty (fun w _ ↦ sampling (hH w) hm hM))
  rw [expect_sub_distrib] at hs
  change |(𝔼 w, Y w)-u^m| ≤ _
  calc
    _ ≤ |(𝔼 w, Y w)-(𝔼 w, X w^m)| + |(𝔼 w, X w^m)-u^m| := abs_sub_le _ _ _
    _ ≤ b/M + b*(1/(4*M)) := add_le_add hs (hr.trans (by dsimp [b,X] at *; gcongr))
    _ = _ := by dsimp [b]; ring_nf

/-- The tuple identity in probability normalization, valid for any j,
including more than two independent quadrics. -/
theorem tuple_average {α Ω : Type*} [Fintype α] [Fintype Ω]
    (hit : Ω → α → Prop) [DecidableRel hit] (m j : ℕ) :
    (𝔼 T : Fin m ↪ α, (((univ.filter (fun w : Ω ↦ ∀ i, hit w (T i))).card : ℝ) /
       Fintype.card Ω)^j) =
    𝔼 w : Fin j → Ω, ((univ.filter (fun a : α ↦ ∀ l, hit (w l) a)).card.descFactorial m : ℝ) /
       (Fintype.card α).descFactorial m := by
  classical
  simp only [Fintype.expect_eq_sum_div_card, div_pow, ← sum_div, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_embedding_eq, Nat.cast_pow]
  have raw := congrArg (Nat.cast (R := ℝ)) (tuple_incidence hit m j)
  push_cast at raw
  rw [raw]; ring

theorem bernoulli_variance {α Ω : Type*} [Fintype α] [Fintype Ω] [Nonempty Ω]
    (Y : α → Ω → ℝ) (u : ℝ) (ind : ∀ i w, Y i w = 0 ∨ Y i w = 1)
    (marg : ∀ i, (𝔼 w, Y i w) = u)
    (pairs : ∀ i j, i ≠ j → (𝔼 w, Y i w * Y j w) = u ^ 2) :
    (𝔼 w, (∑ i, (Y i w-u))^2) = Fintype.card α * u * (1-u) := by
  classical
  have cov (i j : α) : (𝔼 w, (Y i w-u)*(Y j w-u)) =
      if i = j then u*(1-u) else 0 := by
    have decomp (w : Ω) : (Y i w-u)*(Y j w-u) = Y i w*Y j w - Y i w*u - u*Y j w + u^2 := by ring
    simp only [decomp, expect_add_distrib, expect_sub_distrib, ← expect_mul, ← mul_expect,
      expect_const univ_nonempty, marg]
    split_ifs with hij
    · subst j
      have idm (w : Ω) : Y i w * Y i w = Y i w := by rcases ind i w with h|h <;> simp [h]
      simp only [idm,marg]; ring
    · rw [pairs i j hij]; ring
  simp only [sq, sum_mul, mul_sum, expect_sum_comm, cov]
  simp [mul_assoc]

theorem relative_power_error (k : ℕ) (δ : ℝ) :
    |(1+δ)^k-1-k*δ| ≤ (k:ℝ)^2 * δ^2 * Real.exp (k*|δ|) := by
  let B := 1+|δ|
  have hB : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg δ]
  have hB' : |1+δ| ≤ B := by simpa [B] using abs_add_le (1:ℝ) δ
  suffices h : |(1+δ)^k-1-k*δ| ≤ (k:ℝ)^2 * δ^2 * B^k by
    apply h.trans; gcongr
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith : 0 ≤ B)
      (by dsimp [B]; linarith [Real.add_one_le_exp |δ|]) _
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ B^(k+1) := one_le_pow₀ hB
    have hrem : (1+δ)^(k+1)-1-((k+1 : ℕ):ℝ)*δ =
        (1+δ)*((1+δ)^k-1-k*δ) + k*δ^2 := by push_cast; ring
    rw [hrem]
    calc
      _ ≤ |1+δ| * |(1+δ)^k-1-k*δ| + k*δ^2 := by
        exact (abs_add_le _ _).trans_eq (congrArg₂ (· + ·) (abs_mul _ _)
          (abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)*δ^2)))
      _ ≤ B*((k:ℝ)^2*δ^2*B^k) + (k*δ^2)*B^(k+1) :=
        add_le_add (mul_le_mul hB' ih (abs_nonneg _) (by linarith))
          (le_mul_of_one_le_right (by positivity) hpow)
      _ ≤ _ := by
        push_cast
        have hp : 0 ≤ (k+1:ℝ)*δ^2*B^(k+1) := by positivity [hB.trans' zero_le_one]
        simp only [pow_succ B k] at hp ⊢
        nlinarith only [hp]

/-- From the first two relative moments and a uniform pointwise bound to
the powered average. All constants are explicit. -/
theorem averaged_power_error {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (δ : Ω → ℝ) (k : ℕ) (A B L : ℝ) (first : |𝔼 w, δ w| ≤ A)
    (second : (𝔼 w, (δ w) ^ 2) ≤ B) (uniform : ∀ w, (k : ℝ) * |δ w| ≤ L) :
    |(𝔼 w, (1+δ w)^k)-1| ≤ k*A + (k:ℝ)^2*Real.exp L*B := by
  have hel (w : Ω) := (relative_power_error k (δ w)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (uniform w)) (by positivity))
  have h := (abs_expect_le univ _).trans (expect_le_expect (s := univ) (fun w _ ↦ hel w))
  simp_rw [mul_right_comm ((k:ℝ)^2) _ (Real.exp L)] at h
  simp only [expect_sub_distrib, ← mul_expect, expect_const univ_nonempty] at h
  have h' := abs_add_le ((𝔼 w, (1+δ w)^k)-1-k*(𝔼 w, δ w)) (k*(𝔼 w, δ w))
  simp only [sub_add_cancel, abs_mul, abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)] at h'
  linarith [mul_le_mul_of_nonneg_left first (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left second (show 0 ≤ (k:ℝ)^2*Real.exp L by positivity)]

open Projectivization in
noncomputable def puncturedLine {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [DecidableEq F] [DecidableEq V] (x : V) (v : Projectivization
        F V) :
    Finset V := univ.image fun t : Fˣ ↦ x + t.val • v.rep

theorem punctured_disjoint {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [DecidableEq F] [DecidableEq V] (x : V) :
    Pairwise (fun v w : Projectivization F V ↦
        Disjoint (puncturedLine x v) (puncturedLine x w)) := by
  intro v w h
  apply disjoint_left.mpr
  rintro z hz hw
  obtain ⟨s,_,rfl⟩ := mem_image.mp hz
  obtain ⟨t,_,he⟩ := mem_image.mp hw
  apply h
  rw [← v.mk_rep, ← w.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨(s.val)⁻¹*t.val, ?_⟩
  have eq := congrArg (fun a : V ↦ (s.val)⁻¹ • a) (add_left_cancel he)
  simpa [mul_smul, s.ne_zero] using eq

theorem affine_repair {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} [NeZero d] (N₀ : Finset (Fin d → F))
    [Fintype (Projectivization F (Fin d → F))] :
    ∃ N : Finset (Fin d → F), N₀ ⊆ N ∧ IsNikodym d (N : Set (Fin d → F)) ∧
      (N \ N₀).card * Fintype.card (Projectivization F (Fin d → F)) ≤
      (univ.filter (fun x ↦ ∀ i : Projectivization F (Fin d → F), ¬ puncturedLine x i ⊆ N₀)).card *
        (univ \ N₀).card := by
  classical
  obtain ⟨N, hsub, hlines, hcost⟩ := repair (puncturedLine (F := F)) (punctured_disjoint (F :=
      F)) N₀
  refine ⟨N,hsub,?_,hcost⟩
  intro x
  obtain ⟨i,hi⟩ := hlines x
  exact ⟨i.rep,i.rep_ne_zero,fun t ht ↦ hi (mem_image.mpr
    ⟨Units.mk0 t ht, mem_univ _, rfl⟩)⟩

/-- Averages of the genuine nonsquare indicators along a common shift.
The correction at each zero argument is counted only on its exceptional
translate. -/
theorem nonsquare_shift {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : SplitCharacterEstimate F) (odd : Odd (Fintype.card F)) (S : Finset F) :
    |((univ.filter (fun c : F ↦ ∀ a ∈ S, quadraticChar F (c+a) = -1)).card : ℝ) -
      (Fintype.card F : ℝ)/2^S.card| ≤
        S.card + (128 * S.card) * Real.sqrt (Fintype.card F) := by
  classical
  let χ (c a : F) : ℝ := quadraticChar F (c+a)
  let smooth (c : F) := ∏ a ∈ S, ((1-χ c a)/2)
  let hard (c : F) : ℝ := if ∀ a ∈ S, quadraticChar F (c+a) = -1 then 1 else 0
  have hs (c : F) : smooth c = (∏ a ∈ S, (1-χ c a))/2^S.card := by
    simp [smooth,prod_div_distrib]
  have hpos : (0:ℝ) < 2^S.card := by positivity
  have herr : |(∑ c, smooth c) - (Fintype.card F : ℝ)/2^S.card| ≤
      (128 * S.card)*Real.sqrt (Fintype.card F) := by
    simp_rw [hs, ← sum_div, ← sub_div, abs_div, abs_of_pos hpos]
    apply (div_le_iff₀ hpos).mpr
    simpa [χ, mul_comm, mul_assoc, mul_left_comm] using shift_character_product W odd S
  have point (c : F) : |hard c-smooth c| ≤ if -c ∈ S then 1 else 0 := by
    have values (a : F) (ha : c+a ≠ 0) : (1-χ c a)/2 =
        (if quadraticChar F (c+a) = -1 then (1:ℝ) else 0) := by
      dsimp only [χ]; rcases quadraticChar_dichotomy ha with h|h <;> rw [h] <;> norm_num
    by_cases hc : -c ∈ S
    · rw [ite_eq_left hc]
      have range' (a : F) : 0 ≤ (1-χ c a)/2 ∧ (1-χ c a)/2 ≤ 1 := by
        by_cases ha : c+a = 0
        · norm_num [χ,ha]
        · rw [values a ha]; split <;> norm_num
      have h₀ : 0 ≤ smooth c := prod_nonneg (fun i _ ↦ (range' i).1)
      have h₁ : smooth c ≤ 1 := prod_le_one₀ (fun i _ ↦ (range' i).1) (fun i _ ↦ (range' i).2)
      dsimp [hard]; split <;> rw [abs_le] <;> constructor <;> linarith
    · rw [ite_eq_right hc]
      have val (a : F) (ha : a ∈ S) := values a (by
        intro hz; apply hc; convert ha using 1; linear_combination -hz)
      have he : smooth c = hard c := by
        dsimp [smooth,hard]
        rw [prod_congr rfl val]
        split_ifs with h
        · exact prod_eq_one (fun i hi ↦ ite_eq_left (h i hi))
        · push Not at h; obtain ⟨i,hi,hv⟩ := h
          exact prod_eq_zero hi (ite_eq_right hv)
      simp [he]
  have bad := (abs_sum_le_sum_abs (fun c ↦ hard c - smooth c) univ).trans (sum_le_sum (fun c _ ↦
      point c))
  have cardinal : (univ.filter (fun c : F ↦ -c ∈ S)).card = S.card := by
    apply card_bij' (fun a _ ↦ -a) (fun a _ ↦ -a) <;> simp +contextual
  simp only [sum_boole, cardinal, sum_sub_distrib] at bad
  have idh : (∑ c, hard c) = _ := sum_boole _ _
  rw [← idh]
  linarith [abs_sub_le (∑ c, hard c) (∑ c, smooth c) ((Fintype.card F : ℝ)/2^S.card)]

/-- The bad quadrics for a pair of different normalized representatives
have exactly one q-th of the total mass. -/
theorem collision_fibre {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype (QuadraticForm F V)]
    {v w : V} (h : v ≠ w) (l : Module.Dual F V) (hv : l v = 1) (hw : l w = 1) :
    (univ.filter (fun Q : QuadraticForm F V ↦ Q v = Q w)).card * Fintype.card F =
      Fintype.card (QuadraticForm F V) := by
  let f : QuadraticForm F V →+ F := QuadraticMap.evalAddMonoidHom v -
      QuadraticMap.evalAddMonoidHom w
  have hs : Function.Surjective f := by
    intro t
    obtain ⟨Q,hQ⟩ := normalized_quadrics_surject h l hv hw (t,0)
    have h₁ := congrArg Prod.fst hQ
    have h₂ := congrArg Prod.snd hQ
    change Q v = t at h₁
    change Q w = 0 at h₂
    exact ⟨Q, by change Q v-Q w = t; rw [h₁,h₂,sub_zero]⟩
  simpa [f, QuadraticMap.evalAddMonoidHom, sub_eq_zero] using fibre_count f hs 0

/-- Charge each collision to an unordered pair of directions. -/
theorem bad_quadric_count {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype (QuadraticForm F V)] [DecidableEq V]
    (I : Finset V) (l : Module.Dual F V) (hl : ∀ v ∈ I, l v = 1) :
    (univ.filter (fun Q : QuadraticForm F V ↦
      ∃ v ∈ I, ∃ w ∈ I, v ≠ w ∧ Q v = Q w)).card * Fintype.card F ≤
      I.card.choose 2 * Fintype.card (QuadraticForm F V) := by
  classical
  let P := I.powersetCard 2
  let B (s : Finset V) := univ.filter (fun Q : QuadraticForm F V ↦
    ∀ v ∈ s, ∀ w ∈ s, Q v = Q w)
  have cost (s : Finset V) (hs : s ∈ P) :
      (B s).card * Fintype.card F = Fintype.card (QuadraticForm F V) := by
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
    obtain ⟨v,w,hn,rfl⟩ := card_eq_two.mp hcard
    have eq : B {v,w} = univ.filter (fun Q : QuadraticForm F V ↦ Q v = Q w) := by
      ext Q; simp [B]; tauto
    rw [eq]
    exact collision_fibre hn l (hl v (hsub (by simp))) (hl w (hsub (by simp)))
  have hsub : univ.filter (fun Q : QuadraticForm F V ↦ ∃ v ∈ I, ∃ w ∈ I, v ≠ w ∧ Q v = Q w)
      ⊆ P.biUnion B := by
    intro Q hQ
    obtain ⟨v,hv,w,hw,hn,he⟩ := (mem_filter.mp hQ).2
    apply mem_biUnion.mpr
    have pairSub : {v, w} ⊆ I := by
      intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact hv
      · simpa only [mem_singleton.mp h] using hw
    refine ⟨{v, w}, mem_powersetCard.mpr ⟨pairSub, by simp [hn]⟩, ?_⟩
    simp [B,he]
  calc
    _ ≤ (∑ s ∈ P, (B s).card)*Fintype.card F :=
      Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = _ := by rw [sum_mul, sum_congr rfl cost]; simp [P]

/-- The single-quadric estimate for normalized representatives. The explicit
error works uniformly over finite fields of odd cardinality. -/
theorem single_quadric {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype (QuadraticForm F V)]
    (W : SplitCharacterEstimate F) (odd : Odd (Fintype.card F))
    (I : Finset V) (l : Module.Dual F V) (hl : ∀ v ∈ I, l v = 1) :
    |(𝔼 Q : QuadraticForm F V, if ∀ v ∈ I, quadraticChar F (Q v) = -1 then (1:ℝ) else 0)
      - 1 / 2 ^ I.card| ≤ (I.card + (128 * I.card) * Real.sqrt (Fintype.card F) + I.card.choose 2) /
          Fintype.card F := by
  classical
  let A := QuadraticForm F V
  let H (Q : A) : ℝ := if ∀ v ∈ I, quadraticChar F (Q v) = -1 then 1 else 0
  let shift (t : F) : A := t • QuadraticMap.linMulLin l l
  let N (Q : A) := 𝔼 t : F, H (Q + shift t)
  let bad (Q : A) := ∃ v ∈ I, ∃ w ∈ I, v ≠ w ∧ Q v = Q w
  let q : ℝ := Fintype.card F
  have hq : 0 < q := by dsimp [q]; positivity
  let C := ((I.card:ℝ) + (128 * I.card)*Real.sqrt q)/q
  let u := (1:ℝ)/2^I.card
  have hu : 0 ≤ u ∧ u ≤ 1 := ⟨by dsimp [u]; positivity,
      by dsimp [u]; apply (div_le_one (by positivity)).mpr; exact one_le_pow₀ (by norm_num)⟩
  have hm : (𝔼 Q : A, N Q) = 𝔼 Q : A, H Q := by
    dsimp [N]; rw [expect_comm]
    have ht (t : F) : (𝔼 Q : A, H (Q+shift t)) = 𝔼 Q : A, H Q :=
      Fintype.expect_equiv (Equiv.addRight (shift t)) _ _ (fun _ ↦ rfl)
    simp_rw [ht]; exact Fintype.expect_const _
  have pt (Q : A) : |N Q-u| ≤ C + (if bad Q then 1 else 0) := by
    by_cases hbad : bad Q
    · have h₀ : 0 ≤ N Q := expect_nonneg (fun t _ ↦ by dsimp [H]; split <;> norm_num)
      have h₁ : N Q ≤ 1 := expect_le univ_nonempty (fun t _ ↦ by dsimp [H]; split <;> norm_num)
      have hC : 0 ≤ C := by dsimp [C]; positivity
      rw [ite_eq_left hbad,abs_le]; constructor <;> linarith [hu.1,hu.2]
    · have inj : Set.InjOn Q I := by
        intro v hv w hw eq; by_contra hn; exact hbad ⟨v,hv,w,hw,hn,eq⟩
      have hshift (t : F) : H (Q+shift t) =
        if ∀ a ∈ I.image Q, quadraticChar F (t+a) = -1 then 1 else 0 := by
        dsimp only [H]; congr 1
        simp only [forall_mem_image]
        apply propext; apply forall_congr'; intro v; apply forall_congr'; intro hv
        change quadraticChar F (Q v + t*(l v*l v)) = -1 ↔ _
        rw [hl v hv,one_mul,mul_one,add_comm]
      have hb := nonsquare_shift W odd (I.image Q)
      rw [card_image_of_injOn inj] at hb
      rw [ite_eq_right hbad,add_zero]
      dsimp [N]; simp_rw [hshift]
      rw [Fintype.expect_eq_sum_div_card, sum_boole]
      dsimp [C,u,q]
      rw [show (1:ℝ)/2^I.card = ((Fintype.card F:ℝ)/2^I.card)/Fintype.card F by field_simp,
          ← sub_div,abs_div,abs_of_pos hq]
      exact div_le_div_of_nonneg_right hb hq.le
  have herr := (abs_expect_le univ _).trans (expect_le_expect (s := univ) (fun Q _ ↦ pt Q))
  simp only [expect_sub_distrib,expect_add_distrib,expect_const univ_nonempty,hm] at herr
  have hcount := bad_quadric_count I l hl
  have hbad : (𝔼 Q : A, if bad Q then (1:ℝ) else 0) ≤ (I.card.choose 2:ℝ)/q := by
    rw [Fintype.expect_eq_sum_div_card,sum_boole]
    apply (div_le_div_iff₀ (by positivity) hq).mpr
    dsimp only [q,A,bad]
    exact_mod_cast hcount
  change |(𝔼 Q : A, H Q)-u| ≤ _
  calc
    _ ≤ C + (I.card.choose 2:ℝ)/q := herr.trans (by linarith)
    _ = _ := by dsimp [C,q]; ring

/-- Uniform single-quadric bound on actual projective directions. Dividing
the numerator by q gives O_m(1/sqrt(q)), also for q no larger than m. -/
theorem projective_single_quadric {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Finite V] [Fintype (QuadraticForm F V)]
    (W : SplitCharacterEstimate F) (odd : Odd (Fintype.card F)) {m : ℕ}
    (v : Fin m ↪ Projectivization F V) :
    let q : ℝ := Fintype.card F
    |(𝔼 Q : QuadraticForm F V, if ∀ i, quadraticChar F (Q (v i).rep) = -1 then (1:ℝ) else 0) -
      ((q-1)/(2*q))^m| ≤ (2*m+(128*m)*Real.sqrt q+(m.choose 2 : ℝ))/q := by
  classical
  let q : ℝ := Fintype.card F
  let a := (q-1)/(2*q)
  let b := 𝔼 Q : QuadraticForm F V, if ∀ i, quadraticChar F (Q (v i).rep) = -1 then (1:ℝ) else 0
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq' : 0 < q := by linarith
  have ha₀ : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have ha₁ : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  change |b-a^m| ≤ _
  by_cases hm : m < Fintype.card F
  · obtain ⟨l,hl⟩ := avoiding_linear_form (fun i ↦ (v i).rep) (fun i ↦ (v i).rep_ne_zero) hm
    let r (i : Fin m) := (l (v i).rep)⁻¹ • (v i).rep
    have rne i : r i ≠ 0 := smul_ne_zero (inv_ne_zero (hl i)) (v i).rep_ne_zero
    have mk i : Projectivization.mk F (r i) (rne i) = v i := by
      conv_rhs => rw [← (v i).mk_rep]
      exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨_,rfl⟩
    have inj : Function.Injective r := by
      intro i j he
      apply v.injective
      rw [← mk i, ← mk j]
      congr 1
    let I := univ.image r
    have card : I.card = m := by simp [I,card_image_of_injective _ inj]
    have normed : ∀ z ∈ I, l z = 1 := by
      intro z hz; obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      simp [r,hl]
    have invariant (Q : QuadraticForm F V) (i : Fin m) :
        quadraticChar F (Q (r i)) = quadraticChar F (Q (v i).rep) := by
      rw [show r i = _ by rfl, Q.map_smul,smul_eq_mul,← sq,map_mul,
        quadraticChar_sq_one' (inv_ne_zero (hl i)),one_mul]
    have est := single_quadric W odd I l normed
    simp only [card] at est
    have hb : |b-1/2^m| ≤ ((m:ℝ)+(128*m)*Real.sqrt q+(m.choose 2:ℝ))/q := by
      simpa only [b,I,forall_mem_image,mem_univ,true_implies,invariant,q] using est
    have loss := power_lipschitz (x := (1:ℝ)/2) (y := a) (by norm_num)
      (by rw [abs_of_nonneg ha₀]; exact ha₁) m
    have eq : 1/2-a = 1/(2*q) := by dsimp [a]; field_simp; ring
    rw [one_div_pow, eq,abs_of_nonneg (by positivity : 0 ≤ 1/(2*q))] at loss
    have hbudget : ((m:ℝ)+(128*m)*Real.sqrt q+(m.choose 2:ℝ))/q + m*(1/(2*q)) ≤
        (2*m+(128*m)*Real.sqrt q+(m.choose 2:ℝ))/q := by field_simp; linarith
    exact (abs_sub_le b (1/2^m) (a^m)).trans ((add_le_add hb loss).trans hbudget)
  · have h₀ : 0 ≤ b := expect_nonneg (fun _ _ ↦ by split <;> norm_num)
    have h₁ : b ≤ 1 := expect_le univ_nonempty (fun _ _ ↦ by split <;> norm_num)
    have hdiff : |b-a^m| ≤ 1 := abs_le.mpr ⟨by linarith [pow_le_one₀ ha₀ ha₁ (n := m)],
      by linarith [pow_nonneg ha₀ m]⟩
    apply hdiff.trans
    apply (le_div_iff₀ hq').mpr
    have hle : q ≤ m := by dsimp [q]; exact_mod_cast Nat.le_of_not_gt hm
    linarith [show 0 ≤ (m:ℝ)*Real.sqrt q by positivity, Nat.cast_nonneg (α := ℝ) (m.choose 2)]

/-- A whole equality pattern, after averaging the injective labelling of
its blocks. Its main term is the independent Bernoulli main term, including
the exact cancellation whenever a block is a singleton. -/
theorem pattern_error {α Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (I : Finset α) (e : α → ℕ) (Y : α → Ω → ℝ) (ρ κ : ℝ)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hκ : 0 ≤ κ)
    (hY : ∀ i w, Y i w = 0 ∨ Y i w = 1) (he : ∀ i ∈ I, 1 ≤ e i)
    (corr : ∀ J ⊆ I, |(𝔼 w, ∏ i ∈ J, Y i w) - ρ ^ J.card| ≤ κ * ρ ^ J.card) :
    let A := fun i ↦ (1-ρ)^(e i)-(-ρ)^(e i)
    let B := fun i ↦ (-ρ)^(e i)
    |(𝔼 w, ∏ i ∈ I, (Y i w-ρ)^(e i)) - ∏ i ∈ I, (A i*ρ+B i)| ≤
        4^I.card*κ*ρ^I.card := by
  classical
  let A (i : α) := (1-ρ)^(e i)-(-ρ)^(e i)
  let B (i : α) := (-ρ)^(e i)
  let C (J : Finset α) := (∏ i ∈ J, A i)*(∏ i ∈ I \ J, B i)
  have expand (f : α → ℝ) : (∏ i ∈ I, (A i*f i + B i)) =
      ∑ J ∈ I.powerset, C J * ∏ i ∈ J, f i := by
    rw [prod_add]; apply sum_congr rfl; intro J _; rw [prod_mul_distrib]; dsimp [C]; ring
  have binary (w : Ω) (i : α) : (Y i w-ρ)^(e i) = A i*Y i w + B i :=
    indicator_power (hY i w) _ _
  have hA (i : α) : |A i| ≤ 2 := by
    dsimp [A]
    have h₁ := pow_le_one₀ (sub_nonneg.mpr hρ') (by linarith : 1-ρ ≤ 1) (n := e i)
    have h₂ := pow_le_one₀ hρ hρ' (n := e i)
    have h := abs_sub ((1-ρ)^(e i)) ((-ρ)^(e i))
    rw [abs_pow, abs_of_nonneg (sub_nonneg.mpr hρ'), abs_pow, abs_neg, abs_of_nonneg hρ] at h
    linarith
  have err (J : Finset α) (hj : J ∈ I.powerset) :
      |C J*((𝔼 w, ∏ i ∈ J, Y i w)-ρ^J.card)| ≤ 2^I.card * κ * ρ^I.card := by
    have sub := mem_powerset.mp hj
    have hprod : (∏ i ∈ J, |A i|) ≤ 2^I.card := calc
      _ ≤ ∏ _i ∈ J, (2:ℝ) := prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hA i)
      _ ≤ _ := by simp only [prod_const]; exact pow_le_pow_right₀ (by norm_num) (card_le_card sub)
    rw [abs_mul,show |C J| = (∏ i ∈ J, |A i|)*ρ^(∑ i ∈ I \ J, e i) by
      simp [C,abs_mul,abs_prod,B,abs_pow,abs_of_nonneg hρ,prod_pow_eq_pow_sum]]
    calc
      _ ≤ (2^I.card*ρ^(∑ i ∈ I \ J, e i))*(κ*ρ^J.card) := by
        apply mul_le_mul _ (corr J sub) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right hprod (pow_nonneg hρ _)
      _ = 2^I.card*κ*ρ^(J.card+∑ i ∈ I \ J, e i) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (retained_power sub e he hρ hρ') (by positivity)
  change |(𝔼 w, ∏ i ∈ I, (Y i w-ρ)^(e i))-∏ i ∈ I, (A i*ρ+B i)| ≤ _
  simp_rw [binary,expand,expect_sum_comm,← mul_expect,prod_const,← sum_sub_distrib,← mul_sub]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _J ∈ I.powerset, 2^I.card*κ*ρ^I.card := sum_le_sum err
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, ← mul_assoc, ← mul_pow]
      norm_num

/-- Mean and variance of the density of a random subset from its one- and
two-point inclusion probabilities. -/
theorem subset_density_moments {α Ω : Type*} [Fintype α] [Nonempty α] [Fintype Ω] [Nonempty Ω]
    (S : Ω → Finset α) [DecidableEq α] (u : ℝ)
    (one : ∀ i, (𝔼 w, if i ∈ S w then (1 : ℝ) else 0) = u)
    (two : ∀ i j, i ≠ j → (𝔼 w, (if i ∈ S w then (1 : ℝ) else 0) *
      (if j ∈ S w then (1 : ℝ) else 0)) = u ^ 2) :
    let M : ℝ := Fintype.card α
    (𝔼 w, ((S w).card:ℝ)/M) = u ∧
      (𝔼 w, (((S w).card:ℝ)/M - u)^2) ≤ 1/(4*M) := by
  let Y (i : α) (w : Ω) : ℝ := if i ∈ S w then 1 else 0
  let M : ℝ := Fintype.card α
  have hM : 0 < M := by dsimp [M]; positivity
  have count (w : Ω) : ∑ i, Y i w = (S w).card := by simp [Y]
  have var := bernoulli_variance Y u
    (fun i w ↦ by dsimp [Y]; split <;> simp) one two
  simp only [sum_sub_distrib,count,sum_const,card_univ,nsmul_eq_mul] at var
  have mean : (𝔼 w, ((S w).card : ℝ)) = M*u := by
    simp only [← count,expect_sum_comm,show ∀ i, (𝔼 w, Y i w) = u from one,
      sum_const,card_univ,nsmul_eq_mul,M]
  constructor
  · rw [← expect_div,mean,mul_div_cancel_left₀ _ hM.ne']
  · change (𝔼 w, (((S w).card:ℝ)/M-u)^2) ≤ 1/(4*M)
    have eqn (w : Ω) : (((S w).card:ℝ)/M-u)^2 = (((S w).card:ℝ)-M*u)^2/M^2 := by
      field_simp
    simp_rw [eqn, ← expect_div]
    rw [show (𝔼 w, (((S w).card:ℝ)-M*u)^2) = M*u*(1-u) from var]
    field_simp
    nlinarith [mul_nonneg hM.le (sq_nonneg (2*u-1))]

theorem nonsquare_density {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (odd : Odd (Fintype.card F)) :
    (𝔼 x : F, if quadraticChar F x = -1 then (1:ℝ) else 0) =
      ((Fintype.card F:ℝ)-1)/(2*Fintype.card F) := by
  have hchar : ringChar F ≠ 2 := by
    intro he
    have hz := FiniteField.even_card_of_char_two he
    obtain ⟨k,hk⟩ := odd
    omega
  have sumz : (∑ x : F, (quadraticChar F x : ℝ)) = 0 := by
    exact_mod_cast quadraticChar_sum_zero hchar
  have pt (x : F) : (if quadraticChar F x = -1 then (1:ℝ) else 0) =
      (1 - (quadraticChar F x : ℝ) - (if x=0 then 1 else 0))/2 := by
    by_cases hx : x = 0
    · subst x; norm_num
    · rcases quadraticChar_dichotomy hx with h|h <;> rw [h] <;> norm_num [hx]
  simp only [Fintype.expect_eq_sum_div_card,pt,← sum_div,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_one,sumz,sub_zero]
  simp; ring

/-- Equality patterns have a canonical set of labels: the quotient by
equality of entries. Ordered tuples of actual labels enter only via an
embedding of that quotient. -/
noncomputable def patternEquiv (ι α : Type*) :
    (Σ s : Setoid ι, Quotient s ↪ α) ≃ (ι → α) := by
  let assign (p : Σ s : Setoid ι, Quotient s ↪ α) (i : ι) :=
    p.2 (Quotient.mk p.1 i)
  apply Equiv.ofBijective assign
  constructor
  · rintro ⟨s,f⟩ ⟨t,g⟩ eq
    have he (i : ι) := congrFun eq i
    change ∀ i, f (Quotient.mk s i) = g (Quotient.mk t i) at he
    have hst : s = t := by
      ext i j
      rw [← @Quotient.eq _ s, ← @Quotient.eq _ t, ← f.injective.eq_iff, ← g.injective.eq_iff]
      rw [he i,he j]
    subst t
    congr 1
    ext q
    exact Quotient.inductionOn q he
  · intro f
    let s := Setoid.ker f
    let g : Quotient s → α := Quotient.lift f (fun _ _ h ↦ h)
    have hg : Function.Injective g := by
      intro x y
      induction x using Quotient.inductionOn with | _ i =>
        induction y using Quotient.inductionOn with | _ j =>
          exact fun h ↦ Quotient.sound h
    exact ⟨⟨s, g, hg⟩,rfl⟩

/-- Distribution of a j-fold independent hit. Counting functions into the
subtype makes independence exact for every j. -/
theorem iid_hits {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] (j : ℕ) :
    (𝔼 w : Fin j → Ω, if ∀ i, P (w i) then (1:ℝ) else 0) =
    (𝔼 u : Ω, if P u then (1:ℝ) else 0)^j := by
  classical
  let e : {w : Fin j → Ω // ∀ i, P (w i)} ≃ (Fin j → {u : Ω // P u}) :=
    { toFun := fun w i ↦ ⟨w.val i,w.property i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).val, fun i ↦ (f i).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have cnt := Fintype.card_congr e
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype] at cnt
  simp only [Fintype.expect_eq_sum_div_card,sum_boole,Fintype.card_fun,Fintype.card_fin,
    cnt,Nat.cast_pow,div_pow]

/-- Lemma 3 with a general random set: first- and second-order independence
of the individual trials is sufficient. -/
theorem averaged_joint_hits {α Ω : Type*} [Fintype α] [Nonempty α]
    [Fintype Ω] [Nonempty Ω] (hit : Ω → α → Prop) [DecidableRel hit]
    (m j : ℕ) (hm : m ≤ Fintype.card α) (a : ℝ) (ha : |a| ≤ 1)
    (single : ∀ i, (𝔼 w, if hit w i then (1 : ℝ) else 0) = a)
    (pair : ∀ i k, i ≠ k → (𝔼 w, if hit w i ∧ hit w k then (1 : ℝ) else 0) = a ^ 2) :
    |(𝔼 T : Fin m ↪ α, (((univ.filter (fun w : Ω ↦ ∀ i, hit w (T i))).card : ℝ) /
      Fintype.card Ω)^j) - (a^j)^m| ≤ 5/(4*Fintype.card α)*(m.choose 2) := by
  classical
  let S (w : Fin j → Ω) := univ.filter (fun x : α ↦ ∀ l, hit (w l) x)
  have h₁ (i : α) : (𝔼 w, if i ∈ S w then (1:ℝ) else 0) = a^j := by
    simpa [S,single] using iid_hits (fun w ↦ hit w i) j
  have h₂ (i k : α) (hne : i ≠ k) : (𝔼 w, (if i ∈ S w then (1:ℝ) else 0) *
      (if k ∈ S w then (1:ℝ) else 0)) = (a^j)^2 := by
    have eqn (w : Fin j → Ω) : (if i ∈ S w then (1:ℝ) else 0) * (if k ∈ S w then 1 else 0) =
        if ∀ l, hit (w l) i ∧ hit (w l) k then 1 else 0 := by
      simp only [S,mem_filter,mem_univ,true_and,forall_and]; split_ifs <;> simp_all
    simp_rw [eqn]; rw [iid_hits (fun w ↦ hit w i ∧ hit w k) j, pair i k hne, ← pow_mul,
        ← pow_mul, Nat.mul_comm]
  have moments := subset_density_moments S (a^j) h₁ h₂
  rw [tuple_average]
  exact averaged_factorial_moment (fun w ↦ (S w).card) Fintype.card_pos hm
    (fun _ ↦ card_le_univ _) _ (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha)
    moments.1 moments.2

/-- A surjective additive map transports the uniform hit probability exactly. -/
theorem transported_hit {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
     (f : A →+ B) (hf : Function.Surjective f) (P : B → Prop) [DecidablePred P] :
    (𝔼 x : A, if P (f x) then (1:ℝ) else 0) = 𝔼 y : B, if P y then (1:ℝ) else 0 := by
  classical
  let S := univ.filter P
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset A) S f
  have c : (univ.filter (fun x : A ↦ P (f x))).card * Fintype.card B = S.card * Fintype.card A := by
    simp only [S,mem_filter,mem_univ,true_and] at h
    rw [← h,sum_mul]
    simp [fibre_count f hf,S]
  simp only [Fintype.expect_eq_sum_div_card,sum_boole]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact_mod_cast c

/-- Exact one- and two-direction marginal probabilities for homogeneous quadrics. -/
theorem projective_marginals {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype (QuadraticForm F V)] (odd : Odd (Fintype.card F)) :
    let a := ((Fintype.card F:ℝ)-1)/(2*Fintype.card F)
    (∀ v : Projectivization F V, (𝔼 Q : QuadraticForm F V,
       if quadraticChar F (Q v.rep) = -1 then (1:ℝ) else 0) = a) ∧
    (∀ v w : Projectivization F V, v ≠ w → (𝔼 Q : QuadraticForm F V,
       if quadraticChar F (Q v.rep) = -1 ∧ quadraticChar F (Q w.rep) = -1
       then (1:ℝ) else 0) = a^2) := by
  classical
  let P (x : F) := quadraticChar F x = -1
  let a := ((Fintype.card F:ℝ)-1)/(2*Fintype.card F)
  have hit := nonsquare_density (F := F) odd
  constructor
  · intro v
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F v.rep_ne_zero
    let f : QuadraticForm F V →+ F := QuadraticMap.evalAddMonoidHom v.rep
    have onto : Function.Surjective f := by
      intro x
      refine ⟨x • QuadraticMap.linMulLin l l, ?_⟩
      change x * (l v.rep * l v.rep) = x
      rw [hl, one_mul, mul_one]
    exact (transported_hit f onto P).trans hit
  · intro v w h
    have li := Projectivization.linearIndependent_pair_iff_ne.mpr h
    obtain ⟨l,hl⟩ := Module.exists_dual_forall_apply_eq_one (li.linearIndepOn Set.univ)
    have hv : l v.rep = 1 := hl 0 (Set.mem_univ _)
    have hw : l w.rep = 1 := hl 1 (Set.mem_univ _)
    have hn : v.rep ≠ w.rep := by
      intro eq; apply h; rw [← v.mk_rep, ← w.mk_rep]; congr 1
    let f : QuadraticForm F V →+ F × F := (QuadraticMap.evalAddMonoidHom v.rep).prod
      (QuadraticMap.evalAddMonoidHom w.rep)
    have tr := transported_hit f (normalized_quadrics_surject hn l hv hw) (fun xy ↦ P xy.1 ∧ P xy.2)
    refine tr.trans ?_
    rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_prod]
    have prodcard : (univ.filter (fun xy : F × F ↦ P xy.1 ∧ P xy.2)).card =
        (univ.filter P).card * (univ.filter P).card := by
      rw [← card_product]; congr 1; ext xy; simp
    rw [prodcard]
    change _ = a^2
    change (𝔼 x : F, if P x then (1:ℝ) else 0) = a at hit
    rw [Fintype.expect_eq_sum_div_card,sum_boole] at hit
    rw [← hit]; push_cast; ring

/-- Averaging any fixed number of independent quadrics on ordered distinct
directions. The constant in the bound is independent of the field and j. -/
theorem projective_joint_hits {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype (QuadraticForm F V)]
    [Fintype (Projectivization F V)] [Nonempty (Projectivization F V)]
     (odd : Odd (Fintype.card F))
    (m j : ℕ) (hm : m ≤ Fintype.card (Projectivization F V)) :
    let q : ℝ := Fintype.card F
    |(𝔼 T : Fin m ↪ Projectivization F V, (((univ.filter (fun Q : QuadraticForm F V ↦
      ∀ i, quadraticChar F (Q (T i).rep) = -1)).card : ℝ)/Fintype.card (QuadraticForm F V))^j) -
      (((q-1)/(2*q))^j)^m| ≤ 5/(4*Fintype.card (Projectivization F V))*(m.choose 2) := by
  classical
  have hq : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  let h := projective_marginals (F := F) (V := V) odd
  apply averaged_joint_hits _ m j hm _ _ h.1 h.2
  rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
  apply (div_le_one (by positivity)).mpr
  linarith

/-- Relative k-th moment from two absolute averaged moments and one
pointwise bound. The second moment includes the centering cost 2uE. -/
theorem two_moment_amplification {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (b : Ω → ℝ) (k : ℕ) (u E L : ℝ) (hu : 0 < u)
    (first : |(𝔼 w, b w) - u| ≤ E) (second : |(𝔼 w, (b w) ^ 2) - u ^ 2| ≤ E)
    (uniform : ∀ w, k * |b w - u| ≤ L * u) :
    |(𝔼 w, (b w)^k)/u^k-1| ≤ k*(E/u) + (k:ℝ)^2*Real.exp L*((1+2*u)*E/u^2) := by
  let δ (w : Ω) := (b w-u)/u
  have h₁ : |𝔼 w, δ w| ≤ E/u := by
    simp only [δ, div_eq_mul_inv, ← expect_mul, expect_sub_distrib, expect_const univ_nonempty,
      abs_mul, abs_inv, abs_of_pos hu]; gcongr
  have h₂ : (𝔼 w, (δ w)^2) ≤ (1+2*u)*E/u^2 := by
    have eq (w : Ω) : (δ w)^2 = ((b w)^2 - (2*u)*b w + u^2)*(u^2)⁻¹ := by
      dsimp [δ]; field_simp; ring
    simp_rw [eq]
    rw [← expect_mul, expect_add_distrib, expect_sub_distrib, ← mul_expect,
      expect_const univ_nonempty, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [(abs_le.mp second).2, mul_nonneg hu.le (show 0 ≤ (𝔼 w,
        b w) - u + E by linarith [(abs_le.mp first).1])]
  have h₃ (w : Ω) : k*|δ w| ≤ L := by
    rw [show δ w = (b w-u)/u by rfl,abs_div, abs_of_pos hu, ← mul_div_assoc]
    exact (div_le_iff₀ hu).mpr (uniform w)
  have h := averaged_power_error δ k _ _ _ h₁ h₂ h₃
  have eq (w : Ω) : (1+δ w)^k = (b w)^k*(u^k)⁻¹ := by
    rw [show 1+δ w = b w/u by dsimp [δ]; field_simp; ring, div_pow, div_eq_mul_inv]
  simp_rw [eq] at h
  rwa [← expect_mul, ← div_eq_mul_inv] at h

/-- Effective form of the tuple-averaged correlations for the actual quadric
experiment. For fixed m, k = O(log q), the exponential factor stays bounded. -/
theorem projective_power_bound {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Finite V] [Fintype (QuadraticForm F V)]
    [Fintype (Projectivization F V)] [Nonempty (Projectivization F V)]
     (W : SplitCharacterEstimate F) (odd : Odd (Fintype.card F))
    (m k : ℕ) (hm : m ≤ Fintype.card (Projectivization F V)) :
    let q : ℝ := Fintype.card F
    let u := ((q-1)/(2*q))^m
    let E := (5:ℝ)/(4*Fintype.card (Projectivization F V))*(m.choose 2)
    let L := k*((2*m+(128*m)*Real.sqrt q+(m.choose 2:ℝ))/q)/u
    let b (T : Fin m ↪ Projectivization F V) := 𝔼 Q : QuadraticForm F V,
      if ∀ i, quadraticChar F (Q (T i).rep) = -1 then (1:ℝ) else 0
    |(𝔼 T, (b T)^k)/u^k-1| ≤ k*(E/u) + (k:ℝ)^2*Real.exp L*((1+2*u)*E/u^2) := by
  classical
  let _ : Nonempty (Fin m ↪ Projectivization F V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  dsimp only
  have hu : 0 < (((Fintype.card F:ℝ)-1)/(2*Fintype.card F))^m := by
    have hq : (1:ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    positivity
  apply two_moment_amplification _ k _ _ _ hu
  · simpa only [Fintype.expect_eq_sum_div_card, sum_boole, pow_one] using
      projective_joint_hits (F := F) (V := V) odd m 1 hm
  · simpa only [Fintype.expect_eq_sum_div_card, sum_boole, ← pow_mul, Nat.mul_comm 2 m] using
      projective_joint_hits (F := F) (V := V) odd m 2 hm
  · intro T
    rw [div_mul_cancel₀ _ hu.ne']
    exact mul_le_mul_of_nonneg_left (projective_single_quadric W odd T) (Nat.cast_nonneg _)

/-- Independent Bernoulli restoration on a specified set of holes. Colour
every point uniformly and independently, and restore it if its colour is in G. -/
theorem restoration_failure {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]
    [DecidableEq V] [DecidableEq C] (S : Finset V) (G : Finset C) :
    (𝔼 w : V → C, if ∀ x ∈ S, w x ∉ G then (1:ℝ) else 0) =
      (1-(G.card:ℝ)/Fintype.card C)^S.card := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun v : V ↦ v ∈ S) (fun _ ↦ C)
  let P (w : S → C) : ℝ := if ∀ x, w x ∉ G then 1 else 0
  have tr := Fintype.expect_equiv e (fun w ↦ if ∀ x ∈ S, w x ∉ G then (1:ℝ) else 0)
    (fun w ↦ P w.1) (by intro w; simp [P,e, Equiv.piEquivPiSubtypeProd])
  rw [tr, ← univ_product_univ,expect_product]; simp only [expect_const univ_nonempty]
  let ix : Fin S.card ≃ S := Fintype.equivOfCardEq (by simp)
  let h : (Fin S.card → C) ≃ (S → C) := Equiv.arrowCongr ix (Equiv.refl _)
  have tt := Fintype.expect_equiv h (fun w ↦ if ∀ i, w i ∉ G then (1:ℝ) else 0) P
    (by
      intro w
      change (if ∀ i, w i ∉ G then (1:ℝ) else 0) = if ∀ x : S, w (ix.symm x) ∉ G then 1 else 0
      congr 1
      exact propext ⟨fun a x ↦ a _, fun a i ↦ by simpa using a (ix i)⟩)
  rw [← tt,iid_hits (fun x ↦ x ∉ G)]
  congr 1
  rw [Fintype.expect_eq_sum_div_card,sum_boole]
  have card : (univ.filter (fun x : C ↦ x ∉ G)).card = Fintype.card C-G.card := by
    rw [show univ.filter (fun x : C ↦ x ∉ G) = Gᶜ by ext; simp, card_compl]
  rw [card,Nat.cast_sub (card_le_univ _)]
  field_simp

/-- Markov's inequality around the actual mean, also when a common lower
cutoff is used for two different conditional distributions. -/
theorem small_count_probability {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (μ μ' : ℝ) (hμ : 0 < μ') (h : μ ≤ μ') (r : ℕ) :
    (𝔼 w, if X w < μ/2 then (1:ℝ) else 0) ≤
      (𝔼 w, (X w-μ')^(2*r))/(μ'/2)^(2*r) := by
  apply (le_div_iff₀ (pow_pos (by linarith) _)).mpr
  rw [expect_mul]
  apply expect_le_expect
  intro w _
  by_cases low : X w < μ/2
  · rw [ite_eq_left low,one_mul,← (even_two_mul r).pow_abs (X w-μ')]
    apply pow_le_pow_left₀ (by linarith)
    linarith [neg_le_abs (X w-μ')]
  · simp only [ite_eq_right low,zero_mul]; exact Even.pow_nonneg (even_two_mul r) _

/-- For any nonzero constant coefficient and fixed linear part, the
discriminant permutes the homogeneous quadratic parts. This gives exact
uniformity under conditioning, including at a prescribed linear part. -/
theorem discriminant_uniform {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype (QuadraticForm F V)] (hfour : (4 : F) ≠ 0) {c : F} (hc : c ≠ 0)
    (l : Module.Dual F V) (A : QuadraticForm F V → ℝ) :
    (𝔼 R, A (QuadraticMap.linMulLin l l - (4*c) • R)) = 𝔼 Q, A Q := by
  let e := ((LinearEquiv.smulOfNeZero F (QuadraticForm F V) (-(4*c))
    (neg_ne_zero.mpr (mul_ne_zero hfour hc))).toEquiv).trans
      (Equiv.addRight (QuadraticMap.linMulLin l l))
  exact Fintype.expect_equiv e _ _ (fun R ↦ by simp [e, sub_eq_add_neg, add_comm])

/-- If the constant vanishes, a punctured line either vanishes identically
or contains at most one root. -/
theorem unique_punctured_root {F : Type*} [Field F] (L R : F) (nonzero : L ≠ 0 ∨ R ≠ 0)
    (s t : F) (hs : s ≠ 0) (ht : t ≠ 0)
    (zeros : s * L + s ^ 2 * R = 0 ∧ t * L + t ^ 2 * R = 0) : s = t := by
  have h₁ : L + s * R = 0 := (mul_eq_zero.mp (show s * (L + s * R) =
      0 by linear_combination zeros.1)).resolve_left hs
  have h₂ : L + t * R = 0 := (mul_eq_zero.mp (show t * (L + t * R) =
      0 by linear_combination zeros.2)).resolve_left ht
  have hn : R ≠ 0 := by
    intro h
    simp only [h, mul_zero, add_zero] at h₁
    exact nonzero.elim (fun f ↦ f h₁) (fun f ↦ f h)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (s - t) * R =
      0 by linear_combination h₁ - h₂)).resolve_right hn)

/-- Forgetting any slots of a uniformly sampled injective tuple leaves a
uniform injective tuple. Average first over target permutations; transitivity
makes the inner average independent of the starting subtuple. -/
theorem restriction_average {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]
    [Nonempty (J ↪ V)] (i : I ↪ J) (f : (I ↪ V) → ℝ) :
    (𝔼 T : J ↪ V, f (i.trans T)) = 𝔼 U : I ↪ V, f U := by
  classical
  let T₀ := Classical.choice (inferInstance : Nonempty (J ↪ V))
  let U₀ := i.trans T₀
  let _ : Nonempty (I ↪ V) := ⟨U₀⟩
  let C := 𝔼 σ : Equiv.Perm V, f (U₀.trans σ.toEmbedding)
  have transitive (U : I ↪ V) : (𝔼 σ : Equiv.Perm V, f (U.trans σ.toEmbedding)) = C := by
    obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair U₀ U U₀.injective U.injective
    apply Fintype.expect_equiv (Equiv.mulRight τ) _ _
    intro σ; congr 1; ext x; exact congrArg σ (hτ x).symm
  have large (σ : Equiv.Perm V) :
      (𝔼 T : J ↪ V, f ((i.trans T).trans σ.toEmbedding)) = 𝔼 T : J ↪ V, f (i.trans T) :=
    Fintype.expect_equiv ((Equiv.refl J).embeddingCongr σ) _ _ (fun _ ↦ rfl)
  have small (σ : Equiv.Perm V) :
      (𝔼 U : I ↪ V, f (U.trans σ.toEmbedding)) = 𝔼 U : I ↪ V, f U :=
    Fintype.expect_equiv ((Equiv.refl I).embeddingCongr σ) _ _ (fun _ ↦ rfl)
  calc
    _ = 𝔼 σ : Equiv.Perm V, 𝔼 T : J ↪ V, f ((i.trans T).trans σ.toEmbedding) := by
      simp_rw [large]; simp
    _ = C := by rw [expect_comm]; simp_rw [transitive]; simp
    _ = 𝔼 U : I ↪ V, 𝔼 σ : Equiv.Perm V, f (U.trans σ.toEmbedding) := by simp_rw [transitive]; simp
    _ = _ := by rw [expect_comm]; simp_rw [small]; simp

/-- The uniform numerical correlation error of the projective experiment
in a tuple of length m. -/
noncomputable def quadricError (q M : ℝ) (m k : ℕ) : ℝ :=
  let u := ((q-1)/(2*q))^m
  let E := 5/(4*M)*(m.choose 2)
  let L := k*((2*m+(128*m)*Real.sqrt q+(m.choose 2:ℝ))/q)/u
  k*(E/u)+(k:ℝ)^2*Real.exp L*((1+2*u)*E/u^2)

/-- Joint correlation of the k-quadric hit indicators on uniformly sampled
injective labels of any finite type. -/
theorem actual_joint_correlation {F V I : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Finite V] [Fintype (QuadraticForm F V)]
    [Fintype (Projectivization F V)] [Nonempty (Projectivization F V)]
     [Fintype I] (W : SplitCharacterEstimate F) (odd : Odd (Fintype.card F))
    (k : ℕ) (hm : Fintype.card I ≤ Fintype.card (Projectivization F V)) :
    let q : ℝ := Fintype.card F
    let M : ℝ := Fintype.card (Projectivization F V)
    let ρ := ((q-1)/(2*q))^k
    let Y (w : Fin k → QuadraticForm F V) (v : Projectivization F V) :=
      if ∀ l, quadraticChar F ((w l) v.rep) = -1 then (1:ℝ) else 0
    |(𝔼 T : I ↪ Projectivization F V, 𝔼 w, ∏ i, Y w (T i))-ρ^(Fintype.card I)| ≤
      quadricError q M (Fintype.card I) k*ρ^(Fintype.card I) := by
  classical
  let n := Fintype.card I
  let b (T : Fin n ↪ Projectivization F V) := 𝔼 Q : QuadraticForm F V,
    if ∀ i, quadraticChar F (Q (T i).rep) = -1 then (1:ℝ) else 0
  let h := Fintype.equivFin I
  let e := h.embeddingCongr (Equiv.refl (Projectivization F V))
  let Y (w : Fin k → QuadraticForm F V) (v : Projectivization F V) :=
    if ∀ l, quadraticChar F ((w l) v.rep) = -1 then (1:ℝ) else 0
  have eq (T : I ↪ Projectivization F V) : (𝔼 w, ∏ i, Y w (T i)) = (b (e T))^k := by
    have pt (w : Fin k → QuadraticForm F V) : (∏ i, Y w (T i)) =
        if ∀ l i, quadraticChar F ((w l) ((e T) i).rep) = -1 then 1 else 0 := by
      split_ifs with all
      · apply prod_eq_one; intro i _
        apply ite_eq_left; intro l; simpa [e,h] using all l (h i)
      · push Not at all; obtain ⟨l,i,hi⟩ := all
        apply prod_eq_zero (mem_univ (h.symm i)); apply ite_eq_right
        exact fun z ↦ hi (z l)
    simp_rw [pt]
    exact iid_hits (fun Q : QuadraticForm F V ↦ ∀ i, quadraticChar F (Q ((e T) i).rep) = -1) k
  have tr := Fintype.expect_equiv e (fun T ↦ 𝔼 w, ∏ i, Y w (T i)) (fun T ↦ (b T)^k) eq
  let q : ℝ := Fintype.card F
  let a := (q-1)/(2*q)
  have ap : 0 < a := by
    have hq : (1:ℝ) < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card
    dsimp [a]; positivity
  have hb := projective_power_bound W odd n k hm
  change |(𝔼 T, (b T)^k)/(a^n)^k-1| ≤ quadricError q _ n k at hb
  change |(𝔼 T : I ↪ Projectivization F V, 𝔼 w, ∏ i, Y w (T i)) - (a ^ k) ^ n| ≤
      quadricError q _ n k * (a ^ k) ^ n
  rw [tr,← pow_mul,Nat.mul_comm k n,pow_mul]
  have hpos := pow_pos (pow_pos ap n) k
  rw [show (𝔼 T, (b T) ^ k) / (a ^ n) ^ k - 1 = ((𝔼 T,
      (b T) ^ k) - (a ^ n) ^ k) / (a ^ n) ^ k by field_simp, abs_div, abs_of_pos hpos] at hb
  exact (div_le_iff₀ hpos).mp hb

/-- Finite enumeration of equality patterns on the positions of a moment. -/
@[instance_reducible] noncomputable def partitionFintype (ι : Type*) [Fintype ι] : Fintype
    (Setoid ι) := by
  classical
  apply Fintype.ofInjective (fun s : Setoid ι ↦ s.r)
  intro s t h; apply Setoid.ext; intro i j; exact Iff.of_eq (congrFun (congrFun h i) j)

open scoped Classical in
/-- The full centered moment splits exactly by equality pattern. The
multiplicity in the product is the cardinality of the corresponding block,
and injective labellings occur once each. -/
theorem partition_moment {V Ω : Type*} [Fintype V] [Fintype Ω] (Y : Ω → V → ℝ) (ρ : ℝ) (n : ℕ) :
    let _ := partitionFintype (Fin n)
    (𝔼 w, (∑ v, (Y w v-ρ))^n) =
    ∑ s : Setoid (Fin n), ∑ T : Quotient s ↪ V, 𝔼 w, ∏ j : Quotient s,
      (Y w (T j)-ρ)^((univ.filter (fun i : Fin n ↦ Quotient.mk s i = j)).card) := by
  classical
  let _ := partitionFintype (Fin n)
  let f (w : Ω) (t : Fin n → V) := ∏ i, (Y w (t i)-ρ)
  have grouped (w : Ω) (s : Setoid (Fin n)) (T : Quotient s ↪ V) :
      f w (patternEquiv (Fin n) V ⟨s,T⟩) = ∏ j : Quotient s,
        (Y w (T j)-ρ)^((univ.filter (fun i : Fin n ↦ Quotient.mk s i = j)).card) := by
    change (∏ i, (Y w (T (Quotient.mk s i))-ρ)) = _
    simpa only [prod_const] using
      (prod_fiberwise' (κ := Quotient s) univ (Quotient.mk s) (fun j ↦ Y w (T j)-ρ)).symm
  have eqn (w : Ω) : (∑ v, (Y w v-ρ))^n = ∑ s : Setoid (Fin n),
      ∑ T : Quotient s ↪ V, ∏ j : Quotient s,
        (Y w (T j)-ρ)^((univ.filter (fun i : Fin n ↦ Quotient.mk s i = j)).card) := by
    rw [centered_expand]; change (∑ t, f w t) = _
    rw [← Equiv.sum_comp (patternEquiv (Fin n) V) (f w),Fintype.sum_sigma]
    simp_rw [grouped]
  simp_rw [eqn,expect_sum_comm]

/-- Quantitative expense of a whole partition, with the number of injective
labellings bounded by M^m. The singleton and no-singleton cases give
different powers of the mean. -/
theorem partition_cost {I Ω : Type*} [Fintype I] [Fintype Ω] [Nonempty Ω]
    (e : I → ℕ) (Y : I → Ω → ℝ) (r : ℕ) (ρ κ M : ℝ)
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hμ : 1 ≤ M * ρ)
    (hY : ∀ i w, Y i w = 0 ∨ Y i w = 1) (he : ∀ i, 1 ≤ e i) (total : ∑ i, e i = 2 * r)
    (corr : ∀ J : Finset I, |(𝔼 w, ∏ i ∈ J, Y i w)-ρ^J.card| ≤ κ*ρ^J.card) :
    M^(Fintype.card I)*|(𝔼 w, ∏ i, (Y i w-ρ)^(e i))| ≤
      3^(2*r)*(M*ρ)^r+4^(2*r)*κ*(M*ρ)^(2*r) := by
  classical
  let m := Fintype.card I
  let main := ∏ i, (((1-ρ)^(e i)-(-ρ)^(e i))*ρ+(-ρ)^(e i))
  have hp := pattern_error univ e Y ρ κ h₀ h₁ hκ hY (fun i _ ↦ he i) (fun J _ ↦ corr J)
  simp only [card_univ] at hp
  change |(𝔼 w, ∏ i, (Y i w-ρ)^e i)-main| ≤ 4^m*κ*ρ^m at hp
  have hm : m ≤ 2*r := by
    have h := sum_le_sum (s := univ) (f := fun _ : I ↦ 1) (fun i _ ↦ he i)
    simpa [total,m] using h
  have scaling (C : ℝ) : M^m*(C*ρ^m) = C*(M*ρ)^m := by rw [mul_pow]; ring
  have err : M^m*(4^m*κ*ρ^m) ≤ 4^(2*r)*κ*(M*ρ)^(2*r) := by
    rw [scaling _]
    gcongr; norm_num
  have baseline : M^m*|main| ≤ 3^(2*r)*(M*ρ)^r := by
    by_cases single : ∃ i, e i = 1
    · obtain ⟨i,hi⟩ := single
      have hz : main = 0 := singleton_cancellation univ e ρ ⟨i,mem_univ _,hi⟩
      rw [hz,abs_zero,mul_zero]; positivity
    · have hr := repeated_labels univ e r (fun i _ ↦ by
        have h := he i; have h' : e i ≠ 1 := fun hi ↦ single ⟨i,hi⟩; omega) total
      have small (i : I) : |((1-ρ)^(e i)-(-ρ)^(e i))*ρ+(-ρ)^(e i)| ≤ 3*ρ := by
        have h := abs_add_le (((1-ρ)^(e i)-(-ρ)^(e i))*ρ) ((-ρ)^(e i))
        have h' := abs_sub ((1-ρ)^(e i)) ((-ρ)^(e i))
        have a := pow_le_one₀ (sub_nonneg.mpr h₁) (by linarith : 1-ρ ≤ 1) (n := e i)
        have b := pow_le_pow_of_le_one h₀ h₁ (he i)
        rw [pow_one] at b
        simp only [abs_mul, abs_pow, abs_neg, abs_of_nonneg h₀,
            abs_of_nonneg (sub_nonneg.mpr h₁)] at h h'
        nlinarith [mul_le_mul_of_nonneg_right h' h₀,mul_nonneg h₀ (sub_nonneg.mpr h₁)]
      have bound : |main| ≤ (3*ρ)^m := by
        dsimp [main]; rw [abs_prod]; simpa using
          (prod_le_prod₀ (s := univ) (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ small i))
      apply (mul_le_mul_of_nonneg_left bound (pow_nonneg hM _)).trans
      rw [mul_pow,scaling _]
      have hmr : m ≤ r := by simpa [m] using hr
      gcongr; norm_num
  have h := abs_sub_le (𝔼 w, ∏ i, (Y i w-ρ)^e i) main 0
  simp only [sub_zero] at h
  change M^m*_ ≤ _
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (add_le_add hp (le_refl |main|))) (pow_nonneg hM m)]

open scoped Classical in
/-- Sum the centered-moment estimate over all equality patterns. Each
hypothesis about correlations concerns only a uniformly injectively labelled
subtuple; there is no assumption of independence at individual tuples. -/
theorem centered_moment_bound {V Ω : Type*} [Fintype V] [Fintype Ω] [Nonempty Ω]
    (Y : Ω → V → ℝ) (ρ κ : ℝ) (r : ℕ)
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hκ : 0 ≤ κ) (hμ : 1 ≤ (Fintype.card V : ℝ) * ρ)
    (hY : ∀ w i, Y w i = 0 ∨ Y w i = 1)
    (corr : ∀ (I : Type) [Fintype I], Fintype.card I ≤ 2 * r → Fintype.card I ≤ Fintype.card V →
      |(𝔼 T : I ↪ V, 𝔼 w, ∏ i, Y w (T i)) - ρ ^ (Fintype.card I)| ≤ κ * ρ ^ (Fintype.card I)) :
    let _ := partitionFintype (Fin (2*r))
    let μ := (Fintype.card V:ℝ)*ρ
    (𝔼 w, (∑ i, (Y w i-ρ))^(2*r)) ≤
      Fintype.card (Setoid (Fin (2*r)))*(3^(2*r)*μ^r+4^(2*r)*κ*μ^(2*r)) := by
  classical
  let _ := partitionFintype (Fin (2*r))
  let M := (Fintype.card V:ℝ)
  let μ := M*ρ
  let B := 3^(2*r)*μ^r+4^(2*r)*κ*μ^(2*r)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hB : 0 ≤ B := by dsimp [B,μ]; positivity
  rw [partition_moment]
  change (∑ s : Setoid (Fin (2*r)), _) ≤ _*B
  rw [← nsmul_eq_mul, ← card_univ (α := Setoid (Fin (2*r))), ← sum_const]
  apply sum_le_sum
  intro s _
  let I := Quotient s
  let e (j : I) := (univ.filter (fun i : Fin (2*r) ↦ Quotient.mk s i = j)).card
  have hm : Fintype.card I ≤ 2*r := by simpa [I] using Fintype.card_quotient_le s
  have total : ∑ i, e i = 2*r := by
    simpa [e] using sum_card_fiberwise_eq_card_filter (univ : Finset (Fin (2 * r))) univ
        (Quotient.mk s)
  have he (i : I) : 1 ≤ e i := by
    induction i using Quotient.inductionOn with | _ j =>
      exact card_pos.mpr ⟨j,by simp⟩
  by_cases non : Nonempty (I ↪ V)
  · let _ := non
    let JY (i : I) (p : (I ↪ V) × Ω) := Y p.2 (p.1 i)
    have cost := partition_cost e JY r ρ κ M h₀ h₁ hκ hM hμ
      (fun i w ↦ hY w.2 (w.1 i)) he total (by
        intro J
        have hc := corr J (by simpa using (card_le_univ J).trans hm) (by
          simpa using (card_le_univ J).trans (Fintype.card_le_of_embedding non.some))
        let inc : J ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
        let f (T : J ↪ V) := 𝔼 w, ∏ i, Y w (T i)
        rw [← univ_product_univ,expect_product]
        have eq (T : I ↪ V) : (𝔼 w, ∏ i ∈ J, JY i (T,w)) = f (inc.trans T) := by
          apply expect_congr rfl
          intro w _
          exact (prod_coe_sort J (fun i ↦ Y w (T i))).symm
        simp_rw [eq]; rw [restriction_average inc f]
        simpa [f] using hc)
    let Z (T : I ↪ V) := 𝔼 w, ∏ j, (Y w (T j)-ρ)^(e j)
    rw [← univ_product_univ,expect_product] at cost
    change M^Fintype.card I*|𝔼 T, Z T| ≤ B at cost
    change (∑ T, Z T) ≤ B
    rw [← Fintype.card_mul_expect]
    apply le_trans _ cost
    calc
      _ ≤ (Fintype.card (I ↪ V):ℝ)*|𝔼 T, Z T| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        dsimp [M]; rw [← Nat.cast_pow]; apply Nat.cast_le.mpr
        rw [Fintype.card_embedding_eq]; exact Nat.descFactorial_le_pow _ _
  · let _ : IsEmpty (I ↪ V) := not_nonempty_iff.mp non
    change (∑ T : I ↪ V, _) ≤ B
    simpa using hB

open scoped Classical in
/-- The complete higher moment of the k-quadric experiment, with an explicit
finite error in place of the O-constant of Proposition 4. -/
theorem quadric_centered_moment {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Finite V] [Fintype (QuadraticForm F V)]
    [Fintype (Projectivization F V)] [Nonempty (Projectivization F V)]
     (W : SplitCharacterEstimate F) (odd : Odd (Fintype.card F))
    (k r : ℕ) :
    let _ := partitionFintype (Fin (2*r))
    let q : ℝ := Fintype.card F
    let M : ℝ := Fintype.card (Projectivization F V)
    let ρ := ((q-1)/(2*q))^k
    let μ := M*ρ
    let κ := ∑ j ∈ range (2*r+1), quadricError q M j k
    let X (w : Fin k → QuadraticForm F V) : ℝ := (univ.filter (fun v : Projectivization F V ↦
      ∀ l, quadraticChar F ((w l) v.rep) = -1)).card
    1 ≤ μ → (𝔼 w, (X w-μ)^(2*r)) ≤
      Fintype.card (Setoid (Fin (2*r)))*(3^(2*r)*μ^r+4^(2*r)*κ*μ^(2*r)) := by
  classical
  intro _ q M ρ μ κ X hm
  let Y (w : Fin k → QuadraticForm F V) (v : Projectivization F V) : ℝ :=
    if ∀ l, quadraticChar F ((w l) v.rep) = -1 then 1 else 0
  have hq : 1 < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card
  have ap : 0 ≤ (q-1)/(2*q) := by positivity
  have ρp : 0 ≤ ρ := pow_nonneg ap k
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have ep (j : ℕ) : 0 ≤ quadricError q M j k := by dsimp [quadricError]; positivity
  have base := centered_moment_bound Y ρ κ r ρp
    (pow_le_one₀ (n := k) ap ((div_le_one (by positivity)).mpr (by linarith)))
    (sum_nonneg (fun j _ ↦ ep j)) hm (by intro w i; dsimp [Y]; split <;> simp)
    (by
      intro I _ hI hi
      have hc := actual_joint_correlation (I := I) (V := V) W odd k hi
      apply hc.trans
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ρp _)
      exact single_le_sum (f := fun j ↦ quadricError q M j k) (fun j _ ↦
          ep j) (mem_range.mpr (by omega)))
  have eq (w : Fin k → QuadraticForm F V) : (∑ v, (Y w v-ρ)) = X w-μ := by
    simp [Y,X,μ,M,sum_sub_distrib]
  simpa only [eq] using base

/-- A field-independent constant for the relative k-th moment in one
fixed tuple size. The logarithmic bound on k controls the exponential
Taylor remainder uniformly, also when the extension degree grows. -/
theorem error_uniform (m : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C > (0:ℝ), ∀ (q M : ℝ) (k : ℕ), 3 ≤ q → 0 < M → 1 ≤ k → k ≤ D*Real.log q →
      quadricError q M m k ≤ C*(k:ℝ)^2/M := by
  let v := ((1:ℝ)/3)^m
  let S : ℝ := m.choose 2
  let B := (130*m+S:ℝ)
  let C₁ := 2*D*B/v
  have hv : 0 < v := by dsimp [v]; positivity
  have hs : 0 ≤ S := by dsimp [S]; positivity
  have hb : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨1+(5*S/4)*(1/v+Real.exp C₁*3/v^2),by positivity,?_⟩
  intro q M k hq hM hk hkd
  let a := (q-1)/(2*q)
  let u := a^m
  have hp : 0 < q := by linarith
  have ha : 1/3 ≤ a := by dsimp [a]; apply (le_div_iff₀ (by positivity)).mpr; linarith
  have ha' : a ≤ 1 := by dsimp [a]; apply (div_le_one (by positivity)).mpr; linarith
  have vlow : v ≤ u := pow_le_pow_left₀ (by norm_num) ha _
  have up : 0 < u := hv.trans_le vlow
  have uhi : u ≤ 1 := pow_le_one₀ (by linarith : 0 ≤ a) ha'
  have sqrt₁ : 1 ≤ Real.sqrt q := (Real.one_le_sqrt).mpr (by linarith)
  have sqrtp : 0 < Real.sqrt q := by positivity
  have sqeq := Real.sq_sqrt hp.le
  have logbound : Real.log q ≤ 2*Real.sqrt q := by
    have h := Real.log_le_sub_one_of_pos sqrtp
    rw [Real.log_sqrt hp.le] at h; linarith
  have kbound : (k:ℝ) ≤ 2*D*Real.sqrt q := by linarith [mul_le_mul_of_nonneg_left logbound hD]
  have num : 2*m+(128*m)*Real.sqrt q+S ≤ B*Real.sqrt q := by
    dsimp [B]; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sub_nonneg.mpr sqrt₁),
      mul_nonneg hs (sub_nonneg.mpr sqrt₁)]
  have L : (k:ℝ)*((2*m+(128*m)*Real.sqrt q+S)/q)/u ≤ C₁ := by
    apply (div_le_iff₀ up).mpr
    calc
      _ = ((k:ℝ)*(2*m+(128*m)*Real.sqrt q+S))/q := by ring
      _ ≤ (2*D*Real.sqrt q*(B*Real.sqrt q))/q := by
        apply div_le_div_of_nonneg_right _ hp.le
        exact mul_le_mul kbound num (by positivity) (by positivity)
      _ = 2*D*B := by
        apply (div_eq_iff hp.ne').mpr
        calc
          _ = 2*D*B*((Real.sqrt q)^2) := by ring
          _ = _ := by rw [sqeq]
      _ ≤ C₁ * u := by
        dsimp [C₁]; rw [div_mul_eq_mul_div]; apply (le_div_iff₀ hv).mpr; nlinarith [mul_nonneg
            (mul_nonneg hD hb) (sub_nonneg.mpr vlow)]
  have kk : (k:ℝ) ≤ (k:ℝ)^2 := by
    have kh : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr kh)]
  let E := (5:ℝ)/(4*M)*S
  have ep : 0 ≤ E := by dsimp [E]; positivity
  change (k:ℝ)*(E/u)+(k:ℝ)^2*Real.exp _*((1+2*u)*E/u^2) ≤ _
  have l₁ : (k:ℝ)*(E/u) ≤ (k:ℝ)^2*(E/v) := by gcongr
  have l₂ : (k:ℝ)^2*Real.exp ((k:ℝ)*((2*m+(128*m)*Real.sqrt q+S)/q)/u)*((1+2*u)*E/u^2) ≤
      (k:ℝ)^2*Real.exp C₁*(3*E/v^2) := by
    gcongr
    linarith
  apply (add_le_add l₁ l₂).trans
  dsimp [E]
  field_simp
  nlinarith [sq_nonneg ((k:ℝ)*v)]

open scoped Classical in
/-- Proposition 4. The implied constant is selected before the field,
the number of quadrics and the space of directions. -/
theorem higher_central_moments (r : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C > (0:ℝ), ∀ (F V : Type*) [Field F] [Fintype F] [DecidableEq F]
      [AddCommGroup V] [Module F V] [Finite V] [Fintype (QuadraticForm F V)]
      [Fintype (Projectivization F V)] [Nonempty (Projectivization F V)]
      [DecidableEq (Projectivization F V)], SplitCharacterEstimate F → Odd (Fintype.card F) →
      ∀ k : ℕ, 1 ≤ k → k ≤ D*Real.log (Fintype.card F) →
      let q : ℝ := Fintype.card F
      let M : ℝ := Fintype.card (Projectivization F V)
      let μ := M*((q-1)/(2*q))^k
      let X (w : Fin k → QuadraticForm F V) : ℝ := (univ.filter (fun v : Projectivization F V ↦
        ∀ l, quadraticChar F ((w l) v.rep) = -1)).card
      1 ≤ μ → (𝔼 w, (X w-μ)^(2*r)) ≤ C*(μ^r+((k:ℝ)^2/M)*μ^(2*r)) := by
  classical
  choose K hK ck using fun j : ℕ ↦ error_uniform j D hD
  let _ := partitionFintype (Fin (2*r))
  let N : ℝ := Fintype.card (Setoid (Fin (2*r)))
  let L := ∑ j ∈ range (2*r+1), K j
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hL : 0 ≤ L := sum_nonneg (fun j _ ↦ (hK j).le)
  let C := 1+N*(3^(2*r)+4^(2*r)*L)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro F V _ _ _ _ _ _ _ _ _ _ W odd k hk hkd q M μ X hm
  have hq : (3:ℝ) ≤ q := by
    have two : 1 < Fintype.card F := Fintype.one_lt_card
    obtain ⟨j,hj⟩ := odd
    dsimp [q]; exact_mod_cast (show 3 ≤ Fintype.card F by omega)
  have hM : 0 < M := by dsimp [M]; positivity
  have κ : (∑ j ∈ range (2*r+1), quadricError q M j k) ≤ L*((k:ℝ)^2/M) := by
    dsimp [L]; rw [sum_mul]
    apply sum_le_sum; intro j _
    simpa [div_eq_mul_inv,mul_assoc] using ck j q M k hq hM hk hkd
  have full := quadric_centered_moment W odd k r (V := V) hm
  apply full.trans
  change N*(3^(2*r)*μ^r+4^(2*r)*(∑ j ∈ range (2*r+1), quadricError q M j k)*μ^(2*r)) ≤ _
  have hμ : 0 ≤ μ := by linarith
  calc
    _ ≤ N*(3^(2*r)*μ^r+4^(2*r)*(L*((k:ℝ)^2/M))*μ^(2*r)) := by gcongr
    _ = (N*3^(2*r))*μ^r+(N*4^(2*r)*L)*(((k:ℝ)^2/M)*μ^(2*r)) := by ring
    _ ≤ C*μ^r+C*(((k:ℝ)^2/M)*μ^(2*r)) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ (pow_nonneg hμ _)
        dsimp [C]; nlinarith [show 0 ≤ N*4^(2*r)*L by positivity]
      · apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [C]; nlinarith [show 0 ≤ N*3^(2*r) by positivity]
    _ = _ := by ring

/-- Coefficients of an affine quadratic; translation is triangular in the
constant, linear and homogeneous quadratic parts. -/
abbrev AffineQuad (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  F × Module.Dual F V × QuadraticForm F V

def affineValue {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : AffineQuad F V) (x : V) := P.1 + P.2.1 x + P.2.2 x

noncomputable def translateQuad {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (x : V) : Equiv.Perm (AffineQuad F V) where
  toFun P := (affineValue P x,P.2.1+P.2.2.polarBilin x,P.2.2)
  invFun P := (P.1-(P.2.1-P.2.2.polarBilin x) x-P.2.2 x,P.2.1-P.2.2.polarBilin x,P.2.2)
  left_inv P := by apply Prod.ext <;> simp [affineValue]; ring
  right_inv P := by apply Prod.ext <;> simp [affineValue]; ring

theorem translation_evaluation {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : AffineQuad F V) (x v : V) : affineValue (translateQuad x P) v = affineValue P (x+v) := by
  simp [affineValue,translateQuad,QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar]; abel

/-- Uniform affine quadratics interpolate a prescribed pair of values at two
distinct affine points. -/
theorem affine_pair_hits {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype (Module.Dual F V)] [Fintype (QuadraticForm F V)]
    {x y : V} (hne : x ≠ y) (hit : F × F → Prop) [DecidablePred hit] :
    (𝔼 P : AffineQuad F V, if hit (affineValue P x,affineValue P y) then (1:ℝ) else 0) =
      𝔼 u : F × F, if hit u then (1:ℝ) else 0 := by
  classical
  let ev (v : V) : AffineQuad F V →+ F :=
    { toFun := fun P ↦ affineValue P v
      map_zero' := by simp [affineValue]
      map_add' := by intro a b; simp [affineValue]; abel }
  let f := (ev x).prod (ev y)
  apply transported_hit f _ hit
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F (sub_ne_zero.mpr hne)
  rw [map_sub] at hl
  rintro ⟨a,b⟩
  refine ⟨(b-(a-b)*l y,(a-b) • l,0), ?_⟩
  apply Prod.ext <;> simp [f,ev,affineValue]
  linear_combination (a-b)*hl

/-- The loss in the leading coefficient absorbs both the Bernoulli repair
and the floor in k. The quantifiers on epsilon and the field-size threshold
are explicit. -/
theorem coefficient_threshold (c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/4 ∧ ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      (c-η)*Real.log q ≤ (1-ε)*(1-2*ε)*(⌊(1-ε)*c*Real.log q⌋₊:ℝ) := by
  let ε := min (1/8:ℝ) (η/(16*c))
  have ep : 0 < ε := lt_min (by norm_num) (div_pos hη (by positivity))
  have es : ε ≤ 1/8 := min_le_left _ _
  have loss : 16*c*ε ≤ η := by
    have := (le_div_iff₀ (by positivity : 0 < 16*c)).mp (min_le_right (1/8:ℝ) (η/(16*c)))
    linarith
  obtain ⟨q₀,hq₀⟩ := exists_nat_gt (Real.exp (2/η))
  refine ⟨ε,ep,by linarith,q₀,fun q hq ↦ ?_⟩
  have hq' := hq₀.trans_le (show (q₀:ℝ) ≤ q by exact_mod_cast hq)
  have hlog : 2/η < Real.log q := by
    rw [← Real.exp_lt_exp,Real.exp_log ((Real.exp_pos _).trans hq')]; exact hq'
  have lp : 0 < Real.log q := (by positivity : 0 < 2/η).trans hlog
  have reserve := (div_lt_iff₀ hη).mp hlog
  let f := (1-ε)*(1-2*ε)
  have fp : 0 ≤ f := mul_nonneg (by linarith) (by linarith)
  have f1 : f ≤ 1 := by dsimp [f]; nlinarith [mul_nonneg ep.le (show 0 ≤ 3-2*ε by linarith)]
  have al : c-η/2 ≤ f*(1-ε)*c := by
    dsimp [f]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ε) hc.le) (show 0 ≤ 5-2*ε by linarith)]
  have floor := Nat.lt_floor_add_one ((1-ε)*c*Real.log q)
  change _ ≤ f*_
  nlinarith [mul_le_mul_of_nonneg_right al lp.le,mul_le_mul_of_nonneg_left floor.le fp]

open scoped Classical in
/-- The final deterministic implication, stated for an actual subset of
affine space. It consumes exactly the hole lower bound and bad-centre upper
bound obtained from the random construction. -/
theorem nikodym_from_good_realization {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} [NeZero d] [Fintype (Projectivization F (Fin d → F))]
    (N₀ : Finset (Fin d → F)) (ε b : ℝ) (he : ε ≤ 1)
    (holes : b ≤ ((univ \ N₀).card : ℝ))
    (bad : ((univ.filter (fun x ↦ ∀ i : Projectivization F (Fin d → F),
        ¬ puncturedLine x i ⊆ N₀)).card : ℝ)
      ≤ ε*Fintype.card (Projectivization F (Fin d → F))) :
    ∃ N : Finset (Fin d → F), IsNikodym d (N : Set (Fin d → F)) ∧
      (N.card:ℝ) ≤ (Fintype.card F:ℝ)^d-(1-ε)*b := by
  obtain ⟨N,sub,hn,rep⟩ := affine_repair N₀
  refine ⟨N,hn,?_⟩
  let M := Fintype.card (Projectivization F (Fin d → F))
  have mp : (0:ℝ) < M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  have cost : ((N \ N₀).card:ℝ)*M ≤
      ((univ.filter (fun x ↦ ∀ i : Projectivization F (Fin d → F),
          ¬ puncturedLine x i ⊆ N₀)).card : ℝ)*
      ((univ \ N₀).card:ℝ) := by exact_mod_cast rep
  have cr : ((N \ N₀).card:ℝ) ≤ ε*((univ \ N₀).card:ℝ) := by
    apply le_of_mul_le_mul_right _ mp
    apply cost.trans
    simpa [M,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right bad
      (Nat.cast_nonneg (α := ℝ) (univ \ N₀).card)
  have n := card_sdiff_add_card_eq_card sub
  have all := card_sdiff_add_card_eq_card (s := N₀) (t := univ) (subset_univ _)
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin] at all
  have n' : ((N \ N₀).card:ℝ)+N₀.card=N.card := by exact_mod_cast n
  have all' : ((univ \ N₀).card:ℝ)+N₀.card=(Fintype.card F:ℝ)^d := by exact_mod_cast all
  nlinarith [mul_le_mul_of_nonneg_left holes (sub_nonneg.mpr he)]

/-- A deterministic family of disjoint lines with at most one hole per
line. Conditional on the polynomials, the Bernoulli mask fails on every
line with probability at most (1-epsilon) to the number of lines. -/
theorem rescue_probability {I V C : Type*} [Fintype V] [Fintype C] [Nonempty C]
    [DecidableEq C] [DecidableEq V] (S : Finset I) (holes : I → Finset V) (G : Finset C)
    (few : ∀ i ∈ S, (holes i).card ≤ 1)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (holes i) (holes j)) :
    (𝔼 w : V → C, if ∀ i ∈ S, ∃ v ∈ holes i, w v ∉ G then (1:ℝ) else 0) ≤
      (1-(G.card:ℝ)/Fintype.card C)^S.card := by
  classical
  have base : 0 ≤ 1-(G.card:ℝ)/Fintype.card C := by
    apply sub_nonneg.mpr
    apply (div_le_one (by positivity)).mpr; exact_mod_cast card_le_univ G
  by_cases empty : ∃ i ∈ S, holes i = ∅
  · obtain ⟨i,hi,h⟩ := empty
    have fail (w : V → C) : ¬∀ j ∈ S, ∃ v ∈ holes j, w v ∉ G := by
      intro all; simpa [h] using all i hi
    simp only [fail,ite_false,expect_const univ_nonempty]
    exact pow_nonneg base _
  · have one (i : S) : ∃ v : V, holes i = {v} := by
      apply card_eq_one.mp
      have h := few i i.property
      have p := card_pos.mpr (ne_empty_iff_nonempty.mp (fun hz ↦ empty ⟨i,i.property,hz⟩))
      omega
    choose v hv using one
    have inj : Function.Injective v := by
      intro i j eq; by_contra ne
      have dis := sep i i.property j j.property (fun p ↦ ne (Subtype.ext p))
      rw [hv i,hv j,eq] at dis
      simp at dis
    let H := univ.image v
    have hc : H.card = S.card := by simp [H,card_image_of_injective _ inj]
    have events (w : V → C) : (∀ i ∈ S, ∃ a ∈ holes i, w a ∉ G) ↔ ∀ a ∈ H, w a ∉ G := by
      constructor
      · intro yes a ha
        obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        have yes' := yes i i.property
        simpa [hv i] using yes'
      · intro yes i hi
        let j : S := ⟨i,hi⟩
        exact ⟨v j, by rw [show holes i = {v j} from hv j]; simp,
            yes _ (mem_image_of_mem v (mem_univ j))⟩
    simp_rw [events]
    rw [restoration_failure, hc]

/-- A finite joint realization from the variance of the number of holes
and the mean number of bad centres. No independence between those counts
is required. -/
theorem joint_realization {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (H B : Ω → ℝ) (μ a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hB : ∀ w, 0 ≤ B w)
    (small : (𝔼 w, (H w - μ) ^ 2) / a ^ 2 + (𝔼 w, B w) / b < 1) :
    ∃ w, μ-a ≤ H w ∧ B w ≤ b := by
  by_contra! none
  have cover (w : Ω) : 1 ≤ (H w-μ)^2/a^2+B w/b := by
    by_cases close : μ-a ≤ H w
    · have high : 1 < B w/b := (one_lt_div hb).mpr (none w close)
      linarith [div_nonneg (sq_nonneg (H w-μ)) (sq_nonneg a)]
    · have far : a ≤ μ-H w := by linarith
      have atleast : 1 ≤ (H w-μ)^2/a^2 := by
        apply (one_le_div (pow_pos ha _)).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr far) (show 0 ≤ μ-H w+a by linarith)]
      linarith [div_nonneg (hB w) hb.le]
  have whole := expect_le_expect (s := (univ : Finset Ω)) (fun w _ ↦ cover w)
  simp only [expect_const univ_nonempty,expect_add_distrib,← expect_div] at whole
  exact (not_lt_of_ge whole) small

/-- Uniform product laws factor the expectation of a product. -/
theorem independent_factors {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    (𝔼 p : A × B, f p.1*g p.2) = (𝔼 a, f a)*(𝔼 b, g b) := by
  rw [← univ_product_univ,expect_product]
  exact (Fintype.expect_mul_expect f g).symm

/-- Two-point law for the random zero-set union. Taking complements after
the k independent trials keeps the two point indicators independent. -/
theorem zero_union_law {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype (Module.Dual F V)] [Fintype (QuadraticForm F V)]
    (k : ℕ) :
    let a := 1-1/(Fintype.card F:ℝ)
    let hit (w : Fin k → AffineQuad F V) (x : V) : ℝ :=
      if ∃ i, affineValue (w i) x = 0 then 1 else 0
    (∀ x, (𝔼 w, hit w x) = 1-a^k) ∧
    (∀ x y, x ≠ y → (𝔼 w, hit w x*hit w y) = (1-a^k)^2) := by
  classical
  intro a hit
  let miss (w : Fin k → AffineQuad F V) (x : V) : ℝ :=
    if ∀ i, affineValue (w i) x ≠ 0 then 1 else 0
  have split (w : Fin k → AffineQuad F V) (x : V) : hit w x = 1-miss w x := by
    dsimp [hit,miss]; split_ifs <;> simp_all
  have notzero : (𝔼 z : F, if z ≠ 0 then (1:ℝ) else 0) = a := by
    rw [Fintype.expect_eq_sum_div_card,sum_boole]
    have card : (univ.filter (fun z : F ↦ z ≠ 0)).card = Fintype.card F-1 := by
      rw [show univ.filter (fun z : F ↦ z ≠ 0) = ({0}:Finset F)ᶜ by ext; simp,card_compl]; simp
    rw [card,Nat.cast_sub (by exact Fintype.card_pos), Nat.cast_one]; dsimp [a]; field_simp
  have marg (x : V) : (𝔼 w, miss w x) = a^k := by
    let f : AffineQuad F V →+ F :=
      { toFun := fun P ↦ affineValue P x
        map_zero' := by simp [affineValue]
        map_add' := by intro p q; simp [affineValue]; abel }
    have onto : Function.Surjective f := fun y ↦ ⟨(y,0,0), by simp [f,affineValue]⟩
    have pr := transported_hit f onto (fun z ↦ z ≠ 0)
    change (𝔼 P : AffineQuad F V, if affineValue P x ≠ 0 then (1:ℝ) else 0) = _ at pr
    exact (iid_hits (fun P : AffineQuad F V ↦
        affineValue P x ≠ 0) k).trans (congrArg (·^k) (pr.trans notzero))
  have two (x y : V) (hne : x ≠ y) : (𝔼 w, miss w x*miss w y) = (a^k)^2 := by
    have ev (w : Fin k → AffineQuad F V) : miss w x*miss w y =
       if ∀ i, affineValue (w i) x ≠ 0 ∧ affineValue (w i) y ≠ 0 then 1 else 0 := by
      dsimp only [miss]; simp only [forall_and]; split_ifs <;> simp_all
    have prod (i : F × F) : (if i.1 ≠ 0 ∧ i.2 ≠ 0 then (1:ℝ) else 0) =
      (if i.1 ≠ 0 then 1 else 0)*(if i.2 ≠ 0 then 1 else 0) := by split_ifs <;> simp_all
    simp_rw [ev]; rw [iid_hits (fun P : AffineQuad F V ↦ affineValue P x ≠ 0 ∧
        affineValue P y ≠ 0) k]
    have hh := affine_pair_hits hne (fun pair : F × F ↦ pair.1 ≠ 0 ∧ pair.2 ≠ 0)
    simp only at hh; rw [hh]; simp_rw [prod]; rw [independent_factors (fun u : F ↦
        if u ≠ 0 then (1 : ℝ) else 0) (fun u : F ↦ if u ≠ 0 then (1 : ℝ) else 0), notzero]
    rw [mul_pow,sq]
  constructor
  · intro x; simp_rw [split,expect_sub_distrib,expect_const univ_nonempty,marg]
  · intro x y hne
    have ee (w : Fin k → AffineQuad F V) : hit w x*hit w y =
        1-miss w x-miss w y+miss w x*miss w y := by rw [split,split]; ring
    simp_rw [ee,expect_add_distrib,expect_sub_distrib,expect_const univ_nonempty,marg,two x y hne]
    ring

/-- Exact mean and variance of H for the affine-polynomial and restoration
experiment used in the construction. A uniform independent colour at every
affine point implements a rational Bernoulli restoration probability. -/
theorem hole_moments {F V C : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype V]
    [DecidableEq V] [AddCommGroup V] [Module F V] [Fintype (Module.Dual F V)]
    [Fintype (QuadraticForm F V)] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (G : Finset C) :
    let u := (1-(G.card:ℝ)/Fintype.card C)*(1-(1-1/(Fintype.card F:ℝ))^k)
    let H (p : (Fin k → AffineQuad F V) × (V → C)) : ℝ :=
      (univ.filter (fun x : V ↦ (∃ i, affineValue (p.1 i) x = 0) ∧ p.2 x ∉ G)).card
    (𝔼 p, H p) = Fintype.card V*u ∧
      (𝔼 p, (H p-Fintype.card V*u)^2) = Fintype.card V*u*(1-u) := by
  classical
  intro u H
  let a := 1-(G.card:ℝ)/Fintype.card C
  let b := 1-(1-1/(Fintype.card F:ℝ))^k
  let X (P : Fin k → AffineQuad F V) (x : V) : ℝ := if ∃ i, affineValue (P i) x = 0 then 1 else 0
  let R (W : V → C) (x : V) : ℝ := if W x ∉ G then 1 else 0
  let Y (x : V) (p : (Fin k → AffineQuad F V) × (V → C)) := X p.1 x * R p.2 x
  have laws := zero_union_law (F := F) (V := V) k
  have X₁ : ∀ i, (𝔼 w, X w i) = b := laws.1
  have X₂ : ∀ i j, i ≠ j → (𝔼 w, X w i*X w j) = b^2 := laws.2
  have R₁ (x : V) : (𝔼 w, R w x) = a := by
    simpa [R,a] using restoration_failure ({x}:Finset V) G
  have R₂ (x y : V) (hne : x ≠ y) : (𝔼 w, R w x*R w y) = a^2 := by
    have e (w : V → C) : R w x*R w y = if ∀ v ∈ ({x,y}:Finset V), w v ∉ G then 1 else 0 := by
      dsimp only [R]; split_ifs <;> simp_all
    simp_rw [e]; rw [restoration_failure]; simp [hne,a]
  have one (x : V) : (𝔼 p, Y x p) = u := by
    change (𝔼 p : (Fin k → AffineQuad F V) × (V → C), X p.1 x*R p.2 x) = a*b
    rw [independent_factors (fun P ↦ X P x) (fun W ↦ R W x),X₁,R₁,mul_comm]
  have pair (x y : V) (hne : x ≠ y) : (𝔼 p, Y x p*Y y p) = u^2 := by
    have e (p : (Fin k → AffineQuad F V) × (V → C)) : Y x p*Y y p =
      (X p.1 x*X p.1 y)*(R p.2 x*R p.2 y) := by dsimp [Y]; ring
    simp_rw [e]; rw [independent_factors (fun P ↦ X P x * X P y) (fun W ↦ R W x * R W y),
        X₂ x y hne, R₂ x y hne]
    change _ = (a*b)^2; ring
  have ind (x : V) (w : (Fin k → AffineQuad F V) × (V → C)) :
      Y x w = if (∃ i, affineValue (w.1 i) x = 0) ∧ w.2 x ∉ G then 1 else 0 := by
    dsimp [Y,X,R]; split_ifs <;> simp_all
  have cnt (w : (Fin k → AffineQuad F V) × (V → C)) : ∑ x, Y x w = H w := by simp [ind,H]
  have variance := bernoulli_variance Y u (fun x w ↦ by rw [ind]; split <;> simp) one pair
  simp only [sum_sub_distrib,cnt,sum_const,card_univ,nsmul_eq_mul] at variance
  refine ⟨?_,variance⟩
  simp_rw [← cnt,expect_sum_comm,one]; simp

/-- For a fresh polynomial conditioned to have zero constant term, the chance
of losing at least half a fixed nonempty set of directions to identically
vanishing restrictions is at most 2/q². No joint independence of those
directions is assumed. -/
theorem many_dead_lines {F V : Type*} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup V]
    [Module F V] [Fintype (Module.Dual F V)] [Fintype (QuadraticForm F V)]
    (S : Finset (Projectivization F V)) (hs : S.Nonempty) :
    let dead (p : Module.Dual F V × QuadraticForm F V) := S.filter (fun v ↦ p.1 v.rep = 0 ∧
        p.2 v.rep = 0)
    (𝔼 p, if S.card ≤ 2*(dead p).card then (1:ℝ) else 0) ≤ 2/(Fintype.card F:ℝ)^2 := by
  classical
  intro dead
  let q : ℝ := Fintype.card F
  have qpos : 0 < q := by dsimp [q]; positivity
  have sp : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have hit (v : Projectivization F V) : (𝔼 p : Module.Dual F V × QuadraticForm F V,
      if p.1 v.rep = 0 ∧ p.2 v.rep = 0 then (1:ℝ) else 0) = 1/q^2 := by
    let f : Module.Dual F V × QuadraticForm F V →+ F × F :=
      ((Module.Dual.eval F V v.rep).toAddMonoidHom).prodMap (QuadraticMap.evalAddMonoidHom v.rep)
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F v.rep_ne_zero
    have surj : Function.Surjective f := by
      rintro ⟨a,b⟩
      refine ⟨(a • l,b • QuadraticMap.linMulLin l l),?_⟩
      apply Prod.ext
      · change a*l v.rep=a; rw [hl,mul_one]
      · change b*(l v.rep*l v.rep)=b; rw [hl,one_mul,mul_one]
    have h := transported_hit f surj (fun z : F × F ↦ z=0)
    have he (p : Module.Dual F V × QuadraticForm F V) : f p = 0 ↔ p.1 v.rep = 0 ∧ p.2 v.rep = 0 :=
      Prod.ext_iff
    simp only [he,Fintype.expect_eq_sum_div_card,sum_boole] at h
    rw [Fintype.expect_eq_sum_div_card,sum_boole,h]
    rw [show univ.filter (fun z : F × F ↦ z=0) = {0} by ext; simp]
    simp [q,sq,div_eq_mul_inv]
  have mass : (𝔼 p, ((dead p).card:ℝ)) = S.card/q^2 := by
    have c (p : Module.Dual F V × QuadraticForm F V) : ((dead p).card:ℝ) =
        ∑ v ∈ S, if p.1 v.rep=0 ∧ p.2 v.rep=0 then (1:ℝ) else 0 := by simp [dead]
    simp_rw [c,expect_sum_comm,hit]; simp [div_eq_mul_inv]
  have point (p : Module.Dual F V × QuadraticForm F V) :
      (if S.card ≤ 2*(dead p).card then (1:ℝ) else 0)*S.card ≤ 2*(dead p).card := by
    split_ifs with h
    · rw [one_mul]; exact_mod_cast h
    · simp
  have bound := expect_le_expect (s := univ) (fun p _ ↦ point p)
  rw [← expect_mul,← mul_expect,mass] at bound
  apply le_of_mul_le_mul_right _ sp
  change _ ≤ (2/q^2)*S.card
  linarith [show 2*((S.card:ℝ)/q^2)=(2/q^2)*S.card by ring]

open scoped Classical in
/-- Conditional one-vanishing estimate at the origin. S consists of the
directions already clear of every other polynomial. The direction count
appears in the exponent even if some remaining lines have no holes. -/
theorem one_zero_rescue {F V C : Type*} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup V]
    [Module F V] [Fintype V] [DecidableEq V] [Fintype (Module.Dual F V)] [Fintype (QuadraticForm
        F V)]
    [Fintype C] [Nonempty C] [DecidableEq C] (S : Finset (Projectivization F V)) (hs : S.Nonempty)
    (G : Finset C) :
    let holes (p : Module.Dual F V × QuadraticForm F V) (v : Projectivization F V) :=
      (puncturedLine (0:V) v).filter (fun x ↦ p.1 x+p.2 x=0)
    (𝔼 p, 𝔼 w : V → C, if ∀ v ∈ S, ∃ x ∈ holes p v, w x ∉ G then (1:ℝ) else 0) ≤
      2/(Fintype.card F:ℝ)^2 + (1-(G.card:ℝ)/Fintype.card C)^(S.card/2) := by
  classical
  intro holes
  let a := 1-(G.card:ℝ)/Fintype.card C
  have a₀ : 0 ≤ a := by
    dsimp [a]; apply sub_nonneg.mpr
    apply (div_le_one (by positivity)).mpr; exact_mod_cast card_le_univ G
  have a₁ : a ≤ 1 := by dsimp [a]; linarith [show 0 ≤ (G.card:ℝ)/Fintype.card C by positivity]
  let D (p : Module.Dual F V × QuadraticForm F V) := S.filter (fun v ↦ p.1 v.rep=0 ∧ p.2 v.rep=0)
  let bad (p : Module.Dual F V × QuadraticForm F V) :=
    𝔼 w : V → C, if ∀ v ∈ S, ∃ x ∈ holes p v, w x ∉ G then (1:ℝ) else 0
  have pt (p) : bad p ≤ (if S.card ≤ 2*(D p).card then (1:ℝ) else 0)+a^(S.card/2) := by
    by_cases high : S.card ≤ 2*(D p).card
    · rw [ite_eq_left high]
      have one : bad p ≤ 1 := expect_le univ_nonempty (fun w _ ↦ by split <;> norm_num)
      linarith [pow_nonneg a₀ (S.card/2)]
    · rw [ite_eq_right high,zero_add]
      let A := S \ D p
      have sub : A ⊆ S := sdiff_subset
      have hnum : S.card/2 ≤ A.card := by
        have n := card_sdiff_add_card_eq_card (filter_subset (fun v ↦ p.1 v.rep=0 ∧ p.2 v.rep=0) S)
        change A.card + (D p).card = S.card at n; omega
      have few (v : Projectivization F V) (hv : v ∈ A) : (holes p v).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        have nz : p.1 v.rep ≠ 0 ∨ p.2 v.rep ≠ 0 := by
          have h := (mem_sdiff.mp hv).2
          simp only [D,mem_filter,(sub hv),true_and,not_and_or] at h; exact h
        obtain ⟨sx,hx'⟩ := mem_filter.mp hx
        obtain ⟨sy,hy'⟩ := mem_filter.mp hy
        obtain ⟨s,_,rfl⟩ := mem_image.mp sx
        obtain ⟨t,_,rfl⟩ := mem_image.mp sy
        simp only [zero_add,map_smul,QuadraticMap.map_smul,smul_eq_mul,← sq] at hx' hy'
        rw [unique_punctured_root _ _ nz s t s.ne_zero t.ne_zero ⟨hx',hy'⟩]
      have dis (i : Projectivization F V) (_ : i ∈ A) (j : Projectivization F V) (_ : j ∈ A) (ne
          : i ≠ j) :
          Disjoint (holes p i) (holes p j) :=
        (punctured_disjoint (0:V) ne).mono (filter_subset ..) (filter_subset ..)
      have bound := rescue_probability A (holes p) G few dis
      apply le_trans _ (bound.trans (pow_le_pow_of_le_one a₀ a₁ hnum))
      apply expect_le_expect; intro w _
      split_ifs with all smaller smaller <;> norm_num
      exact (smaller (fun i hi ↦ all i (sub hi))).elim
  have agg := expect_le_expect (s := univ) (fun p _ ↦ pt p)
  rw [expect_add_distrib,expect_const univ_nonempty] at agg
  exact agg.trans (add_le_add (many_dead_lines S hs) (le_refl _))

/-- The conditional law of all discriminants at once. Each constant and
linear part is held fixed and all nonzero constants may be different. -/
theorem discriminant_family {F V I : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype I] [DecidableEq I] [Fintype (QuadraticForm F V)] (four : (4 : F) ≠ 0)
    (c : I → F) (hc : ∀ i, c i ≠ 0) (l : I → Module.Dual F V)
    (cost : (I → QuadraticForm F V) → ℝ) :
    (𝔼 R : I → QuadraticForm F V, cost (fun i ↦ QuadraticMap.linMulLin (l i) (l i)-(4*c i) • R i)) =
      𝔼 Q, cost Q := by
  classical
  let e (i : I) := ((LinearEquiv.smulOfNeZero F (QuadraticForm F V) (-(4*c i))
    (neg_ne_zero.mpr (mul_ne_zero four (hc i)))).toEquiv).trans
      (Equiv.addRight (QuadraticMap.linMulLin (l i) (l i)))
  apply Fintype.expect_equiv (Equiv.piCongrRight e) _ _
  intro R; congr 1; funext i; simp [e,sub_eq_add_neg,add_comm]

/-- The zero-vanishing case, conditioned on every constant and linear part.
A bad centre forces a large centered deviation for the homogeneous
quadrics, even before the independent Bernoulli repair is used. -/
theorem zero_case_probability {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype (QuadraticForm F V)]
    [Fintype (Projectivization F V)] (four : (4 : F) ≠ 0)
    (k r : ℕ) (c : Fin k → F) (hc : ∀ i, c i ≠ 0) (l : Fin k → Module.Dual F V)
    (μ : ℝ) (hμ : 0 < μ) :
    let X (Q : Fin k → QuadraticForm F V) : ℝ := (univ.filter (fun v : Projectivization F V ↦
      ∀ i, quadraticChar F ((Q i) v.rep) = -1)).card
    (𝔼 R : Fin k → QuadraticForm F V, if ∀ v : Projectivization F V, ∃ (i : Fin k) (t : F),
      t ≠ 0 ∧ c i+t*l i v.rep+t^2*R i v.rep=0 then (1:ℝ) else 0) ≤
        (𝔼 Q, (X Q-μ)^(2*r))/(μ/2)^(2*r) := by
  classical
  intro X
  let D (R : Fin k → QuadraticForm F V) (i : Fin k) :=
      QuadraticMap.linMulLin (l i) (l i) - (4 * c i) • R i
  have implication (R : Fin k → QuadraticForm F V)
      (bad : ∀ v : Projectivization F V, ∃ (i : Fin k) (t : F),
        t ≠ 0 ∧ c i+t*l i v.rep+t^2*R i v.rep=0) : X (D R)=0 := by
    have empty : univ.filter (fun v : Projectivization F V ↦ ∀ i, quadraticChar F (D R i v.rep) =
        -1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv; obtain ⟨i,t,_,ht⟩ := bad v
      have ch := (mem_filter.mp hv).2 i
      apply (quadraticChar_neg_one_iff_not_isSquare.mp ch)
      refine ⟨l i v.rep+2*(R i v.rep)*t,?_⟩
      change l i v.rep*l i v.rep-(4*c i)*R i v.rep = _
      linear_combination -4*(R i v.rep)*ht
    dsimp only [X]; rw [empty]; simp
  have loss := small_count_probability X μ μ hμ (le_refl _) r
  let cost (Q : Fin k → QuadraticForm F V) : ℝ := if X Q < μ/2 then 1 else 0
  change (𝔼 Q, cost Q) ≤ _ at loss
  rw [← discriminant_family four c hc l cost] at loss
  apply le_trans _ loss
  apply expect_le_expect; intro R _
  change (if _ then (1:ℝ) else 0) ≤ if X (D R)<μ/2 then 1 else 0
  split_ifs with bad low low <;> norm_num
  exact (low (by rw [implication R bad]; linarith)).elim

/-- Contribution of constant-term patterns with at least two zeros. The
factor binom(k,2) counts unordered pairs, with exact probability 1/q²
for each pair. -/
theorem multiple_zero_probability {F : Type*} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    (𝔼 c : Fin k → F, if 2 ≤ (univ.filter (fun i ↦ c i = 0)).card then (1:ℝ) else 0) ≤
      (k.choose 2:ℝ)/(Fintype.card F:ℝ)^2 := by
  classical
  let pairs := (univ : Finset (Fin k)).powersetCard 2
  let event (J : Finset (Fin k)) (c : Fin k → F) : ℝ := if ∀ i ∈ J, c i = 0 then 1 else 0
  have point (c : Fin k → F) :
      (if 2 ≤ (univ.filter (fun i ↦ c i = 0)).card then (1:ℝ) else 0) ≤ ∑ J ∈ pairs, event J c := by
    have nonneg (J : Finset (Fin k)) : 0 ≤ event J c := by dsimp [event]; split <;> norm_num
    split_ifs with h
    · obtain ⟨J,sub,card⟩ := exists_subset_card_eq h
      have hj : J ∈ pairs := mem_powersetCard.mpr ⟨subset_univ _,card⟩
      have one : event J c = 1 := ite_eq_left (fun i hi ↦ (mem_filter.mp (sub hi)).2)
      exact one ▸ single_le_sum (fun j _ ↦ nonneg j) hj
    · exact sum_nonneg (fun j _ ↦ nonneg j)
  have pair (J : Finset (Fin k)) (hj : J ∈ pairs) : (𝔼 c, event J c) = 1/(Fintype.card F:ℝ)^2 := by
    let G : Finset F := {0}ᶜ
    have pr := restoration_failure J G
    have hG : G.card = Fintype.card F-1 := by simp [G,Finset.card_compl]
    rw [hG,Nat.cast_sub (by exact Fintype.card_pos),Nat.cast_one,(mem_powersetCard.mp hj).2] at pr
    have alg : 1-((Fintype.card F:ℝ)-1)/Fintype.card F=1/Fintype.card F := by field_simp; ring
    rw [alg,div_pow,one_pow] at pr
    simpa [G,event] using pr
  have bound := expect_le_expect (s := univ) (fun c _ ↦ point c)
  apply bound.trans_eq
  rw [expect_sum_comm,sum_congr rfl pair]
  simp [pairs,div_eq_mul_inv]

end NikodymUniform
