module
public import NikodymUniform

@[expose] public section
namespace NikodymUniform
open Finset
open scoped BigOperators

/-- Lower bound on the actual mean used in the higher-moment estimate.
Here m is the projective dimension and M is the number of directions.
The two upper bounds on k account for the Bernoulli and dyadic losses. -/
theorem direction_mean_lower {q M ε : ℝ} (m k : ℕ) (hq : 1 ≤ q)
    (hM : q ^ m ≤ M) (hkq : 2 * (k : ℝ) ≤ q)
    (hk : (k : ℝ) * Real.log 2 ≤ (1 - ε) * m * Real.log q) :
    Real.exp (ε * m * Real.log q) / 2 ≤ M * ((q - 1) / (2 * q)) ^ k := by
  have qp : 0 < q := by linarith
  have qi : 1 / q ≤ 1 := (div_le_one qp).mpr hq
  have kk : (k : ℝ) / q ≤ 1 / 2 := (div_le_iff₀ qp).mpr (by linarith)
  have bern := one_add_mul_le_pow (show -(2:ℝ) ≤ -(1/q) by linarith) k
  have half : (1:ℝ)/2 ≤ (1-1/q)^k := by
    simp only [← sub_eq_add_neg, mul_neg, ← div_eq_mul_one_div] at bern
    linarith
  have split : (q-1)/(2*q) = (1-1/q)/2 := by field_simp
  have identity : q^m = Real.exp ((m:ℝ)*Real.log q) := by
    rw [Real.exp_natCast_mul,Real.exp_log qp]
  have two : (2:ℝ)^k = Real.exp ((k:ℝ)*Real.log 2) := by
    rw [Real.exp_natCast_mul,Real.exp_log (by norm_num)]
  have growth : Real.exp (ε*m*Real.log q) * (2:ℝ)^k ≤ q^m := by
    rw [identity,two,← Real.exp_add,Real.exp_le_exp]
    linarith only [hk]
  rw [split,div_pow,mul_div_assoc',le_div_iff₀ (by positivity)]
  calc
    Real.exp (ε*m*Real.log q)/2 * 2^k
        = Real.exp (ε*m*Real.log q)*2^k*(1/2) := by ring
    _ ≤ M * (1-1/q)^k := mul_le_mul (growth.trans hM) half (by norm_num)
        ((pow_nonneg qp.le m).trans hM)


open scoped Classical in
/-- Average conditional bad-centre bounds over the constant terms of the
affine quadrics. Only a single zero costs the larger rescue probability. -/
theorem constant_pattern_average {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (bad : (Fin k → F) → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (none : ∀ c, (∀ i, c i ≠ 0) → bad c ≤ a)
    (one : ∀ c, (univ.filter (fun i ↦ c i = 0)).card = 1 → bad c ≤ b)
    (bounded : ∀ c, bad c ≤ 1) :
    (𝔼 c, bad c) ≤ a + b*((k:ℝ)/Fintype.card F) + (k.choose 2:ℝ)/(Fintype.card F:ℝ)^2 := by
  classical
  let Z (c : Fin k → F) := (univ.filter (fun i ↦ c i = 0)).card
  have av : (𝔼 c : Fin k → F, (Z c:ℝ)) = (k:ℝ)/Fintype.card F := by
    have sumZ (c : Fin k → F) : (Z c:ℝ) = ∑ i, if c i = 0 then (1:ℝ) else 0 := by
      simp [Z,sum_boole]
    simp_rw [sumZ]
    rw [expect_sum_comm]
    have each (i : Fin k) : (𝔼 c : Fin k → F, if c i = 0 then (1:ℝ) else 0) = 1/Fintype.card F := by
      have pr := restoration_failure ({i}:Finset (Fin k)) (({0}:Finset F)ᶜ)
      have cmp : (({0}:Finset F)ᶜ).card = Fintype.card F-1 := by simp [card_compl]
      rw [cmp,Nat.cast_sub (by exact Fintype.card_pos),Nat.cast_one] at pr
      simpa using pr.trans (by simp; field_simp; ring)
    simp_rw [each]; simp [div_eq_mul_inv]
  have pt (c : Fin k → F) : bad c ≤ a + b*(Z c:ℝ) + (if 2 ≤ Z c then 1 else 0) := by
    rcases Nat.eq_zero_or_pos (Z c) with h|h
    · have all (i : Fin k) : c i ≠ 0 := by
        intro he
        have pos : 0 < Z c := Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
        omega
      simpa [h] using none c all
    · by_cases h1 : Z c = 1
      · have := one c h1
        simp [h1]; linarith
      · rw [ite_eq_left (by omega)]
        linarith [bounded c,mul_nonneg hb (Nat.cast_nonneg (Z c) : (0:ℝ) ≤ Z c)]
  have ag := expect_le_expect (s := univ) (fun c _ ↦ pt c)
  rw [expect_add_distrib,expect_add_distrib,expect_const univ_nonempty,← mul_expect,av] at ag
  exact ag.trans (add_le_add (le_refl _) (multiple_zero_probability (F := F) k))


open scoped Classical in
/-- Average the one-zero rescue bound over the quadrics defining the surviving
directions. The two inner draws are independent of the surviving set. -/
theorem one_zero_average {F V C Ω : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] [Fintype (Module.Dual F V)]
    [Fintype (QuadraticForm F V)] [Fintype C] [Nonempty C] [DecidableEq C]
    [Fintype Ω] [Nonempty Ω] (S : Ω → Finset (Projectivization F V)) (G : Finset C)
    (μ : ℝ) (n r : ℕ) (hn : 0 < n) (cut : 4 * (n : ℝ) ≤ μ) :
    let holes (p : Module.Dual F V × QuadraticForm F V) (v : Projectivization F V) :=
      (puncturedLine (0:V) v).filter (fun x ↦ p.1 x+p.2 x=0)
    (𝔼 w, 𝔼 p, 𝔼 mask : V → C, if ∀ v ∈ S w, ∃ x ∈ holes p v, mask x ∉ G then (1:ℝ) else 0) ≤
      (𝔼 w, ((S w).card-μ)^(2*r))/(μ/2)^(2*r) + 2/(Fintype.card F:ℝ)^2 +
        (1-(G.card:ℝ)/Fintype.card C)^n := by
  classical
  intro holes
  let a := 1-(G.card:ℝ)/Fintype.card C
  have a0 : 0 ≤ a :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast card_le_univ G))
  have a1 : a ≤ 1 := by dsimp [a]; linarith [show 0 ≤ (G.card:ℝ)/Fintype.card C by positivity]
  let X (w : Ω) : ℝ := (S w).card
  let bad (w : Ω) := 𝔼 p, 𝔼 mask : V → C, if ∀ v ∈ S w, ∃ x ∈ holes p v,
      mask x ∉ G then (1 : ℝ) else 0
  have upper (w : Ω) : bad w ≤ (if X w < 4*(n:ℝ)/2 then (1:ℝ) else 0) +
      (2/(Fintype.card F:ℝ)^2+a^n) := by
    split_ifs with low
    · have h : bad w ≤ 1 := expect_le univ_nonempty (fun p _ ↦ expect_le univ_nonempty
          (fun mask _ ↦ by split <;> norm_num))
      linarith [pow_nonneg a0 n,show 0 ≤ 2/(Fintype.card F:ℝ)^2 by positivity]
    · have size : 2*n ≤ (S w).card := by
        dsimp [X] at low; exact_mod_cast (show 2*(n:ℝ) ≤ ((S w).card:ℝ) by linarith)
      have pos : (S w).Nonempty := card_pos.mp (by omega)
      simpa only [zero_add] using (one_zero_rescue (S w) pos G).trans
        (add_le_add (le_refl _) (pow_le_pow_of_le_one a0 a1 (show n ≤ (S w).card/2 by omega)))
  have bd := expect_le_expect (s := univ) (fun w _ ↦ upper w)
  rw [expect_add_distrib,expect_const univ_nonempty] at bd
  have μpos : 0 < μ := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    linarith
  have mark := small_count_probability X (4*(n:ℝ)) μ μpos cut r
  simpa only [add_assoc] using bd.trans (add_le_add mark (le_refl _))


open scoped Classical in
/-- In the actual joint affine-quadric and mask experiment, the sole
probabilistic input left by this implication is a budget for bad centres.
The variance term is computed from the experiment itself. -/
theorem construction_from_bad_budget {F C : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} [NeZero d] [Fintype (Projectivization F (Fin d → F))]
    [Fintype (Module.Dual F (Fin d → F))] [Fintype (QuadraticForm F (Fin d → F))]
    [Fintype C] [Nonempty C] [DecidableEq C] (k : ℕ) (G : Finset C) (ε a : ℝ)
    (ha : 0 < a) (he : ε ≤ 1) (ep : 0 < ε) :
    let V := Fin d → F
    let M : ℝ := Fintype.card (Projectivization F V)
    let u := (1-(G.card:ℝ)/Fintype.card C)*(1-(1-1/(Fintype.card F:ℝ))^k)
    let holes (p : (Fin k → AffineQuad F V) × (V → C)) :=
      univ.filter (fun x : V ↦ (∃ i, affineValue (p.1 i) x = 0) ∧ p.2 x ∉ G)
    let B (p : (Fin k → AffineQuad F V) × (V → C)) : ℝ :=
      (univ.filter (fun x : V ↦ ∀ i : Projectivization F V, ¬ puncturedLine x i ⊆ (holes p)ᶜ)).card
    (Fintype.card V:ℝ)*u*(1-u)/a^2 + (𝔼 p, B p)/(ε*M) < 1 →
    ∃ N : Finset V, IsNikodym d (N : Set V) ∧
      (N.card:ℝ) ≤ (Fintype.card F:ℝ)^d-(1-ε)*(Fintype.card V*u-a) := by
  classical
  intro V M u holes B budget
  let H (p : (Fin k → AffineQuad F V) × (V → C)) : ℝ := (holes p).card
  have variance : (𝔼 p, (H p-Fintype.card V*u)^2) = Fintype.card V*u*(1-u) :=
    (hole_moments (F := F) (V := V) k G).2
  rw [← variance] at budget
  have mpos : 0 < M := by dsimp [M,V]; positivity
  obtain ⟨p,hH,hB⟩ := joint_realization H B _ a (ε*M) ha (mul_pos ep mpos)
    (fun p ↦ Nat.cast_nonneg _) budget
  apply nikodym_from_good_realization (holes p)ᶜ ε _ he _ hB
  simpa only [← Finset.compl_eq_univ_sdiff,compl_compl] using hH


open scoped Classical in
/-- Under the joint uniform draw, the expected number of bad centres
is exactly the number of affine points times the failure probability
at the origin. Both the quadratic coefficients and the mask are translated. -/
theorem bad_centres_from_origin {F V C : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] [Fintype (Module.Dual F V)]
    [Fintype (QuadraticForm F V)] [Fintype C] [Nonempty C] [DecidableEq C] (k : ℕ) (G : Finset C) :
    let Ω := (Fin k → AffineQuad F V) × (V → C)
    let holes (p : Ω) := univ.filter (fun x : V ↦ (∃ i, affineValue (p.1 i) x = 0) ∧ p.2 x ∉ G)
    let bad (p : Ω) (x : V) := ∀ v : Projectivization F V, ¬ puncturedLine x v ⊆ (holes p)ᶜ
    (𝔼 p, ((univ.filter (bad p)).card : ℝ)) =
      (Fintype.card V:ℝ) * 𝔼 p, if bad p 0 then (1:ℝ) else 0 := by
  classical
  intro Ω holes bad
  let hit (p : Ω) (x : V) := (∃ i, affineValue (p.1 i) x = 0) ∧ p.2 x ∉ G
  have repr (p : Ω) (x : V) : bad p x ↔
      ∀ v : Projectivization F V, ∃ t : Fˣ, hit p (x+(t:F) • v.rep) := by
    simp [bad,puncturedLine,Finset.subset_iff,holes,hit]
  have equal (x : V) : (𝔼 p, if bad p x then (1:ℝ) else 0) =
      𝔼 p, if bad p 0 then (1:ℝ) else 0 := by
    let shiftMask : Equiv.Perm (V → C) :=
      { toFun := fun w y ↦ w (x+y)
        invFun := fun w y ↦ w (-x+y)
        left_inv := by intro w; funext y; simp
        right_inv := by intro w; funext y; simp }
    let T : Equiv.Perm Ω := (Equiv.piCongrRight (fun _ : Fin k ↦ translateQuad (F :=
        F) x)).prodCongr shiftMask
    apply Fintype.expect_equiv T _ _
    intro p
    have shift (y : V) : hit (T p) y ↔ hit p (x+y) := by
      change ((∃ i, affineValue (translateQuad x (p.1 i)) y=0) ∧ _) ↔ _
      simp only [hit,translation_evaluation]; rfl
    simp only [repr,zero_add,shift]
  have cnt (p : Ω) : ((univ.filter (bad p)).card : ℝ) =
      ∑ x : V, if bad p x then (1:ℝ) else 0 := by simp
  simp_rw [cnt]
  rw [expect_sum_comm]; simp_rw [equal]; simp

end NikodymUniform
