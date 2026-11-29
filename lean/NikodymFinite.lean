module
public import NikodymBudget
public import NikodymLargeField

@[expose] public noncomputable section
namespace NikodymUniform
open Finset
open scoped BigOperators

/-- Normalize the moment bound using the lower bound for the true mean,
without replacing its center. -/
theorem normalize_direction_moment {q M μ Z C : ℝ} (r k K : ℕ)
    (qp : 0 < q) (mp : 0 < M) (hp : 0 < μ) (cp : 0 ≤ C)
    (pop : q ^ 2 ≤ M) (mass : q ^ 2 ≤ 2 ^ r * μ ^ r) (kk : k ≤ K)
    (moment : Z ≤ C * (μ ^ r + ((k : ℝ) ^ 2 / M) * μ ^ (2 * r))) :
    Z/(μ/2)^(2*r) ≤ C*2^(2*r)*(2^r+(K:ℝ)^2)/q^2 := by
  classical
  have hp' : 0<μ^r := pow_pos hp _
  have qs : 0<q^2 := sq_pos_of_pos qp
  have a : 1/μ^r ≤ 2^r/q^2 := (div_le_div_iff₀ hp' qs).mpr (by linarith)
  have b : (k:ℝ)^2/M ≤ (K:ℝ)^2/q^2 := by
    gcongr
  have bound := add_le_add a b
  have res := mul_le_mul_of_nonneg_left bound (mul_nonneg cp (by positivity : (0:ℝ)≤2^(2*r)))
  calc
    Z/(μ/2)^(2*r) ≤ C*(μ^r + ((k:ℝ)^2/M)*μ^(2*r))/(μ/2)^(2*r) := by gcongr
    _ = C*2^(2*r)*(1/μ^r+(k:ℝ)^2/M) := by
      rw [div_pow,Nat.two_mul,pow_add,pow_add]; field_simp
    _ ≤ _ := res.trans_eq (by ring)

/-- Uniform power savings in the true mean when the moment order is fixed
before the field size. -/
theorem mean_power_lower {q b μ : ℝ} (r : ℕ) (hq : 1 ≤ q) (br : 2 ≤ b * (r : ℝ))
    (hp : Real.exp (b * Real.log q) / 2 ≤ μ) : q ^ 2 ≤ 2 ^ r * μ ^ r := by
  classical
  rw [← mul_pow]
  have mq : Real.exp (b*Real.log q) ≤ 2*μ := by linarith
  have lhs : q^2 ≤ (Real.exp (b*Real.log q))^r := by
    rw [← Real.exp_natCast_mul,← Real.exp_log (show 0<q by linarith)]
    simp only [Real.log_exp]
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right br (Real.log_nonneg hq)]
  exact lhs.trans (pow_le_pow_left₀ (Real.exp_pos _).le mq r)

/-- Projective directions include an affine chart of dimension m. -/
theorem directions_lower (F : Type*) [Field F] [Fintype F] (m : ℕ)
    [Fintype (Projectivization F (Fin (m + 1) → F))] :
    (Fintype.card F:ℝ)^m ≤ Fintype.card (Projectivization F (Fin (m+1) → F)) := by
  classical
  have h := Projectivization.card_of_finrank F (Fin (m+1) → F) (n:=m+1) (by simp)
  rw [← Fintype.card_eq_nat_card,← Fintype.card_eq_nat_card,Finset.sum_range_succ] at h
  exact_mod_cast (show (Fintype.card F)^m ≤ _ from h.symm ▸ Nat.le_add_left _ _)

/-- Combine the three constant-term regimes after multiplying the failure
probability by q, the scale that enters the repair cost. -/
theorem scaled_origin_small {q ε A B P γ : ℝ} (K : ℕ) (hq : 1 ≤ q) (ep : 0 < ε)
    (cap : (K : ℝ) / q ≤ 1) (a : q * A < ε / 16) (b : q * B < ε / 16)
    (two : 2 / q < ε / 16) (mask : (K : ℝ) * (1 - γ) ^ K < ε / 16)
    (pairs : (K : ℝ) ^ 2 / q < ε / 16) (nonneg : 0 ≤ B)
    (budget : P ≤ A + (B + 2 / q ^ 2 + (1 - γ) ^ K) * (K / q) + (K.choose 2 : ℝ) / q ^ 2) :
    q*P < ε/2 := by
  classical
  have qp : 0<q := by linarith
  have kk : (K:ℝ)≤q := by simpa using (div_le_iff₀ qp).mp cap
  have choose : (K.choose 2:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow K 2
  have h1 := mul_le_mul_of_nonneg_right kk nonneg
  have h2 : 2*(K:ℝ)/q^2 ≤ 2/q := by
    rw [div_le_div_iff₀ (sq_pos_of_pos qp) qp]; nlinarith [mul_le_mul_of_nonneg_right kk qp.le]
  have h3 := div_le_div_of_nonneg_right choose qp.le
  have eqn : q*(A+(B+2/q^2+(1-γ)^K)*(K/q)+(K.choose 2:ℝ)/q^2) =
      q*A+K*B+2*K/q^2+K*(1-γ)^K+(K.choose 2:ℝ)/q := by field_simp; ring
  have bd := mul_le_mul_of_nonneg_left budget qp.le
  rw [eqn] at bd
  linarith

open scoped Classical in
/-- Bernoulli deletion and the final translation-invariant repair,
on a field satisfying the explicit moment and size tests. -/
theorem repair_from_origin_small {F C : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m K : ℕ}
    [Fintype (Module.Dual F (Fin (m + 1) → F))] [Fintype (QuadraticForm F (Fin (m + 1) → F))]
    [Fintype C] [Nonempty C] (G : Finset C) (ε : ℝ)
    (hm : 2 ≤ m) (hK : 1 ≤ K) (ep : 0 < ε) (es : ε < 1 / 4)
    (q : ℝ) (qh : 2 ≤ q) (density : (G.card : ℝ) / Fintype.card C ≤ ε / 2)
    (sparse : (K : ℝ) / q ≤ ε / 2) (large : 4 < ε ^ 2 * q)
    (bad : q * (𝔼 draw : (Fin K → AffineQuad F (Fin (m + 1) → F)) × ((Fin (m + 1) → F) → C),
      if failsAtOrigin draw.1 draw.2 G then (1 : ℝ) else 0) < ε / 2)
    (qeq : q = (Fintype.card F : ℝ) := by rfl) :
    ∃ N : Finset (Fin (m+1) → F), IsNikodym (m+1) (N:Set (Fin (m+1) → F)) ∧
      (N.card:ℝ) ≤ q^(m+1)-(1-ε)*(1-2*ε)*K*q^m := by
  classical
  let : Fintype (Projectivization F (Fin (m + 1) → F)) := Fintype.ofFinite _
  subst q
  let q : ℝ := Fintype.card F
  let V := Fin (m+1) → F
  let M : ℝ := Fintype.card (Projectivization F V)
  let γ := (G.card:ℝ)/Fintype.card C
  let u := (1-γ)*(1-(1-1/q)^K)
  let a := ε*q^m*K
  have qp : 0<q := by dsimp [q]; positivity
  have q1 : 1≤q := by change 2≤q at qh; linarith
  have kp : (1:ℝ)≤K := by exact_mod_cast hK
  have pop : q^m≤M := directions_lower F _
  have mp : 0<M := (pow_pos qp _).trans_le pop
  have ap : 0<a := by dsimp [a]; positivity
  have vol : (Fintype.card V:ℝ)=q^(m+1) := by simp [V,q]
  have γp : 0≤γ := by dsimp [γ]; positivity
  change γ≤ε/2 at density
  have inv1 : 1/q≤1 := (div_le_one qp).mpr q1
  have base : 0≤1-1/q := by linarith
  have base1 : 1-1/q≤1 := sub_le_self _ (by positivity)
  have upper : u ≤ 1 := (mul_le_of_le_one_left
      (sub_nonneg.mpr (pow_le_one₀ base base1)) (sub_le_self 1 γp)).trans
      (sub_le_self 1 (pow_nonneg base K))
  have up : 0≤u := mul_nonneg (by linarith) (sub_nonneg.mpr (pow_le_one₀ base base1))
  have var : q^(m+1)*u*(1-u)/a^2 < 1/2 := by
    have one := (mul_le_of_le_one_left (by linarith : 0 ≤ 1-u) upper).trans
      (show 1-u ≤ 1 by linarith)
    have a2 : q^m*ε*(q^m*ε) ≤ a^2 := by
      have aa : q ^ m * ε ≤ a := by
        dsimp [a]; nlinarith [mul_le_mul_of_nonneg_left kp (mul_nonneg ep.le (pow_nonneg qp.le m))]
      simpa [pow_two] using pow_le_pow_left₀ (by positivity) aa 2
    -- The variance uses only u(1-u) ≤ 1 and q^m ≥ q².
    have m2 : q^2 ≤ q^m := pow_le_pow_right₀ q1 hm
    have bound : 2*q < q^m*ε^2 := by
      nlinarith [mul_le_mul_of_nonneg_right m2 (sq_nonneg ε),mul_lt_mul_of_pos_right large qp]
    rw [div_lt_div_iff₀ (sq_pos_of_pos ap) (by norm_num)]
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left one (mul_nonneg (pow_nonneg qp.le m) qp.le),
      mul_lt_mul_of_pos_left bound (pow_pos qp m)]
  let P : ℝ := 𝔼 draw : (Fin K → AffineQuad F V) × (V → C),
    if failsAtOrigin draw.1 draw.2 G then (1:ℝ) else 0
  have bsmall : q^(m+1)*P/(ε*M)<1/2 := by
    rw [div_lt_div_iff₀ (mul_pos ep mp) (by norm_num),pow_succ]
    change q*P<ε/2 at bad
    nlinarith [mul_lt_mul_of_pos_left bad (pow_pos qp m),mul_le_mul_of_nonneg_left pop ep.le]
  obtain ⟨N,hn,size⟩ := construction_from_bad_budget (F:=F) (d:=m+1) K G ε a ap (by linarith) ep (by
    have tr := bad_centres_from_origin (F:=F) (V:=V) K G
    dsimp only at tr ⊢
    rw [←vol] at var bsmall
    apply lt_of_le_of_lt (add_le_add (le_refl _) (div_le_div_of_nonneg_right ?_ (mul_pos ep mp).le))
      (add_lt_add var bsmall |>.trans_eq (by norm_num))
    refine (le_of_eq ?_).trans (tr.le.trans ?_)
    · apply expect_congr rfl
      intro draw _
      congr 1
      apply congrArg Finset.card
      ext x
      simp [Finset.subset_iff,puncturedLine,V]
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      dsimp only [P]
      apply expect_le_expect
      intro draw _
      split_ifs with hbad horigin horigin <;> norm_num
      apply horigin
      simpa [failsAtOrigin,Finset.subset_iff] using hbad)
  change (K:ℝ)/q ≤ ε/2 at sparse
  have union := union_density_lower (1/q) (by positivity) inv1 K
  have lower : (K/q)*(1-ε)≤u := by
    change _ ≤ (1-γ)*_
    have du : (K/q)*(1-K/q) ≤ 1-(1-1/q)^K := by simpa [div_eq_mul_inv] using union
    have de := mul_le_mul_of_nonneg_left du (show 0≤1-γ by linarith)
    have ke : (K:ℝ)/q≥0 := by positivity
    have sub : 1-ε ≤ (1-γ)*(1-K/q) := by nlinarith [mul_nonneg γp ke]
    nlinarith [mul_le_mul_of_nonneg_left sub ke]
  refine ⟨N,hn,size.trans ?_⟩
  change q^(m+1)-(1-ε)*((Fintype.card V:ℝ)*u-a) ≤ _
  rw [vol]
  have h := mul_le_mul_of_nonneg_left lower (pow_nonneg qp.le (m+1))
  have eqn : q^(m+1)*((K/q)*(1-ε))=q^m*K*(1-ε) := by rw [pow_succ];field_simp
  rw [eqn] at h
  dsimp only [a]; nlinarith [mul_le_mul_of_nonneg_left h (show 0≤1-ε by linarith)]

end NikodymUniform
