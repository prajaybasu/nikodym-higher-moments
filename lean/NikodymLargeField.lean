module
public import NikodymScale

@[expose] public noncomputable section
namespace NikodymUniform
open Filter Finset
open scoped Topology BigOperators

/-- Logarithmic powers divided by a positive power of the field size vanish,
with the field size tending to infinity through integers. -/
theorem log_power_decay (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun q : ℕ => (Real.log q)^j/Real.exp (b*Real.log q)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j:ℝ) b hb).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def,Real.rpow_natCast,neg_mul,Real.exp_neg,div_eq_mul_inv] using h

/-- Simultaneous large-field inequalities for the logarithmic choice of
the number of quadrics. All constants precede the field-size cutoff. -/
theorem eventually_budget {D ε b γ H : ℝ} (hD : 0 < D) (ep : 0 < ε) (es : ε < 1)
    (bp : 0 < b) (gp : 0 < γ) (gs : γ ≤ 1) (r : ℕ) :
    let K (q : ℕ) := ⌊(1-ε)*D*Real.log q⌋₊
    ∀ᶠ q : ℕ in atTop,
      2 ≤ K q ∧ 2≤q ∧ (K q:ℝ)/q ≤ ε/2 ∧ 4*(K q:ℝ) ≤ Real.exp (b*Real.log q)/2 ∧
      H*((2:ℝ)^r+(K q:ℝ)^2)/q < ε/16 ∧
      (K q:ℝ)^2/q < ε/16 ∧ 2/(q:ℝ)<ε/16 ∧
      (K q:ℝ)*(1-γ)^(K q)<ε/16 ∧ 4<ε^2*q := by
  intro K
  have logInf : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have mulpos : 0<(1-ε)*D := mul_pos (sub_pos.mpr es) hD
  have grow : Tendsto K atTop atTop := tendsto_nat_floor_atTop.comp (logInf.const_mul_atTop mulpos)
  have qpos : ∀ᶠ q : ℕ in atTop, 0 < (q:ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq using by exact_mod_cast hq
  have cap : ∀ᶠ q : ℕ in atTop, (K q:ℝ) ≤ D*Real.log q := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq
    have lp := Real.log_nonneg (show 1≤(q:ℝ) by exact_mod_cast hq)
    exact (Nat.floor_le (mul_nonneg mulpos.le lp)).trans (by
      nlinarith [mul_nonneg ep.le (mul_nonneg hD.le lp)])
  have decay (j : ℕ) : Tendsto (fun q : ℕ => (Real.log q)^j/(q:ℝ)) atTop (𝓝 0) := by
    apply (log_power_decay j (by norm_num : (0:ℝ)<1)).congr'
    filter_upwards [qpos] with q hq using by simp [Real.exp_log hq]
  have ratio (j : ℕ) : Tendsto (fun q : ℕ => (K q:ℝ)^j/q) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun q => by positivity) _
      (show Tendsto (fun q : ℕ => D^j*((Real.log q)^j/q)) atTop (𝓝 0) by
        simpa using (decay j).const_mul (D^j))
    filter_upwards [cap] with q hq
    rw [← mul_div_assoc,← mul_pow]
    gcongr
  have blur : Tendsto (fun q : ℕ => (K q:ℝ)/Real.exp (b*Real.log q)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun q => by positivity) _
      (show Tendsto (fun q : ℕ => D*(Real.log q/Real.exp (b*Real.log q))) atTop (𝓝 0) by
        simpa using (log_power_decay 1 bp).const_mul D)
    filter_upwards [cap] with q hq
    rw [← mul_div_assoc]
    gcongr
  have small (f : ℕ → ℝ) (h : Tendsto f atTop (𝓝 0)) : ∀ᶠ q in atTop, f q < ε/16 :=
    h.eventually_lt_const (by positivity)
  have weight := small _ (show Tendsto (fun q : ℕ => H*((2:ℝ)^r+(K q:ℝ)^2)/q) atTop (𝓝 0) by
    simp_rw [mul_div_assoc,add_div]
    simpa only [pow_zero,one_div,one_mul,mul_zero,add_zero,zero_add,div_eq_mul_inv] using
      (((ratio 0).const_mul ((2:ℝ)^r)).add (ratio 2)).const_mul H)
  have mask := small _ ((tendsto_self_mul_const_pow_of_lt_one (sub_nonneg.mpr gs)
    (show 1-γ<1 by linarith)).comp grow)
  have two := small _ (show Tendsto (fun q : ℕ => 2/(q:ℝ)) atTop (𝓝 0) by
    simpa [div_eq_mul_inv] using (ratio 0).const_mul 2)
  have e := (show Tendsto (fun q : ℕ => ε^2*(q:ℝ)) atTop atTop from
    tendsto_natCast_atTop_atTop.const_mul_atTop (sq_pos_of_pos ep)).eventually_gt_atTop 4
  filter_upwards [grow.eventually_ge_atTop 2,eventually_ge_atTop (2:ℕ),small _ (ratio 1),
    blur.eventually_lt_const (by norm_num : (0:ℝ)<1/8),weight,small _ (ratio 2),two,mask,e]
    with q hk hq h1 h2 h3 h4 h5 h6 h7
  simp only [pow_one] at h1
  exact ⟨hk,hq,by linarith,(by
    have := (div_lt_iff₀ (Real.exp_pos _)).mp h2; linarith),h3,h4,h5,h6,h7⟩

/-- An exact elementary Bonferroni bound in the range k/q is small. -/
theorem union_density_lower (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (k:ℝ)*x*(1-k*x) ≤ 1-(1-x)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have bern := one_add_mul_le_pow (show -(2:ℝ)≤ -x by linarith) k
    simp only [← sub_eq_add_neg,mul_neg] at bern
    nlinarith [mul_le_mul_of_nonneg_right bern hx, mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤
        k) (sq_nonneg x)]

end NikodymUniform
