module
public import NikodymFinite
public import NikodymSplitEstimate

@[expose] public noncomputable section
namespace NikodymUniform
open Finset Filter
open scoped BigOperators Topology

/-- The uniform random-quadric Nikodym bound. The threshold depends on
the dimension and the coefficient loss, before the field is chosen. -/
theorem nikodym_uniform (d : ℕ) (hd : 3 ≤ d) (η : ℝ) (hη : 0 < η) :
    ∃ q₀ : ℕ, ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
      Odd (Fintype.card F) → q₀ ≤ Fintype.card F →
      ∃ N : Finset (Fin d → F), IsNikodym d (N : Set (Fin d → F)) ∧
        (N.card:ℝ) ≤ (Fintype.card F:ℝ)^d -
          (((d-1:ℕ):ℝ)/Real.log 2-η)*(Fintype.card F:ℝ)^(d-1)*Real.log (Fintype.card F) := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
  have hm : 2 ≤ m := by omega
  let D := (m:ℝ)/Real.log 2
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have Dp : 0<D := div_pos (by exact_mod_cast (show 0 < m by omega)) lp
  obtain ⟨ε,ep,es,q₁,coef⟩ := coefficient_threshold D η Dp hη
  have es1 : ε<1 := by linarith
  let b := ε*m
  have bp : 0<b := mul_pos ep (by exact_mod_cast (show 0 < m by omega))
  obtain ⟨r,hr⟩ := exists_nat_gt (2/b)
  have br : 2≤b*(r:ℝ) := by have := (div_lt_iff₀ bp).mp hr; linarith
  obtain ⟨C,cp,mom⟩ := higher_central_moments r D Dp.le
  obtain ⟨l,hl⟩ := exists_nat_gt (2/ε)
  have ll : (0:ℝ)<l := (by positivity : (0:ℝ)<2/ε).trans hl
  let : NeZero l := ⟨by exact_mod_cast ll.ne'⟩
  let G : Finset (Fin l) := {0}
  let γ := (G.card:ℝ)/Fintype.card (Fin l)
  have gamma_eq : γ = 1/(l:ℝ) := by simp [γ,G]
  have gp : 0<γ := by rw [gamma_eq]; positivity
  have small : γ≤ε/2 := by
    rw [gamma_eq,div_le_iff₀ ll]
    have := (div_lt_iff₀ ep).mp hl; linarith
  let H := C*2^(2*r)
  obtain ⟨q₂,hq₂⟩ := eventually_atTop.mp (eventually_budget (H:=H) Dp ep es1 bp gp (by linarith) r)
  refine ⟨max q₁ q₂,?_⟩
  intro F _ _ _ odd qmin
  have weil := splitCharacterEstimate F
  let q : ℝ := Fintype.card F
  let V := Fin (m+1) → F
  let : Finite (Module.Dual F V) := Finite.of_injective (fun a : Module.Dual F V => (a : V → F))
    DFunLike.coe_injective
  let : Fintype (Module.Dual F V) := Fintype.ofFinite _
  let : Finite (QuadraticForm F V) := Finite.of_injective (fun a : QuadraticForm F V => (a : V →
      F))
    DFunLike.coe_injective
  let : Fintype (QuadraticForm F V) := Fintype.ofFinite _
  let : Fintype (Projectivization F V) := Fintype.ofFinite _
  let M : ℝ := Fintype.card (Projectivization F V)
  let K := ⌊(1-ε)*D*Real.log q⌋₊
  obtain ⟨hK,qh,sparse,cut,weight,pairs,two,mask,large⟩ :=
    hq₂ (Fintype.card F) ((le_max_right _ _).trans qmin)
  change 2≤K at hK
  have q₂r : 2≤q := by dsimp [q]; exact_mod_cast qh
  have qp : 0<q := by linarith
  have q1 : 1≤q := by linarith
  have pop : q^m≤M := directions_lower F _
  have mp : 0<M := (pow_pos qp _).trans_le pop
  let : Nonempty (Projectivization F V) :=
      Fintype.card_pos_iff.mp (by dsimp [M] at mp; exact_mod_cast mp)
  have Kcap : (K:ℝ) ≤ (1-ε)*D*Real.log q := Nat.floor_le
    (mul_nonneg (mul_nonneg (by linarith) Dp.le) (Real.log_nonneg q1))
  have lk : (K : ℝ) ≤ D * Real.log q :=
      Kcap.trans (by nlinarith [mul_nonneg ep.le (mul_nonneg Dp.le (Real.log_nonneg q1))])
  change (K:ℝ)/q≤ε/2 at sparse
  have kq : 2*(K:ℝ)≤q := by
    have := (div_le_iff₀ qp).mp sparse
    nlinarith [mul_le_mul_of_nonneg_right es1.le qp.le]
  have klog : (K:ℝ)*Real.log 2 ≤ (1-ε)*m*Real.log q := by
    have := mul_le_mul_of_nonneg_right Kcap lp.le
    dsimp [D] at this; field_simp at this ⊢; linarith
  let mean (j : ℕ) := M*((q-1)/(2*q))^j
  have lo (j : ℕ) (hj : j≤K) : Real.exp (b*Real.log q)/2 ≤ mean j :=
    direction_mean_lower m j q1 pop (by
        have h : (j:ℝ) ≤ K := by exact_mod_cast hj
        linarith)
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp.le).trans klog)
  change 4*(K:ℝ)≤Real.exp (b*Real.log q)/2 at cut
  have floorpos (j : ℕ) (hj : j≤K) : 1 ≤ mean j := by
    have := cut.trans (lo j hj); have : (2:ℝ)≤K := by exact_mod_cast hK
    linarith
  have qsq : q^2≤M := (pow_le_pow_right₀ q1 hm).trans pop
  have standardized (j : ℕ) (hj : j≤K) (jp : 1≤j) :
      momentRatio F V j r (mean j) ≤ H*(2^r+(K:ℝ)^2)/q^2 := by
    apply normalize_direction_moment r j K qp mp (by linarith [floorpos j hj]) cp.le
      qsq (mean_power_lower r q1 br (lo j hj)) hj
    exact mom F V weil odd j jp ((by exact_mod_cast hj : (j:ℝ)≤K).trans lk) (floorpos j hj)
  have reduced (j : ℕ) (hj : j≤K) (jp : 1≤j) : q*momentRatio F V j r (mean j)<ε/16 := by
    have h := mul_le_mul_of_nonneg_left (standardized j hj jp) qp.le
    have eqn : q*(H*(2^r+(K:ℝ)^2)/q^2)=H*(2^r+(K:ℝ)^2)/q := by field_simp
    exact (h.trans_eq eqn).trans_lt weight
  have four : (4:F)≠0 := by
    have hc : ringChar F ≠ 2 := by
      intro eq
      have even := FiniteField.even_card_of_char_two eq
      obtain ⟨t,ht⟩ := odd; omega
    have tw : (2:F) ≠ 0 := by
      intro eq
      have dvd := (ringChar.spec F 2).mp (by simpa using eq)
      have h := (Nat.dvd_prime Nat.prime_two).mp dvd
      rcases h with h|h
      · exact (CharP.ringChar_ne_one (R:=F)) h
      · exact hc h
    rw [show (4:F)=(2:F)*2 by norm_num]
    exact mul_ne_zero tw tw
  have origin : q*(𝔼 draw : (Fin K → AffineQuad F V) × (V → Fin l),
      if failsAtOrigin draw.1 draw.2 G then (1:ℝ) else 0)<ε/2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show K≠0 by omega)
    have eqK : k+1=K := hk.symm
    have full := origin_failure_budget (V:=V) (k:=k) (r:=r) (n:=K) (μ:=mean K)
      (ν:=mean k) four G (by linarith [floorpos K le_rfl]) (by omega) (cut.trans (lo k (by omega)))
    rw [eqK] at full
    exact scaled_origin_small K q1 ep (by linarith) (reduced K le_rfl (by omega))
      (reduced k (by omega) (by omega)) two mask pairs (momentRatio_nonneg k r _) full
  obtain ⟨N,hn,size⟩ := repair_from_origin_small (F:=F) G ε hm (by omega : 1≤K)
    ep es q q₂r small sparse large origin rfl
  refine ⟨N,hn,?_⟩
  have coeff := coef (Fintype.card F) ((le_max_left _ _).trans qmin)
  change (D-η)*Real.log q ≤ (1-ε)*(1-2*ε)*K at coeff
  simp only [Nat.succ_sub_one]
  change (N.card:ℝ) ≤ q^(m+1)-(D-η)*q^m*Real.log q
  nlinarith [mul_le_mul_of_nonneg_right coeff (pow_nonneg qp.le m)]

end NikodymUniform
