module
public import Mathlib

/-! Hasse jet constraints for the split quadratic character sum over a finite field. -/
@[expose] public noncomputable section
namespace NikodymUniform
open Polynomial Finset

variable {F : Type*} [Field F]

/-- Differentiating a power in Hasse order `k` removes at most `k` copies of its base. -/
theorem stepanov_hasse_dvd (f g : F[X]) (e k : ℕ) :
    f ^ (e - k) ∣ hasseDeriv k (g * f ^ e) := by
  induction e generalizing k with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, hasseDeriv_mul]
    apply Finset.dvd_sum
    intro ij hij
    have hs : ij.1 + ij.2 = k := by simpa using hij
    rcases ij with ⟨a, b⟩
    change a + b = k at hs
    by_cases hb : b = 0
    · subst b
      simp only [add_zero] at hs
      subst k
      simp only [hasseDeriv_zero', mul_comm _ f]
      obtain ⟨h, hh⟩ := ih a
      rw [hh, ← mul_assoc, ← pow_succ']
      exact dvd_mul_of_dvd_left (pow_dvd_pow f (by omega)) _
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow f (by omega)).trans (ih a)) _

/-- A cleared jet keeps degree `i + k deg f`, independently of the exponent `e`. -/
theorem stepanov_jet_exists (f : F[X]) (hf : f ≠ 0) (i e k : ℕ) :
    ∃ u : F[X], u.natDegree ≤ i + k * f.natDegree ∧
      f ^ k * hasseDeriv k (X ^ i * f ^ e) = f ^ e * u := by
  obtain ⟨v, hv⟩ := stepanov_hasse_dvd f (X ^ i) e k
  by_cases he : k ≤ e
  · refine ⟨v, ?_, ?_⟩
    · by_cases h : v = 0
      · simp [h]
      have hdeg := (natDegree_hasseDeriv_le (X ^ i * f ^ e) k).trans
        (Nat.sub_le (X ^ i * f ^ e).natDegree k)
      rw [hv, natDegree_mul (pow_ne_zero _ hf) h, natDegree_pow,
        natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hf), natDegree_X_pow,
        natDegree_pow] at hdeg
      rw [Nat.sub_mul] at hdeg
      have := Nat.mul_le_mul_right f.natDegree he
      omega
    · rw [hv, ← mul_assoc, ← pow_add, Nat.add_sub_of_le he]
  · let v := f ^ (k - e) * hasseDeriv k (X ^ i * f ^ e)
    refine ⟨v, ?_, ?_⟩
    · have h₁ := natDegree_mul_le (p := f ^ (k - e)) (q := hasseDeriv k (X ^ i * f ^ e))
      have h₂ := (natDegree_hasseDeriv_le (X ^ i * f ^ e) k).trans
        (Nat.sub_le (X ^ i * f ^ e).natDegree k)
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hf),
        natDegree_X_pow, natDegree_pow] at h₂
      rw [natDegree_pow, Nat.sub_mul] at h₁
      have := Nat.mul_le_mul_right f.natDegree (Nat.le_of_not_ge he)
      dsimp [v]
      omega
    · dsimp [v]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_not_ge he)]

/-- Linear algebra supplies a nonzero dependence if the coefficient box is wider than the
total number of jet coefficients. -/
theorem stepanov_polynomial_kernel {I : Type*} [Fintype I] {D L : ℕ}
    (v : I → Fin D → F[X]) (hdeg : ∀ i k, (v i k).natDegree < L)
    (hdim : D * L < Fintype.card I) :
    ∃ c : I → F, (∃ i, c i ≠ 0) ∧ ∀ k, ∑ i, c i • v i k = 0 := by
  classical
  let w (i : I) (z : Fin D × Fin L) := (v i z.1).coeff z.2
  have h : ¬LinearIndependent F w := by
    intro hw
    have := hw.fintype_card_le_finrank
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at this
    omega
  obtain ⟨c, hc, hn⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨c, hn, fun k ↦ ?_⟩
  ext j
  simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_zero]
  by_cases hj : j < L
  · have hkj := congrFun hc (k, ⟨j, hj⟩)
    simpa [w, Finset.sum_apply] using hkj
  · apply Finset.sum_eq_zero
    intro i _
    rw [coeff_eq_zero_of_natDegree_lt ((hdeg i k).trans_le (by omega)), mul_zero]

/-- Frobenius powers are constant modulo order `q` in the Taylor expansion at a rational point. -/
theorem stepanov_frozen_coeff [Fintype F] (x : F) (g : F[X]) {k : ℕ}
    (hk : k < Fintype.card F) (j : ℕ) :
    (taylor x (X ^ (Fintype.card F * j) * g)).coeff k =
      x ^ j * (taylor x g).coeff k := by
  let q := Fintype.card F
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  let : Fact (Nat.Prime (ringChar F)) := ⟨hp⟩
  have frob : (X + C x : F[X]) ^ q = X ^ q + C x := by
    change (X + C x : F[X]) ^ Fintype.card F = X ^ Fintype.card F + C x
    rw [hn, add_pow_char_pow, ← map_pow, ← hn, FiniteField.pow_card]
  have hdiv : (X : F[X]) ^ q ∣ (X ^ q + C x) ^ j - (C x) ^ j := by
    have h := sub_dvd_pow_sub_pow ((X : F[X]) ^ q + C x) (C x) j
    rwa [show (X : F[X]) ^ q + C x - C x = X ^ q by abel] at h
  have hd := dvd_mul_of_dvd_left hdiv (taylor x g)
  rw [sub_mul] at hd
  have hz := X_pow_dvd_iff.mp hd k hk
  rw [coeff_sub, sub_eq_zero, ← map_pow, coeff_C_mul] at hz
  change (taylor x (X ^ (q * j) * g)).coeff k = _
  rw [taylor_mul, taylor_X_pow, pow_mul, frob]
  exact hz

/-- The Stepanov auxiliary coefficients annihilate all jets of order below `D` at the
nonzero `e`-th roots of unity in the value set of `f`. -/
theorem stepanov_auxiliary [Fintype F] (f : F[X]) (hf : f ≠ 0) (A B D e : ℕ)
    (hD : D ≤ Fintype.card F)
    (hdim : D * (A + B + D * f.natDegree) < 2 * A * B) :
    ∃ c₀ c₁ : Fin A → Fin B → F, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      ∀ x : F, f.eval x ≠ 0 → f.eval x ^ e = 1 →
        (X - C x) ^ D ∣
          (∑ i, ∑ j, C (c₀ i j) * X ^ (Fintype.card F * j.val + i.val)) +
          (∑ i, ∑ j, C (c₁ i j) * X ^ (Fintype.card F * j.val + i.val)) * f ^ e := by
  classical
  let I := (Fin A × Fin B) ⊕ (Fin A × Fin B)
  let ix : I → Fin A := Sum.elim Prod.fst Prod.fst
  let jx : I → Fin B := Sum.elim Prod.snd Prod.snd
  let ex : I → ℕ := Sum.elim (fun _ ↦ 0) (fun _ ↦ e)
  choose u hdeg hid using fun (i : I) (k : Fin D) ↦
    stepanov_jet_exists f hf (ix i).val (ex i) k.val
  let v (i : I) (k : Fin D) : F[X] := X ^ (jx i).val * u i k
  have hv (i : I) (k : Fin D) : (v i k).natDegree < A + B + D * f.natDegree := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    have := hdeg i k
    have := (ix i).isLt
    have := (jx i).isLt
    have := Nat.mul_le_mul_right f.natDegree k.isLt.le
    omega
  have hd : D * (A + B + D * f.natDegree) < Fintype.card I := by
    simpa [I, two_mul, Nat.add_mul] using hdim
  obtain ⟨c, ⟨w, hw⟩, hc⟩ := stepanov_polynomial_kernel v hv hd
  let c₀ (i : Fin A) (j : Fin B) := c (.inl (i, j))
  let c₁ (i : Fin A) (j : Fin B) := c (.inr (i, j))
  refine ⟨c₀, c₁, ?_, ?_⟩
  · cases w with
    | inl w => exact Or.inl fun h ↦ hw (congrFun (congrFun h w.1) w.2)
    | inr w => exact Or.inr fun h ↦ hw (congrFun (congrFun h w.1) w.2)
  intro x hx hex
  let g (i : I) : F[X] :=
    X ^ (Fintype.card F * (jx i).val) * (X ^ (ix i).val * f ^ ex i)
  have hg : (∑ i : I, c i • g i) =
      (∑ i, ∑ j, C (c₀ i j) * X ^ (Fintype.card F * j.val + i.val)) +
      (∑ i, ∑ j, C (c₁ i j) * X ^ (Fintype.card F * j.val + i.val)) * f ^ e := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [c₀, c₁, g, ex, ix, jx, Polynomial.smul_eq_C_mul, pow_add, mul_assoc,
      Finset.sum_mul]
  rw [← hg]
  have hz : X ^ D ∣ taylor x (∑ i : I, c i • g i) := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    let l : Fin D := ⟨k, hk⟩
    have hterm (i : I) :
        f.eval x ^ k * (taylor x (g i)).coeff k = (v i l).eval x := by
      have hy : f.eval x ^ ex i = 1 := by cases i <;> simp [ex, hex]
      have h := congrArg (eval x) (hid i l)
      simp only [eval_mul, eval_pow, hy, one_mul] at h
      rw [show g i = _ from rfl, stepanov_frozen_coeff x _ (hk.trans_le hD),
        taylor_coeff]
      simp only [v, eval_mul, eval_pow, eval_X]
      change _ = x ^ _ * (u i l).eval x
      rw [← h]
      ring
    have hvx := congrArg (eval x) (hc l)
    simp only [eval_finsetSum, Polynomial.smul_eq_C_mul, eval_mul, eval_C, eval_zero] at hvx
    apply (mul_eq_zero.mp (show f.eval x ^ k * _ = 0 from ?_)).resolve_left (pow_ne_zero _ hx)
    simp only [map_sum, map_smul, finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      Finset.mul_sum]
    simpa only [mul_left_comm (f.eval x ^ k), hterm] using hvx
  exact (by simpa [taylor_taylor, sub_eq_add_neg] using
    (map_dvd (taylorAlgHom (-x)) hz))

end NikodymUniform
