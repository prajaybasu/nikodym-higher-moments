module
public import Mathlib

/-! Nonvanishing of the auxiliary polynomial at a simple root of the defining polynomial. -/
@[expose] public noncomputable section
namespace NikodymUniform
open Polynomial
open scoped BigOperators Polynomial

private def sparseBlock {F : Type*} [Field F] {A B : ℕ} (q : ℕ)
    (c : Fin A → Fin B → F) : F[X] :=
  ∑ i, ∑ j, C (c i j) * X ^ (q * j.val + i.val)

private theorem index_mod {q i : ℕ} (j : ℕ) (hi : i < q) :
    (q * j + i) % q = i := by simp [Nat.add_mod, Nat.mod_eq_of_lt hi]

private theorem sparseIndex_eq {A B q : ℕ} (hq : A ≤ q) (i i' : Fin A) (j j' : Fin B) :
    q * j.val + i.val = q * j'.val + i'.val ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    have hmod := congrArg (· % q) h
    rw [index_mod j.val (i.isLt.trans_le hq), index_mod j'.val (i'.isLt.trans_le hq)] at hmod
    have hi : i = i' := Fin.ext hmod
    have hmul : q * j.val = q * j'.val := by omega
    exact ⟨hi, Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) hmul)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem sparseBlock_coeff {F : Type*} [Field F] {A B q : ℕ} (hq : A ≤ q)
    (c : Fin A → Fin B → F) (i : Fin A) (j : Fin B) :
    (sparseBlock q c).coeff (q * j.val + i.val) = c i j := by
  classical
  simp only [sparseBlock, finsetSum_coeff, coeff_C_mul_X_pow, sparseIndex_eq hq, ite_and]
  simp

private theorem sparseBlock_ne_zero {F : Type*} [Field F] {A B q : ℕ} (hq : A ≤ q)
    {c : Fin A → Fin B → F} (hc : c ≠ 0) : sparseBlock q c ≠ 0 := by
  intro he
  apply hc
  funext i j
  simpa [he] using (sparseBlock_coeff hq c i j).symm

private theorem sparseBlock_mod_lt {F : Type*} [Field F] {A B q : ℕ} (hq : A ≤ q)
    (c : Fin A → Fin B → F) (hn : sparseBlock q c ≠ 0) :
    (sparseBlock q c).natTrailingDegree % q < A := by
  classical
  let n := (sparseBlock q c).natTrailingDegree
  have hc : (sparseBlock q c).coeff n ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hn
  by_contra! h
  apply hc
  simp only [sparseBlock, finsetSum_coeff, coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  suffices hne : n ≠ q * j.val + i.val by simp [hne]
  intro he
  have he' : n % q = i.val := he ▸ index_mod j.val (i.isLt.trans_le hq)
  exact (not_lt_of_ge h) (he' ▸ i.isLt)

/-- The valuation of a nonzero sparse block belongs modulo `q` to `[0,A)`.
Multiplication by the indicated power of a polynomial with a simple zero moves it
into the disjoint interval `[e,e+A)`. -/
theorem stepanov_rank {F : Type*} [Field F] {q A B e : ℕ} {f : F[X]}
    (hf : f.rootMultiplicity 0 = 1) (hAe : A ≤ e) (heq : e + A ≤ q)
    (c₀ c₁ : Fin A → Fin B → F) (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) :
    (∑ i, ∑ j, C (c₀ i j) * X ^ (q * j.val + i.val)) +
      (∑ i, ∑ j, C (c₁ i j) * X ^ (q * j.val + i.val)) * f ^ e ≠ 0 := by
  classical
  change sparseBlock q c₀ + sparseBlock q c₁ * f ^ e ≠ 0
  intro he
  have hq : A ≤ q := by omega
  have hfe : f ≠ 0 := by rintro rfl; simp at hf
  have hfp : f.natTrailingDegree = 1 := by
    rwa [← rootMultiplicity_eq_natTrailingDegree']
  have hpow : (f ^ e).natTrailingDegree = e := by
    clear he hAe heq
    induction e with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, natTrailingDegree_mul (pow_ne_zero _ hfe) hfe, ih, hfp]
  have he' := eq_neg_of_add_eq_zero_left he
  by_cases h₁ : c₁ = 0
  · subst c₁
    have hz : sparseBlock q (0 : Fin A → Fin B → F) = 0 := by simp [sparseBlock]
    exact sparseBlock_ne_zero hq (hc.resolve_right (by simp)) (by simpa [hz] using he)
  have hn₁ := sparseBlock_ne_zero hq h₁
  have hn₀ : sparseBlock q c₀ ≠ 0 := he' ▸ neg_ne_zero.mpr (mul_ne_zero hn₁ (pow_ne_zero _ hfe))
  have hr₀ := sparseBlock_mod_lt hq c₀ hn₀
  have hr₁ := sparseBlock_mod_lt hq c₁ hn₁
  have hval := congrArg Polynomial.natTrailingDegree he'
  rw [natTrailingDegree_neg, natTrailingDegree_mul hn₁ (pow_ne_zero _ hfe), hpow] at hval
  rw [hval, Nat.add_mod, Nat.mod_eq_of_lt (show e < q by omega),
    Nat.mod_eq_of_lt (show (sparseBlock q c₁).natTrailingDegree % q + e < q by omega)] at hr₀
  omega

end NikodymUniform
