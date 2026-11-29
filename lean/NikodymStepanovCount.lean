module
public import Mathlib

/-! Degree-budget point count for Stepanov's auxiliary polynomial. -/
@[expose] public noncomputable section
namespace NikodymUniform
open Finset Polynomial

/-- Distinct centres consume disjoint parts of the root multiset. -/
theorem stepanov_root_budget {F : Type*} [Field F]
    (H : Finset F) {R : F[X]} (hr : R ≠ 0) (D : ℕ)
    (h : ∀ x ∈ H, (X - C x) ^ D ∣ R) : D * H.card ≤ R.natDegree := by
  classical
  calc
    D * H.card = ∑ _x ∈ H, D := by simp [mul_comm]
    _ ≤ ∑ x ∈ H, R.roots.count x := by
      apply sum_le_sum
      intro x hx
      rw [count_roots]
      exact (le_rootMultiplicity_iff hr).mpr (h x hx)
    _ ≤ ∑ x ∈ H ∪ R.roots.toFinset, R.roots.count x := by
      exact sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := R.roots.toFinset)) (by simp)
    _ = R.roots.card := Multiset.sum_count_eq_card (by simp +contextual)
    _ ≤ R.natDegree := card_roots' R

/-- The frozen block has largest exponent at most A + qB. -/
theorem stepanov_block_degree {F : Type*} [Field F] (A B q : ℕ)
    (c : Fin A → Fin B → F) :
    (∑ i, ∑ j, C (c i j) * X ^ (q * j.val + i.val)).natDegree ≤ A + q * B := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  calc
    _ ≤ q * j.val + i.val := by
      exact (natDegree_C_mul_le _ _).trans (by simp)
    _ ≤ A + q * B := by
      simpa [add_comm] using Nat.add_le_add (Nat.mul_le_mul_left q j.isLt.le) i.isLt.le

/-- The two Frobenius blocks pay for one half-power of the polynomial. -/
theorem stepanov_degree {F : Type*} [Field F] (f : F[X]) (A B q e : ℕ)
    (c₀ c₁ : Fin A → Fin B → F) :
    ((∑ i, ∑ j, C (c₀ i j) * X ^ (q * j.val + i.val)) +
      (∑ i, ∑ j, C (c₁ i j) * X ^ (q * j.val + i.val)) * f ^ e).natDegree ≤
      A + q * B + e * f.natDegree := by
  apply natDegree_add_le_of_degree_le
  · exact (stepanov_block_degree A B q c₀).trans (Nat.le_add_right _ _)
  · exact (natDegree_mul_le.trans (Nat.add_le_add (stepanov_block_degree A B q c₁)
      (natDegree_pow_le ..)))

/-- With q large, choose jet multiplicity 2n and B just above n.
The excess in B pays for all the Hasse derivative conditions. -/
theorem stepanov_parameters {q m : ℕ} (hq : 64 ≤ q) :
    let n := q.sqrt / 4
    let A := q / 2
    let B := n + 2 * m + 2
    0 < n ∧ 2 * n ≤ q ∧ 2 * n * (A + B + 2 * n * m) < 2 * A * B ∧
      Real.sqrt (q : ℝ) ≤ 8 * (n : ℝ) := by
  dsimp only
  let n := q.sqrt / 4
  have hn : 1 ≤ n := by
    have hs : 8 ≤ q.sqrt := Nat.le_sqrt.mpr (by omega)
    dsimp [n]; omega
  have hs : 4 * n ≤ q.sqrt := by dsimp [n]; omega
  have hsq : (4 * n)^2 ≤ q := (Nat.pow_le_pow_left hs 2).trans (Nat.sqrt_le' q)
  have n2 : n ≤ n^2 := by nlinarith [Nat.mul_le_mul_left n hn]
  have h16 : 16 * n^2 ≤ q := by nlinarith only [hsq]
  have ha : 7 * n^2 ≤ q / 2 := by omega
  have haj : 7 * n^2 * m ≤ (q / 2) * m := Nat.mul_le_mul_right m ha
  have nj : n * m ≤ n^2 * m := Nat.mul_le_mul_right m n2
  have hs' : q.sqrt + 1 ≤ 8 * n := by dsimp [n] at *; omega
  have hsu : q ≤ (8 * n)^2 := (Nat.lt_succ_sqrt' q).le.trans (Nat.pow_le_pow_left hs' 2)
  refine ⟨hn, by change 2*n ≤ q; omega, ?_, ?_⟩
  · change 2*n*(q/2+(n+2*m+2)+2*n*m) < 2*(q/2)*(n+2*m+2)
    nlinarith
  · apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · exact_mod_cast hsu

/-- Convert the degree budget into an upper bound for a single character sign. -/
theorem stepanov_fibre_error {q m H : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hc : H ≤ q)
    (h : 64 ≤ q → 2 * (q.sqrt / 4) * H ≤
      q / 2 + q * (q.sqrt / 4 + 2 * m + 2) + (q / 2) * m) :
    2 * (H : ℝ) + m - q ≤ (128 * m : ℝ) * Real.sqrt q := by
  have hs := Real.sq_sqrt (show 0 ≤ (q : ℝ) by positivity)
  have h1 : 1 ≤ Real.sqrt (q : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  have mr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have mm : (m : ℝ) ≤ m * Real.sqrt q := le_mul_of_one_le_right (by positivity) h1
  by_cases large : 64 ≤ q
  · let n := q.sqrt / 4
    obtain ⟨np, _, _, ns⟩ := stepanov_parameters (m := m) large
    have np' : (0 : ℝ) < n := by exact_mod_cast np
    have h' : 2 * (n : ℝ) * H ≤ (q : ℝ) + q * ((n : ℝ) + 2*m + 2) + q*m := by
      exact_mod_cast (h large).trans (Nat.add_le_add
        (Nat.add_le_add_right (Nat.div_le_self q 2) _)
        (Nat.mul_le_mul_right m (Nat.div_le_self q 2)))
    have ns' : (q : ℝ) ≤ 8 * n * Real.sqrt q := by
      nlinarith [mul_le_mul_of_nonneg_right ns (Real.sqrt_nonneg (q : ℝ))]
    have q' : (q : ℝ) * m ≤ 8 * n * Real.sqrt q * m :=
      mul_le_mul_of_nonneg_right ns' (by positivity)
    have nsm : (n : ℝ) * Real.sqrt q ≤ n * Real.sqrt q * m :=
      le_mul_of_one_le_right (by positivity) mr
    have nm : (n : ℝ) * m ≤ n * (m * Real.sqrt q) := by gcongr
    apply le_of_mul_le_mul_left ?_ np'
    nlinarith
  · have small : (q : ℝ) ≤ 64 := by exact_mod_cast (by omega : q ≤ 64)
    have hH : (H : ℝ) ≤ q := by exact_mod_cast hc
    linarith

end NikodymUniform
