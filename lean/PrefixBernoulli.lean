import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace PrefixBernoulli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bit (b : Bool) : ℝ := if b then 1 else 0

def weight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Freeze the revealed coordinates and retain each unrevealed Bernoulli law. -/
def coordinate (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (i : ι) (b : Bool) : ℝ :=
  if i ∈ s then (if b = a i then 1 else 0) else weight (p i) b

def kernel (p : ι → ℝ) (s : Finset ι) (a x : ι → Bool) : ℝ :=
  ∏ i, coordinate p s a i (x i)

def mean (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (i : ι) : ℝ :=
  if i ∈ s then bit (a i) else p i

omit [Fintype ι] in
theorem coordinate_sum (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (i : ι) :
    ∑ b : Bool, coordinate p s a i b = 1 := by
  by_cases h : i ∈ s
  · cases ha : a i <;> simp [coordinate, h, ha]
  · simp [coordinate, h, weight]

omit [Fintype ι] in
theorem coordinate_bit_sum (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (i : ι) :
    ∑ b : Bool, coordinate p s a i b * bit b = mean p s a i := by
  by_cases h : i ∈ s
  · cases ha : a i <;> simp [coordinate, mean, bit, h, ha]
  · simp [coordinate, mean, bit, weight, h]

theorem kernel_nonneg (p : ι → ℝ) (s : Finset ι) (a x : ι → Bool)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) : 0 ≤ kernel p s a x := by
  unfold kernel
  apply Finset.prod_nonneg
  intro i _
  by_cases hi : i ∈ s
  · simp only [coordinate, hi, ite_true]
    split <;> norm_num
  · cases x i
    · simp [coordinate, hi, weight, sub_nonneg.mpr (h1 i)]
    · simp [coordinate, hi, weight, h0 i]

theorem kernel_sum (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) :
    ∑ x : ι → Bool, kernel p s a x = 1 := by
  unfold kernel
  rw [← Fintype.prod_sum]
  simp only [coordinate_sum, Finset.prod_const_one]

/-- Every square-free product of coordinate indicators has a factorized moment. -/
theorem kernel_moment (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (t : Finset ι) :
    ∑ x : ι → Bool, kernel p s a x * ∏ i ∈ t, bit (x i) =
      ∏ i ∈ t, mean p s a i := by
  have expand (f : ι → ℝ) :
      (∏ i, if i ∈ t then f i else 1) = ∏ i ∈ t, f i := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp only [kernel, ← expand, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    coordinate p s a i b * (if i ∈ t then bit b else 1))]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ t
  · simp only [hi, ite_true, coordinate_bit_sum]
  · simp only [hi, ite_false, mul_one, coordinate_sum]

theorem kernel_single (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (i : ι) :
    ∑ x : ι → Bool, kernel p s a x * bit (x i) = mean p s a i := by
  simpa using kernel_moment p s a {i}

theorem kernel_pair (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) {i j : ι} (h : i ≠ j) :
    ∑ x : ι → Bool, kernel p s a x * (bit (x i) * bit (x j)) =
      mean p s a i * mean p s a j := by
  simpa [Finset.prod_insert, h] using kernel_moment p s a {i, j}


def law (p : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, weight (p i) (x i)

abbrev agrees (s : Finset ι) (a x : ι → Bool) : Prop :=
  ∀ i ∈ s, x i = a i

def prefixMass (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) : ℝ :=
  ∏ i, if i ∈ s then weight (p i) (a i) else 1

theorem law_restrict (p : ι → ℝ) (s : Finset ι) (a x : ι → Bool) :
    (if agrees s a x then law p x else 0) = prefixMass p s a * kernel p s a x := by
  classical
  unfold prefixMass kernel
  rw [← Finset.prod_mul_distrib]
  by_cases h : agrees s a x
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · simp [coordinate, hi, h i hi]
    · simp [coordinate, hi]
  · rw [ite_eq_right h]
    unfold agrees at h
    push Not at h
    obtain ⟨i, hi, hxi⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [coordinate, hi, hxi]

theorem prefixMass_eq_sum (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) :
    ∑ x : ι → Bool, (if agrees s a x then law p x else 0) = prefixMass p s a := by
  classical
  simp_rw [law_restrict, ← Finset.mul_sum, kernel_sum, mul_one]

/-- On each positive-mass prefix atom the kernel computes actual conditional means. -/
theorem conditional_expectation (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (f : (ι → Bool) → ℝ) (hp : prefixMass p s a ≠ 0) :
    (∑ x : ι → Bool, (if agrees s a x then law p x else 0) * f x) /
        prefixMass p s a =
      ∑ x : ι → Bool, kernel p s a x * f x := by
  classical
  simp_rw [law_restrict, mul_assoc, ← Finset.mul_sum]
  field_simp

/-- The mixed moment used by two sums over disjoint sets of endpoints. -/
theorem kernel_disjoint_sums (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (u v : Finset ι) (h : Disjoint u v) :
    ∑ x : ι → Bool, kernel p s a x *
      ((∑ i ∈ u, bit (x i)) * (∑ j ∈ v, bit (x j))) =
      (∑ i ∈ u, mean p s a i) * (∑ j ∈ v, mean p s a j) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i ∈ u, ∑ j ∈ v, ∑ x : ι → Bool, kernel p s a x * (bit (x i) * bit (x j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply kernel_pair
      rintro rfl
      exact Finset.disjoint_left.mp h hi hj

/-- The conditional product moment for disjoint endpoint sets on a prefix atom. -/
theorem conditional_disjoint_sums (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (u v : Finset ι) (h : Disjoint u v) (hp : prefixMass p s a ≠ 0) :
    (∑ x : ι → Bool, (if agrees s a x then law p x else 0) *
      ((∑ i ∈ u, bit (x i)) * (∑ j ∈ v, bit (x j)))) / prefixMass p s a =
      (∑ i ∈ u, mean p s a i) * (∑ j ∈ v, mean p s a j) := by
  rw [conditional_expectation _ _ _ _ hp]
  exact kernel_disjoint_sums p s a u v h

/-- The conditional mean of a single endpoint sum on a prefix atom. -/
theorem conditional_sum (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (u : Finset ι) (hp : prefixMass p s a ≠ 0) :
    (∑ x : ι → Bool, (if agrees s a x then law p x else 0) *
      (∑ i ∈ u, bit (x i))) / prefixMass p s a = ∑ i ∈ u, mean p s a i := by
  rw [conditional_expectation _ _ _ _ hp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact kernel_single p s a i

omit [Fintype ι] in
/-- Apply after computing the conditional expectation, on a fixed realization. -/
theorem mean_le_final (p : ι → ℝ) (s P : Finset ι) (a : ι → Bool)
    (h0 : ∀ i, 0 ≤ p i) (hP : ∀ i ∈ s, a i = true → i ∈ P) (i : ι) :
    mean p s a i ≤ (if i ∈ P then 1 else 0) + p i := by
  by_cases hs : i ∈ s
  · cases hi : a i
    · simp [mean, hs, bit, hi]
      split <;> linarith [h0 i]
    · simp [mean, hs, bit, hi, hP i hs hi, h0 i]
  · simp [mean, hs]
    split <;> linarith

end PrefixBernoulli

