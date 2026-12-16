import BernoulliDoobExposure

open PrefixBernoulli BernoulliDoobExposure
open scoped BigOperators

namespace PrefixQuadraticCost

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def quadratic (A : ι → ι → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * (z i * z j)

theorem expectation_quadratic (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (A : ι → ι → ℝ) (hdiag : ∀ i, A i i = 0) :
    expectation p s a (fun x => quadratic A (fun i => bit (x i))) =
      quadratic A (mean p s a) := by
  unfold expectation quadratic
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [hdiag]
  · simp_rw [show ∀ x : ι → Bool,
      kernel p s a x * (A i j * (bit (x i) * bit (x j))) =
        A i j * (kernel p s a x * (bit (x i) * bit (x j))) from fun _ => by ring,
      ← Finset.mul_sum, kernel_pair p s a hij]

/-- Evaluate the conditional quadratic cost before bounding all prefixes by
the same realized set of exposed positive bits. -/
theorem expectation_quadratic_le_of_selected (p : ι → ℝ) (s P : Finset ι) (a : ι → Bool)
    (A : ι → ι → ℝ) (hdiag : ∀ i, A i i = 0) (hA : ∀ i j, 0 ≤ A i j)
    (hp : ∀ i, 0 ≤ p i) (hP : ∀ i ∈ s, a i = true → i ∈ P) :
    expectation p s a (fun x => quadratic A (fun i => bit (x i))) ≤
      quadratic A (fun i => (if i ∈ P then 1 else 0) + p i) := by
  rw [expectation_quadratic p s a A hdiag]
  unfold quadratic
  have hm (i : ι) : 0 ≤ mean p s a i := by
    by_cases hi : i ∈ s
    · cases ha : a i <;> simp [mean, hi, bit, ha]
    · simpa [mean, hi] using hp i
  have hle := mean_le_final p s P a hp hP
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hle i) (hle j) (hm j) ((hm i).trans (hle i))) (hA i j)

theorem quadratic_add_input (A : ι → ι → ℝ) (x y : ι → ℝ) :
    quadratic A (fun i => x i + y i) = quadratic A x +
      (∑ i, ∑ j, A i j * (x i * y j + y i * x j)) + quadratic A y := by
  unfold quadratic
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Mixed costs can be charged once per selected coordinate, using the row
and column bounds already available for the round tail. -/
theorem mixed_selected_le (A : ι → ι → ℝ) (p : ι → ℝ) (P : Finset ι) (R C : ℝ)
    (hR : ∀ i, (∑ j, p j * A i j) ≤ R) (hC : ∀ j, (∑ i, p i * A i j) ≤ C) :
    let x : ι → ℝ := fun i => if i ∈ P then 1 else 0
    (∑ i, ∑ j, A i j * (x i * p j + p i * x j)) ≤ (P.card : ℝ) * (R + C) := by
  intro x
  have hmix : (∑ i, ∑ j, A i j * (x i * p j + p i * x j)) =
      (∑ i ∈ P, ∑ j, p j * A i j) + (∑ j ∈ P, ∑ i, p i * A i j) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [show ∀ i j, A i j * (x i * p j) = x i * (p j * A i j) from fun _ _ => by ring,
        ← Finset.mul_sum]
      simp only [x, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [Finset.sum_comm]
      simp_rw [show ∀ i j, A i j * (p i * x j) = x j * (p i * A i j) from fun _ _ => by ring,
        ← Finset.mul_sum]
      simp only [x, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hmix, mul_add]
  apply add_le_add
  · simpa using (Finset.sum_le_sum fun i (_ : i ∈ P) => hR i)
  · simpa using (Finset.sum_le_sum fun j (_ : j ∈ P) => hC j)

theorem expectation_linear_le_of_selected (p : ι → ℝ) (s P : Finset ι) (a : ι → Bool)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i)
    (hP : ∀ i ∈ s, a i = true → i ∈ P) :
    expectation p s a (fun x => ∑ i, c i * bit (x i)) ≤
      (∑ i ∈ P, c i) + ∑ i, c i * p i := by
  unfold expectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, c i * mean p s a i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← kernel_single p s a i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ i, c i * ((if i ∈ P then 1 else 0) + p i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mean_le_final p s P a hp hP i) (hc i)
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one, ← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

end PrefixQuadraticCost
