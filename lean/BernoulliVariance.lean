import PrefixBernoulli
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open PrefixBernoulli

namespace BernoulliVariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The stopped increment over a fixed prefix atom. The active flag and
the difference coefficient are fixed before the current bit is revealed. -/
def increment (active : Bool) (p gap : ℝ) (b : Bool) : ℝ :=
  if active then (bit b - p) * gap else 0

theorem conditional_moments (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (i : ι) (hi : i ∉ s) (active : Bool) (gap : ℝ) :
    (∑ x : ι → Bool, kernel p s a x * increment active (p i) gap (x i)) = 0 ∧
    (∑ x : ι → Bool, kernel p s a x * (increment active (p i) gap (x i)) ^ 2) =
      (if active then p i * (1 - p i) * gap ^ 2 else 0) := by
  cases active
  · simp [increment]
  simp only [increment, ite_true]
  have hmean : ∑ x : ι → Bool, kernel p s a x * bit (x i) = p i := by
    simpa [mean, hi] using kernel_single p s a i
  constructor
  · simp_rw [← mul_assoc, mul_sub]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean,
      kernel_sum, one_mul, sub_self, zero_mul]
  · have hbit (b : Bool) : bit b ^ 2 = bit b := by cases b <;> simp [bit]
    calc
      _ = ∑ x : ι → Bool,
          (kernel p s a x * bit (x i) * (1 - 2 * p i) +
            kernel p s a x * (p i) ^ 2) * gap ^ 2 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_pow, sub_sq, hbit]
        ring
      _ = _ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, hmean,
          ← Finset.sum_mul, kernel_sum, one_mul]
        ring

/-- On a positive-mass prefix atom the two kernel moments are precisely
the conditional mean and conditional second moment under the product law. -/
theorem actual_conditional_moments
    (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (i : ι) (hi : i ∉ s)
    (active : Bool) (gap : ℝ) (hmass : prefixMass p s a ≠ 0) :
    ((∑ x : ι → Bool, (if agrees s a x then law p x else 0) *
      increment active (p i) gap (x i)) / prefixMass p s a = 0) ∧
    ((∑ x : ι → Bool, (if agrees s a x then law p x else 0) *
      (increment active (p i) gap (x i)) ^ 2) / prefixMass p s a =
        (if active then p i * (1 - p i) * gap ^ 2 else 0)) := by
  classical
  obtain ⟨hfirst, hsecond⟩ := conditional_moments p s a i hi active gap
  exact ⟨(conditional_expectation p s a _ hmass).trans hfirst,
    (conditional_expectation p s a _ hmass).trans hsecond⟩

/-- Given the current prefix for each coordinate, sum the exact conditional
second moments of the stopped increments. Their conditional means are zero,
so the second moments are the conditional variances. -/
theorem predictable_quadratic_variation
    (p : ι → ℝ) (revealed : ι → Finset ι) (a : ι → ι → Bool)
    (active : Finset ι) (gap influence : ι → ℝ) (jump eps : ℝ)
    (hfresh : ∀ i ∈ active, i ∉ revealed i)
    (hp0 : ∀ i ∈ active, 0 ≤ p i) (hp1 : ∀ i ∈ active, p i ≤ 1)
    (hjump : 0 ≤ jump) (heps : 0 ≤ eps)
    (hbound : ∀ i ∈ active, |gap i| ≤ jump)
    (hinfluence : ∀ i ∈ active, |gap i| ≤ influence i + eps * jump) :
    (∑ i, ∑ x : ι → Bool, kernel p (revealed i) (a i) x *
      (increment (decide (i ∈ active)) (p i) (gap i) (x i)) ^ 2) ≤
      jump * (∑ i ∈ active, p i * influence i) + (active.card : ℝ) * eps * jump ^ 2 := by
  have hstep i (hi : i ∈ active) :
      p i * (1 - p i) * gap i ^ 2 ≤ jump * (p i * influence i) + eps * jump ^ 2 := by
    have h0 := hp0 i hi
    have h1 := hp1 i hi
    have hgapSquare : gap i ^ 2 ≤ jump * |gap i| := by
      rw [← sq_abs]
      simpa [pow_two] using mul_le_mul_of_nonneg_right (hbound i hi) (abs_nonneg (gap i))
    have herror := mul_le_mul_of_nonneg_right h1 (show 0 ≤ eps * jump ^ 2 by positivity)
    calc
      _ ≤ p i * gap i ^ 2 := by
        have hh : (1 - p i) * gap i ^ 2 ≤ gap i ^ 2 := by
          exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hh h0
      _ ≤ p i * (jump * |gap i|) := mul_le_mul_of_nonneg_left hgapSquare h0
      _ ≤ p i * (jump * (influence i + eps * jump)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hinfluence i hi) hjump) h0
      _ ≤ _ := by linarith only [herror]
  have hsum :
      (∑ i, ∑ x : ι → Bool, kernel p (revealed i) (a i) x *
        (increment (decide (i ∈ active)) (p i) (gap i) (x i)) ^ 2) =
      ∑ i ∈ active, p i * (1 - p i) * gap i ^ 2 := by
    have hfilter : (Finset.univ.filter (· ∈ active)) = active := by ext i; simp
    conv_rhs => rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ active
    · simpa only [hi, decide_true, ite_true] using
        (conditional_moments p (revealed i) (a i) i (hfresh i hi) true (gap i)).2
    · simp [hi, increment]
  rw [hsum]
  calc
    _ ≤ ∑ i ∈ active, (jump * (p i * influence i) + eps * jump ^ 2) :=
      Finset.sum_le_sum hstep
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring

end BernoulliVariance
