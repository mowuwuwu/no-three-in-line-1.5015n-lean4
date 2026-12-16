import PrefixBernoulli
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

/-! Conditional on a past state, this reusable inequality is the weighted
Bernoulli Chernoff bound for the linear events in Lemma 4.3a. -/

open PrefixBernoulli
open scoped BigOperators

namespace WeightedBernoulliChernoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def score (c : ι → ℝ) (bits : ι → Bool) : ℝ :=
  ∑ i, c i * bit (bits i)

theorem mgf_exact (p c : ι → ℝ) (θ : ℝ) :
    (∑ x : ι → Bool, law p x * Real.exp (θ * score c x)) =
      ∏ i, ((1 - p i) + p i * Real.exp (θ * c i)) := by
  unfold score law
  simp_rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => weight (p i) b * Real.exp (θ * (c i * bit b)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [bit, weight, add_comm]

theorem mgf_le (p c : ι → ℝ) (θ : ℝ)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) :
    (∑ x : ι → Bool, law p x * Real.exp (θ * score c x)) ≤
      Real.exp (∑ i, p i * (Real.exp (θ * c i) - 1)) := by
  rw [mgf_exact, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact add_nonneg (sub_nonneg.mpr (h1 i)) (mul_nonneg (h0 i) (Real.exp_nonneg _))
  · intro i _
    calc
      _ = 1 + p i * (Real.exp (θ * c i) - 1) := by ring
      _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (p i * (Real.exp (θ * c i) - 1))

theorem upper_tail (p c : ι → ℝ) (θ threshold : ℝ) (htheta : 0 ≤ θ)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) :
    (∑ x : ι → Bool, law p x * (if threshold ≤ score c x then (1 : ℝ) else 0)) ≤
      Real.exp (-θ * threshold + ∑ i, p i * (Real.exp (θ * c i) - 1)) := by
  have hlaw (x : ι → Bool) : 0 ≤ law p x := by
    unfold law
    apply Finset.prod_nonneg
    intro i _
    cases hi : x i
    · simpa [weight, hi] using sub_nonneg.mpr (h1 i)
    · simpa [weight, hi] using h0 i
  have hsum :
      (∑ x : ι → Bool, law p x * (if threshold ≤ score c x then (1 : ℝ) else 0)) *
        Real.exp (θ * threshold) ≤ ∑ x : ι → Bool, law p x * Real.exp (θ * score c x) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : threshold ≤ score c x
    · simp only [hx, ite_true, mul_one]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx htheta)) (hlaw x)
    · simp only [hx, ite_false, mul_zero, zero_mul]
      exact mul_nonneg (hlaw x) (Real.exp_nonneg _)
  refine ((le_div_iff₀ (Real.exp_pos (θ * threshold))).mpr hsum).trans ?_
  apply (div_le_iff₀ (Real.exp_pos (θ * threshold))).mpr
  rw [← Real.exp_add, show -θ * threshold + (∑ i, p i * (Real.exp (θ * c i) - 1))
    + θ * threshold = (∑ i, p i * (Real.exp (θ * c i) - 1)) by ring]
  exact mgf_le p c θ h0 h1

end WeightedBernoulliChernoff
