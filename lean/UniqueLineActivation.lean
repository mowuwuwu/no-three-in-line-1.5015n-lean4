import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! Single-round creation term for an inactive line in Proposition 4.4. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NoThreeInLine.Activation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Only the bits on the candidate set of the line are prescribed. -/
def uniqueHit (C : Finset ι) (u : ι) : Set (ι → Bool) :=
  {ω | ∀ z ∈ C, ω z = decide (z = u)}

theorem uniqueHit_probability (p : ι → Set.Icc (0 : ℝ) 1)
    {C : Finset ι} {u : ι} (hu : u ∈ C) :
    (Measure.pi (fun z => bernoulliMeasure true false (p z))).real (uniqueHit C u) =
      (p u : ℝ) * ∏ z ∈ C.erase u, (1 - (p z : ℝ)) := by
  let μ := fun z => bernoulliMeasure true false (p z)
  let S := fun z : ι => ({decide (z = u)} : Set Bool)
  have hset : uniqueHit C u = (C : Set ι).pi S := by rfl
  have hprod : (Measure.pi μ).real (uniqueHit C u) = ∏ z ∈ C, (μ z).real (S z) := by
    simp [hset, measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  change (Measure.pi μ).real _ = _
  rw [hprod, ← Finset.mul_prod_erase C (fun z => (μ z).real (S z)) hu]
  congr 1
  · simp [μ, S]
  · refine Finset.prod_congr rfl ?_
    intro z hz
    have hzu := (Finset.mem_erase.mp hz).1
    simp [μ, S, hzu]

omit [Fintype ι] in
/-- Error of replacing a finite product of survival probabilities by one. -/
theorem survival_loss_le (p : ι → Set.Icc (0 : ℝ) 1) (s : Finset ι) :
    1 - ∏ z ∈ s, (1 - (p z : ℝ)) ≤ ∑ z ∈ s, (p z : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hprod : (∏ z ∈ s, (1 - (p z : ℝ))) ≤ 1 := by
      calc
        _ ≤ ∏ _z ∈ s, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun z _ => sub_nonneg.mpr (p z).2.2)
            (fun z _ => sub_le_self _ (p z).2.1)
        _ = 1 := by simp
    nlinarith [mul_nonneg (p a).2.1 (sub_nonneg.mpr hprod)]

/-- The overestimate in charging the entire marginal of the distinguished point. -/
theorem uniqueHit_loss_le (p : ι → Set.Icc (0 : ℝ) 1) {C : Finset ι} {u : ι}
    (hu : u ∈ C) :
    (p u : ℝ) - (Measure.pi (fun z => bernoulliMeasure true false (p z))).real
      (uniqueHit C u) ≤ (p u : ℝ) * ∑ z ∈ C.erase u, (p z : ℝ) := by
  rw [uniqueHit_probability p hu]
  simpa [mul_sub] using
    mul_le_mul_of_nonneg_left (survival_loss_le p (C.erase u)) (p u).2.1

omit [Fintype ι] in
/-- The shared-line correction in a single round uses the ratio of successive
compensators. Earlier rounds cancel even when their cumulative product is small. -/
theorem round_ratio_sub_one_le (p : ι → Set.Icc (0 : ℝ) 1) (C : Finset ι)
    {previous : ℝ} (hprevious : 0 < previous)
    (hsmall : (∑ z ∈ C, (p z : ℝ)) ≤ 1 / 2) :
    previous / (previous * ∏ z ∈ C, (1 - (p z : ℝ))) - 1 ≤
      2 * ∑ z ∈ C, (p z : ℝ) := by
  let S := ∑ z ∈ C, (p z : ℝ)
  let P := ∏ z ∈ C, (1 - (p z : ℝ))
  have hLoss : 1 - P ≤ S := survival_loss_le p C
  have hS : 0 ≤ S := Finset.sum_nonneg fun z _ => (p z).2.1
  have hHalf : S ≤ 1 / 2 := hsmall
  have hP : 1 / 2 ≤ P := by linarith
  have hPos : 0 < P := by linarith
  change previous / (previous * P) - 1 ≤ 2 * S
  have hCancel : previous / (previous * P) = 1 / P := by
    field_simp
  rw [hCancel, sub_le_iff_le_add]
  apply (div_le_iff₀ hPos).2
  nlinarith [mul_nonneg hS (sub_nonneg.mpr hP)]

omit [DecidableEq ι] in
/-- Real probability of taking none of the line's candidates. -/
theorem noHit_probability (p : ι → Set.Icc (0 : ℝ) 1) (C : Finset ι) :
    (Measure.pi (fun z => bernoulliMeasure true false (p z))).real
      {ω | ∀ z ∈ C, ω z = false} = ∏ z ∈ C, (1 - (p z : ℝ)) := by
  let S : ι → Set Bool := fun _ => {false}
  have hset : {ω | ∀ z ∈ C, ω z = false} = (C : Set ι).pi S := by rfl
  rw [hset]
  simp [S, measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]

/-- Real probability of one hit, as a sum of disjoint distinguished-hit events. -/
theorem oneHit_probability (p : ι → Set.Icc (0 : ℝ) 1) (C : Finset ι) :
    (Measure.pi (fun z => bernoulliMeasure true false (p z))).real
      (⋃ u ∈ C, uniqueHit C u) =
        ∑ u ∈ C, (p u : ℝ) * ∏ z ∈ C.erase u, (1 - (p z : ℝ)) := by
  let μ := Measure.pi (fun z => bernoulliMeasure true false (p z))
  have hdisj : (↑C : Set ι).PairwiseDisjoint (uniqueHit C) := by
    intro u hu v hv huv
    refine Set.disjoint_left.mpr ?_
    intro ω hωu hωv
    have h1 : ω u = true := by simpa using hωu u hu
    have h0 : ω u = false := by simpa [huv] using hωv u hu
    simp [h1] at h0
  have hmeas (u : ι) (_hu : u ∈ C) : MeasurableSet (uniqueHit C u) := by
    change MeasurableSet ((C : Set ι).pi (fun z => ({decide (z = u)} : Set Bool)))
    exact MeasurableSet.pi (C.countable_toSet) fun _ _ => measurableSet_singleton _
  change μ.real _ = _
  rw [measureReal_def, measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun u hu => uniqueHit_probability p hu
  · exact fun u _ => measure_ne_top _ _

/-- Both probabilities admit quadratic absolute errors at the actual Bernoulli
mean, even with nonuniform probabilities. This is enough for the round sum. -/
theorem hit_probabilities_poisson_error (p : ι → Set.Icc (0 : ℝ) 1) (C : Finset ι) :
    let s := ∑ z ∈ C, (p z : ℝ)
    |(Measure.pi (fun z => bernoulliMeasure true false (p z))).real
        {ω | ∀ z ∈ C, ω z = false} - Real.exp (-s)| ≤ s ^ 2 ∧
    |(Measure.pi (fun z => bernoulliMeasure true false (p z))).real
        (⋃ u ∈ C, uniqueHit C u) - s * Real.exp (-s)| ≤ s ^ 2 := by
  intro s
  have hs : 0 ≤ s := Finset.sum_nonneg fun z _ => (p z).2.1
  have hlo : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have hhi : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hsq : Real.exp (-s) ≤ 1 - s + s ^ 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have hpoly : 0 ≤ 1 - s + s ^ 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
    calc
      1 ≤ (1 - s + s ^ 2) * (1 + s) := by nlinarith [mul_nonneg hs (sq_nonneg s)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp s]) hpoly
  constructor
  · rw [noHit_probability, abs_le]
    have hLower : 1 - s ≤ ∏ z ∈ C, (1 - (p z : ℝ)) := by
      linarith [survival_loss_le p C]
    have hUpper : (∏ z ∈ C, (1 - (p z : ℝ))) ≤ Real.exp (-s) := by
      have h :
          (∏ z ∈ C, (1 - (p z : ℝ))) ≤ ∏ z ∈ C, Real.exp (-(p z : ℝ)) :=
        Finset.prod_le_prod₀ (fun z _ => sub_nonneg.mpr (p z).2.2)
          (fun z _ => by linarith [Real.add_one_le_exp (-(p z : ℝ))])
      rwa [← Real.exp_sum, Finset.sum_neg_distrib] at h
    constructor <;> linarith [sq_nonneg s]
  · rw [oneHit_probability, abs_le]
    have hRange (u : ι) :
        1 - s ≤ (∏ z ∈ C.erase u, (1 - (p z : ℝ))) ∧
          (∏ z ∈ C.erase u, (1 - (p z : ℝ))) ≤ 1 := by
      constructor
      · have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u C)
          (fun z _ _ => (p z).2.1)
        linarith [survival_loss_le p (C.erase u)]
      · calc
          _ ≤ ∏ _z ∈ C.erase u, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun z _ => sub_nonneg.mpr (p z).2.2)
              (fun z _ => sub_le_self _ (p z).2.1)
          _ = 1 := by simp
    have hLower :
        s * (1 - s) ≤ ∑ u ∈ C, (p u : ℝ) * ∏ z ∈ C.erase u, (1 - (p z : ℝ)) := by
      change (∑ z ∈ C, (p z : ℝ)) * (1 - s) ≤ _
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hRange u).1 (p u).2.1
    have hUpper :
        (∑ u ∈ C, (p u : ℝ) * ∏ z ∈ C.erase u, (1 - (p z : ℝ))) ≤ s := by
      apply Finset.sum_le_sum
      intro u _
      simpa using mul_le_mul_of_nonneg_left (hRange u).2 (p u).2.1
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hlo hs, mul_le_mul_of_nonneg_left hhi hs]

end NoThreeInLine.Activation
