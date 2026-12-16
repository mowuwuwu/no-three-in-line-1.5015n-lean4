import NibbleG3G4Closure

/-! Section 4.6 raw cardinality closure:
1. `raw_card_ge_sum_of_replay`: reconstructs multi-round raw cardinality lower bounds
   from terminal `decode out` via `NibbleReplayHistory.replay_eq` and
   `NibbleRawCountBridge.raw_card_ge_sum_of_reachable`.
2. `drawn_card_lower_tail_of_mu_lower`: specializes `drawn_card_two_sided_tail_le`
   to an explicit lower bound `μ₀ ≤ ∑ v ∈ candidates sc t s, sampling sc t s v`.
3. `raw_card_density_of_step_and_plan_errors`: combines step concentration error
   `δ_step` and plan integral error `δ_plan` into `(1 - (δ_step + δ_plan)) * (144193 / 96000) * n`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw RawNibbleOutputHistory
open NibbleReplayHistory NibbleRawCountBridge NibbleG1G2Closure
open Filter
open scoped BigOperators Topology Classical

namespace NibbleRawCountClosure

section ReplayRawAccumulation

/-- Reconstruct multi-round raw cardinality lower bound directly from `decode out`
on any terminal state `out = run sc bits R`. -/
theorem raw_card_ge_sum_of_replay (sc : Schedule) (bits : ℕ → Point → Bool) (R : ℕ)
    (roundMin : ℕ → ℝ)
    (hstep : ∀ t < R, roundMin t ≤
      ((drawn sc t (run sc (decode (run sc bits R)) t) (decode (run sc bits R) t)).card : ℝ)) :
    (∑ t ∈ Finset.range R, roundMin t) ≤ ((run sc bits R).raw.card : ℝ) := by
  refine raw_card_ge_sum_of_reachable sc bits R roundMin ?_
  intro t ht
  have h1 := hstep t ht
  have hst : run sc (decode (run sc bits R)) t = run sc bits t := replay_eq sc bits ht.le
  have hdr : drawn sc t (run sc bits t) (decode (run sc bits R) t) =
      drawn sc t (run sc bits t) (bits t) := by
    ext v
    constructor
    · intro hv
      exact (drawn_iff_decode sc bits ht v).mpr (Finset.mem_filter.mp hv).2
    · intro hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
        (drawn_iff_decode sc bits ht v).mp hv⟩
  rwa [hst, hdr] at h1

/-- Lower tail of `(drawn sc t s (liftBits bits)).card` when the candidate sampling sum
is at least `μ₀ ≥ 0`, with exponential rate `2 * exp(-(δ^2 / 4) * μ₀)`. -/
theorem drawn_card_lower_tail_of_mu_lower (sc : Schedule) (t : ℕ) (s : State)
    {δ μ₀ : ℝ} (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμ₀ : 0 ≤ μ₀)
    (hmu : μ₀ ≤ ∑ v ∈ candidates sc t s, sampling sc t s v) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) < (1 - δ) * μ₀
       then (1 : ℝ) else 0)) ≤
      2 * Real.exp (-(δ ^ 2 / 4) * μ₀) := by
  let μ := ∑ v ∈ candidates sc t s, sampling sc t s v
  have hbase := drawn_card_two_sided_tail_le sc t s hinc hshort hlong hδ0 hδ1
  have hpoint : ∀ bits : sc.grid → Bool,
      (if ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) < (1 - δ) * μ₀
       then (1 : ℝ) else 0) ≤
      (if δ * μ ≤ |((drawn sc t s (liftBits sc.grid bits)).card : ℝ) - μ|
       then (1 : ℝ) else 0) := by
    intro bits
    by_cases hlt : ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) < (1 - δ) * μ₀
    · have h1δ : 0 ≤ 1 - δ := by linarith
      have hsub : ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) < (1 - δ) * μ :=
        hlt.trans_le (mul_le_mul_of_nonneg_left hmu h1δ)
      have hδμ : 0 ≤ δ * μ := mul_nonneg hδ0 (hμ₀.trans hmu)
      have habs : δ * μ ≤ |((drawn sc t s (liftBits sc.grid bits)).card : ℝ) - μ| := by
        rw [abs_of_neg (by nlinarith)]
        nlinarith
      simp [hlt, habs]
    · simp only [hlt, ↓reduceIte]
      split_ifs <;> norm_num
  have hsum_le :
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) < (1 - δ) * μ₀
         then (1 : ℝ) else 0)) ≤
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if δ * μ ≤ |((drawn sc t s (liftBits sc.grid bits)).card : ℝ) - μ|
         then (1 : ℝ) else 0)) := by
    refine Finset.sum_le_sum fun bits _ => ?_
    exact mul_le_mul_of_nonneg_left (hpoint bits) (roundLaw_nonneg sc t s bits hinc hshort hlong)
  have hexp_le : 2 * Real.exp (-(δ ^ 2 / 4) * μ) ≤ 2 * Real.exp (-(δ ^ 2 / 4) * μ₀) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hcoeff : 0 ≤ δ ^ 2 / 4 := by positivity
    nlinarith
  exact hsum_le.trans (hbase.trans hexp_le)

/-- Combine per-round sampling concentration error `δ_step` and plan integral error
`δ_plan` into the raw cardinality lower bound `(1 - (δ_step + δ_plan)) * (144193 / 96000) * n`. -/
theorem raw_card_density_of_step_and_plan_errors {n : ℕ} {δ_step δ_plan rawCard expectedSum : ℝ}
    (hstep0 : 0 ≤ δ_step) (hplan0 : 0 ≤ δ_plan) (hstep1 : δ_step ≤ 1)
    (hraw : (1 - δ_step) * expectedSum ≤ rawCard)
    (hplan : (1 - δ_plan) * (144193 / 96000 : ℝ) * n ≤ expectedSum) :
    (1 - (δ_step + δ_plan)) * (144193 / 96000 : ℝ) * n ≤ rawCard := by
  have hconst : 0 ≤ (144193 / 96000 : ℝ) * n := by positivity
  have h1 : (1 - (δ_step + δ_plan)) * (144193 / 96000 : ℝ) * n ≤
      (1 - δ_step) * ((1 - δ_plan) * (144193 / 96000 : ℝ) * n) := by
    have hmul : (1 - (δ_step + δ_plan)) ≤ (1 - δ_step) * (1 - δ_plan) := by
      nlinarith
    calc
      (1 - (δ_step + δ_plan)) * (144193 / 96000 : ℝ) * n
          = (1 - (δ_step + δ_plan)) * ((144193 / 96000 : ℝ) * n) := by ring
      _ ≤ ((1 - δ_step) * (1 - δ_plan)) * ((144193 / 96000 : ℝ) * n) :=
          mul_le_mul_of_nonneg_right hmul hconst
      _ = (1 - δ_step) * ((1 - δ_plan) * (144193 / 96000 : ℝ) * n) := by ring
  have h2 : (1 - δ_step) * ((1 - δ_plan) * (144193 / 96000 : ℝ) * n) ≤ (1 - δ_step) * expectedSum :=
    mul_le_mul_of_nonneg_left hplan (by linarith)
  exact h1.trans (h2.trans hraw)

end ReplayRawAccumulation

end NibbleRawCountClosure
