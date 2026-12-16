import NibbleG3Drift

/-! Cumulative one-sided drift budget for `medLineObservable`:
    the sum of `medDriftRate n r * (2 * μeff)` over any prefix `r < S`
    is eventually bounded by `(1 / 4) * errOf n * μeff`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 300000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds
open NibbleGammaEventOne NibbleMedInputs NibbleClosuresG2Conflict
open NibbleCertifiedLongExposure NibbleCertifiedLineLoad
open NibbleConcreteEventOneClosure NibbleConcreteG2Closure
open NibbleG4FirstFailure NibbleFirstFailureUnion
open NibbleAggregateClosure NibbleAggregatePlanClosure NibbleReachableExpectation
open NibbleAsymptoticRates NibbleReplayHistory NibbleMedLineGamma NibbleG1aEventOne
open NibbleCertifiedG4MedClosure NibbleG1G2OverlapClosure NibbleYovG2LineClosure
open NibbleLongHarmonicObservables NibbleClockHorizonClosure NibbleShortSurvivalClosure
open NibblePhiBounds NibbleMedDirectionBudget
open NibbleG4RoundDrift NibbleG4PredictableStep NibbleG4CertifiedRoundDrift
open NibbleG4FreedmanRates NibbleFreedmanFirstFailure NibbleCqClosure
open NibbleCertifiedActiveCountClosure NibbleG3shortClosure NibbleG3shortFreedman
open NibbleG3Drift
open Filter
open scoped BigOperators Classical Topology

namespace NibbleG3DriftBudget

attribute [local irreducible] certifiedSchedule certifiedPlan certifiedStages schedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] g3ShortGronwallConst medMainConst medSecConst

/-- Uniform upper bound on `medDriftRate n r` in terms of `plan.increment r` and
    `n ^ (-(3 / 20) * eta0)`. -/
theorem medDriftRate_le_const_mul_increment {n : ℕ} (hn1 : 1 ≤ n) (r : ℕ) :
    medDriftRate n r ≤
      (medMainConst * Real.exp (g3ShortGronwallConst * B0) + medSecConst) *
        (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * (certifiedPlan cutoff0 eta0 n).increment r := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hinc_nn : 0 ≤ (certifiedPlan cutoff0 eta0 n).increment r := certified_increment_nonneg n r
  have hsum_le : ∑ j ∈ Finset.range r, (certifiedPlan cutoff0 eta0 n).increment j ≤ B0 := by
    simpa only [NibbleG3shortFreedman.certifiedPlan_increment_eq] using
      certifiedSchedule_prefix_increment_le_B0 n r hn1
  have hexp_le : Real.exp (g3ShortGronwallConst *
      ∑ j ∈ Finset.range r, (certifiedPlan cutoff0 eta0 n).increment j) ≤
      Real.exp (g3ShortGronwallConst * B0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le NibbleG3shortFreedman.g3ShortGronwallConst_nonneg)
  have hg_le : g3ShortErrCoeff n r ≤
      (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * Real.exp (g3ShortGronwallConst * B0) := by
    unfold g3ShortErrCoeff
    exact (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hpow_le : (n : ℝ) ^ (-eta0 / 5) ≤ (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
  unfold medDriftRate
  have h1 : medMainConst * (certifiedPlan cutoff0 eta0 n).increment r * g3ShortErrCoeff n r ≤
      medMainConst * Real.exp (g3ShortGronwallConst * B0) *
        (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * (certifiedPlan cutoff0 eta0 n).increment r := by
    have hmul := mul_le_mul_of_nonneg_left hg_le (mul_nonneg medMainConst_nonneg hinc_nn)
    exact hmul.trans_eq (by ring)
  have h2 : medSecConst * (certifiedPlan cutoff0 eta0 n).increment r * (n : ℝ) ^ (-eta0 / 5) ≤
      medSecConst * (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * (certifiedPlan cutoff0 eta0 n).increment r := by
    have hmul := mul_le_mul_of_nonneg_left hpow_le (mul_nonneg medSecConst_nonneg hinc_nn)
    exact hmul.trans_eq (by ring)
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Prefix sum of `medDriftRate n r` over `r < S` is `O(n ^ (-0.15 * eta0))`. -/
theorem sum_medDriftRate_le {n : ℕ} (hn1 : 1 ≤ n) (S : ℕ) :
    ∑ r ∈ Finset.range S, medDriftRate n r ≤
      (medMainConst * Real.exp (g3ShortGronwallConst * B0) + medSecConst) * B0 *
        (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) := by
  have hstep : ∑ r ∈ Finset.range S, medDriftRate n r ≤
      ∑ r ∈ Finset.range S,
        ((medMainConst * Real.exp (g3ShortGronwallConst * B0) + medSecConst) *
          (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0)) * (certifiedPlan cutoff0 eta0 n).increment r :=
    Finset.sum_le_sum fun r _ => medDriftRate_le_const_mul_increment hn1 r
  rw [← Finset.mul_sum] at hstep
  have hsum_le : ∑ r ∈ Finset.range S, (certifiedPlan cutoff0 eta0 n).increment r ≤ B0 := by
    simpa only [NibbleG3shortFreedman.certifiedPlan_increment_eq] using
      certifiedSchedule_prefix_increment_le_B0 n S hn1
  have hC_nn : 0 ≤ (medMainConst * Real.exp (g3ShortGronwallConst * B0) + medSecConst) *
      (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) :=
    mul_nonneg (add_nonneg (mul_nonneg medMainConst_nonneg (Real.exp_nonneg _)) medSecConst_nonneg)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact hstep.trans ((mul_le_mul_of_nonneg_left hsum_le hC_nn).trans_eq (by ring))

/-- **Cumulative drift budget**: eventually for all prefixes `S` and all `μeff ≥ 0`,
    the accumulated one-sided drift `∑ r < S, medDriftRate n r * (2 * μeff)` is
    at most `(1 / 4) * errOf n * μeff`. -/
theorem accumulated_med_drift_le_quarter :
    ∀ᶠ n : ℕ in atTop, ∀ (S : ℕ) (μeff : ℝ), 0 ≤ μeff →
      ∑ r ∈ Finset.range S, medDriftRate n r * (2 * μeff) ≤ (1 / 4) * errOf n * μeff := by
  let C : ℝ := 2 * ((medMainConst * Real.exp (g3ShortGronwallConst * B0) + medSecConst) * B0)
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(1 : ℝ) / 100 * eta0)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 100 * eta0)) atTop (𝓝 0) := by
      have h := tendsto_natCast_rpow_neg_atTop (show 0 < (1 : ℝ) / 100 * eta0 by norm_num [eta0])
      simpa only [show -((1 : ℝ) / 100 * eta0) = -(1 : ℝ) / 100 * eta0 by ring] using h
    simpa only [mul_zero] using h1.const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hlim.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)] with n hn1 hle S μeff hμ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hsplit : (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) =
      (n : ℝ) ^ (-(1 : ℝ) / 100 * eta0) * errOf n := by
    unfold errOf
    rw [← Real.rpow_add hn_pos]
    congr 1
    norm_num [eta0]
  rw [← Finset.sum_mul]
  have hsum := sum_medDriftRate_le hn1 S
  have hmul := mul_le_mul_of_nonneg_right hsum (mul_nonneg zero_le_two hμ)
  have hrew : (medMainConst * Real.exp (g3ShortGronwallConst * B0) + medSecConst) * B0 *
        (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * (2 * μeff) =
      (C * (n : ℝ) ^ (-(1 : ℝ) / 100 * eta0)) * (errOf n * μeff) := by
    rw [hsplit]
    dsimp only [C]
    ring
  rw [hrew] at hmul
  have herr_nn : 0 ≤ errOf n * μeff := by
    unfold errOf
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hμ
  exact hmul.trans ((mul_le_mul_of_nonneg_right hle herr_nn).trans_eq (by ring))

end NibbleG3DriftBudget
