import NibbleP0DriftLocal

/-! Cumulative two-sided drift budget `accumulated_p0_drift_le_quarter`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds NibbleRectanglePlan
open NibblePlanSubdivision NibbleLongHarmonicObservables NibblePhiBounds NibbleMedDirectionBudget
open NibbleCertifiedLineLoad NibbleGammaEventOne NibbleClockHorizonClosure
open NibbleAggregateClosure NibbleAggregatePlanClosure NibbleReachableExpectation
open NibbleMedLineGamma NibbleG4RoundDrift NibbleG4PredictableStep NibbleG4CertifiedRoundDrift
open NibbleG3shortClosure NibbleG3shortFreedman NibbleCertifiedActiveCountClosure
open NibbleCertifiedG4Active NibbleG4FirstFailure NibbleFirstFailureUnion NibbleCertifiedG4MedClosure NibbleAsymptoticRates NibbleShortSurvivalClosure
open NibbleGammaSystem NibbleGammaPairBounds NibbleRoundDriftProbability
open NibbleP0MassBridge NibbleP0RectangleBounds NibbleP0Observable NibbleP0SamplingMass
open Bench.Tier1ODE NoThreeInLine.HarmonicLine PrefixBernoulli Filter
open scoped BigOperators Classical Topology

namespace NibbleP0Drift

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst

/-- **Cumulative two-sided drift budget**: eventually for all prefixes `S` and all `μ ≥ 0`,
    `∑ r < S, p0DriftRate n r * (2 * μ) ≤ (1 / 4) * errOf n * μ`. -/
theorem accumulated_p0_drift_le_quarter :
    ∀ᶠ n : ℕ in atTop, ∀ (S : ℕ) (μ : ℝ), 0 ≤ μ →
      ∑ r ∈ Finset.range S, p0DriftRate n r * (2 * μ) ≤ (1 / 4) * errOf n * μ := by
  let C : ℝ := 2 * ((p0MainConst * Real.exp (g3ShortGronwallConst * B0) + p0SecConst) * B0)
  have hlog_pow : ∀ᶠ n : ℕ in atTop,
      (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) ≤ (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) := by
    have hlim_log : Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / 20 * eta0))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 20 * eta0)) atTop (𝓝 0) := by
        have h := tendsto_natCast_rpow_neg_atTop (show 0 < (1 : ℝ) / 20 * eta0 by norm_num [eta0])
        simpa only [show -((1 : ℝ) / 20 * eta0) = -(1 : ℝ) / 20 * eta0 by ring] using h
      have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20 * eta0))
          atTop (𝓝 0) := by
        have h := (isLittleO_log_rpow_atTop (show 0 < (1 : ℝ) / 20 * eta0 by norm_num [eta0])).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        simp only [Function.comp_apply, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
        congr 2; ring
      simpa only [add_mul, one_mul, add_zero] using h1.add h2
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hlim_log.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hn1 hle
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsplit : (n : ℝ) ^ (-eta0 / 5) =
        (n : ℝ) ^ (-(1 : ℝ) / 20 * eta0) * (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num [eta0]
    rw [hsplit, ← mul_assoc]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn_pos.le _)
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(1 : ℝ) / 100 * eta0)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 100 * eta0)) atTop (𝓝 0) := by
      have h := tendsto_natCast_rpow_neg_atTop (show 0 < (1 : ℝ) / 100 * eta0 by norm_num [eta0])
      simpa only [show -((1 : ℝ) / 100 * eta0) = -(1 : ℝ) / 100 * eta0 by ring] using h
    simpa only [mul_zero] using h1.const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog_pow,
    hlim.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)] with n hn1 hlp hle S μ hμ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hrate_le : ∀ r, p0DriftRate n r ≤
      (p0MainConst * Real.exp (g3ShortGronwallConst * B0) + p0SecConst) *
        (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * (certifiedPlan cutoff0 eta0 n).increment r := by
    intro r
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
        (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hn_pos.le _))
    unfold p0DriftRate
    have h1 : p0MainConst * (certifiedPlan cutoff0 eta0 n).increment r * g3ShortErrCoeff n r ≤
        p0MainConst * Real.exp (g3ShortGronwallConst * B0) *
          (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * (certifiedPlan cutoff0 eta0 n).increment r := by
      have hmul := mul_le_mul_of_nonneg_left hg_le (mul_nonneg p0MainConst_nonneg hinc_nn)
      exact hmul.trans_eq (by ring)
    have h2 : p0SecConst * (certifiedPlan cutoff0 eta0 n).increment r *
        (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) ≤
        p0SecConst * (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * (certifiedPlan cutoff0 eta0 n).increment r := by
      have hmul := mul_le_mul_of_nonneg_left hlp (mul_nonneg p0SecConst_nonneg hinc_nn)
      calc
        p0SecConst * (certifiedPlan cutoff0 eta0 n).increment r *
            (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)
          = p0SecConst * (certifiedPlan cutoff0 eta0 n).increment r *
              ((1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)) := by ring
        _ ≤ p0SecConst * (certifiedPlan cutoff0 eta0 n).increment r *
              (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) := hmul
        _ = p0SecConst * (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) *
              (certifiedPlan cutoff0 eta0 n).increment r := by ring
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hsum_rate : ∑ r ∈ Finset.range S, p0DriftRate n r ≤
      (p0MainConst * Real.exp (g3ShortGronwallConst * B0) + p0SecConst) * B0 *
        (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) := by
    have h1 : ∑ r ∈ Finset.range S, p0DriftRate n r ≤
        ∑ r ∈ Finset.range S,
          ((p0MainConst * Real.exp (g3ShortGronwallConst * B0) + p0SecConst) *
            (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0)) * (certifiedPlan cutoff0 eta0 n).increment r :=
      Finset.sum_le_sum fun r _ => hrate_le r
    rw [← Finset.mul_sum] at h1
    have hsum_inc : ∑ r ∈ Finset.range S, (certifiedPlan cutoff0 eta0 n).increment r ≤ B0 := by
      simpa only [NibbleG3shortFreedman.certifiedPlan_increment_eq] using
        certifiedSchedule_prefix_increment_le_B0 n S hn1
    have hC_nn : 0 ≤ (p0MainConst * Real.exp (g3ShortGronwallConst * B0) + p0SecConst) *
        (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) :=
      mul_nonneg (add_nonneg (mul_nonneg p0MainConst_nonneg (Real.exp_nonneg _)) p0SecConst_nonneg)
        (Real.rpow_nonneg hn_pos.le _)
    exact h1.trans ((mul_le_mul_of_nonneg_left hsum_inc hC_nn).trans_eq (by ring))
  have hsplit : (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) =
      (n : ℝ) ^ (-(1 : ℝ) / 100 * eta0) * errOf n := by
    unfold errOf
    rw [← Real.rpow_add hn_pos]
    congr 1
    norm_num [eta0]
  rw [← Finset.sum_mul]
  have hmul := mul_le_mul_of_nonneg_right hsum_rate (mul_nonneg zero_le_two hμ)
  have hrew : (p0MainConst * Real.exp (g3ShortGronwallConst * B0) + p0SecConst) * B0 *
        (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * (2 * μ) =
      (C * (n : ℝ) ^ (-(1 : ℝ) / 100 * eta0)) * (errOf n * μ) := by
    rw [hsplit]; dsimp only [C]; ring
  rw [hrew] at hmul
  have herr_nn : 0 ≤ errOf n * μ := mul_nonneg (errOf_nonneg n) hμ
  exact hmul.trans ((mul_le_mul_of_nonneg_right hle herr_nn).trans_eq (by ring))

end NibbleP0Drift
