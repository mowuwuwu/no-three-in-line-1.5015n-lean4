import NibbleP0DriftLocal

/-! Helper lemmas for `p0Observable_certified_step_drift_le`:
    `p0_shortSampleMass_err_le` and `p0_shortFactorError_le`. -/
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
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleP0Drift

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst UShort cShortGap

lemma p0_shortSampleMass_err_le {n r : ℕ} (hn1 : 1 ≤ n) (hcut_n : cutoff0 ≤ n)
    (hinc_sc : 0 ≤ (sc₀ n).increment 0) (hshort_sc : ∀ v, 0 ≤ (sc₀ n).shortSurvival 0 v)
    {st : State} (hst : (r = 0 ∧ st = initial) ∨ P n r st)
    (hlong_p : ∀ z, 0 < st.longSurvival z)
    {pmax : ℝ} (hpmax_nn : 0 ≤ pmax)
    (hcap_p : ∀ z, sampling (sc₀ n) r st z ≤ pmax)
    (hcap_half : ∀ z, sampling (sc₀ n) r st z ≤ 1 / 2)
    {w d' : Point} (hwG : w ∈ RawNibbleTarget.grid n) (hd'_mem : d' ∈ shortDirections cutoff0)
    (ho : OpenFlipWitness.IsOpen (st.raw : Set Point) w) :
    let plan := certifiedPlan cutoff0 eta0 n
    |shortSampleMass plan r st w d' -
      shortLoadStep plan r w d' / Bench.Tier1ODE.psi (clock (load plan w d' r))| ≤
      2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r + pmax := by
  intro plan
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hinc_nn : 0 ≤ plan.increment r := certified_increment_nonneg n r
  have hmax_le2 : max (((lineVertices (plan.grid ∩ plan.rectangle r) w d').card : ℝ) / plan.side)
      (g3Floor n) ≤ 2 := by
    apply max_le
    · have hdiv := lineVertices_rect_card_div_le_two hn1 hcut_n (plan.rectangle r) w d' hd'_mem
      rwa [certifiedPlan_grid_eq n, certifiedPlan_side_eq n]
    · unfold g3Floor
      have hle1 : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
      linarith
  rcases hst with ⟨rfl, rfl⟩ | hP
  · have h0_direct : |shortSampleMass plan 0 initial w d' -
        shortLoadStep plan 0 w d' / Bench.Tier1ODE.psi (clock (load plan w d' 0))| ≤ pmax := by
      have hpsi0 : Bench.Tier1ODE.psi (clock (load plan w d' 0)) = 1 := by
        simp [load, clock_zero, Bench.Tier1ODE.psi]
      have hhit0 : hittingWeight (sc₀ n) 0 initial (lineVertices plan.grid w d') =
          ((lineVertices (plan.grid ∩ plan.rectangle 0) w d').card : ℝ) / plan.side := by
        unfold hittingWeight eligible
        have helig : candidates (sc₀ n) 0 initial ∩ lineVertices plan.grid w d' =
            lineVertices (plan.grid ∩ plan.rectangle 0) w d' := by
          ext x
          simp only [plan, Finset.mem_inter, mem_candidates_iff, lineVertices, Finset.mem_filter,
            sc₀_grid_eq, certifiedPlan_grid_eq, certifiedPlan_rectangle_eq]
          have ho0 : OpenFlipWitness.IsOpen (initial.raw : Set Point) x :=
            ⟨by simp [initial], fun a ha _ _ _ _ => by simp [initial] at ha⟩
          tauto
        rw [helig]
        have hcomp : ∀ x ∈ lineVertices (plan.grid ∩ plan.rectangle 0) w d',
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial x) = 1 / (plan.side : ℝ) := by
          intro x _
          have hc : compensator (sc₀ n) 0 initial x = 1 := by
            have hsc : sc₀ n = schedule plan := (NibbleP0Observable.schedule_certifiedPlan_eq n).symm
            rw [hsc]
            unfold compensator
            rw [schedule_shortSurvival_eq, shortWeight_initial]
            simp [initial]
          rw [hc, mul_one, sc₀_side_eq, certifiedPlan_side_eq]
        rw [Finset.sum_congr rfl hcomp, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hmass : shortSampleMass plan 0 initial w d' =
          plan.increment 0 * hittingWeight (sc₀ n) 0 initial (lineVertices plan.grid w d') -
            (if w ∈ candidates (sc₀ n) 0 initial then sampling (sc₀ n) 0 initial w else 0) :=
        shortSampleMass_eq_increment_mul_hittingWeight_sub hn1 initial w d' (fun z => hcap_half z.1)
      rw [hmass, hhit0, hpsi0, div_one]
      have heq : plan.increment 0 *
          (((lineVertices (plan.grid ∩ plan.rectangle 0) w d').card : ℝ) / plan.side) =
          shortLoadStep plan 0 w d' := by unfold shortLoadStep; ring
      rw [heq, sub_sub_cancel_left, abs_neg]
      split_ifs with hwC
      · have hs_nn : 0 ≤ sampling (sc₀ n) 0 initial w :=
          sampling_nonneg (sc₀ n) 0 initial w hinc_sc (hshort_sc w) (by simp [initial])
        rw [abs_of_nonneg hs_nn]
        exact hcap_p w
      · rw [abs_zero]; exact hpmax_nn
    exact h0_direct.trans (le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _)) hinc_nn)
        (g3ShortErrCoeff_nonneg n 0)))
  · have hg3 := shortSampleMass_abs_sub_le_of_G3short hcut_n (P_g3short hP) hwG hd'_mem ho
      (hlong_p w).le (fun z => hcap_half z.1)
    dsimp only at hg3
    have h1 : Real.exp UShort * plan.increment r * g3ShortErrCoeff n r *
        max (((lineVertices (plan.grid ∩ plan.rectangle r) w d').card : ℝ) / plan.side) (g3Floor n) ≤
        2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r := by
      have hnn : 0 ≤ Real.exp UShort * plan.increment r * g3ShortErrCoeff n r :=
        mul_nonneg (mul_nonneg (Real.exp_nonneg _) hinc_nn) (g3ShortErrCoeff_nonneg n r)
      exact (mul_le_mul_of_nonneg_left hmax_le2 hnn).trans_eq (by ring)
    have h2 : (if w ∈ candidates (sc₀ n) r st then sampling (sc₀ n) r st w else 0) ≤ pmax := by
      split_ifs
      · exact hcap_p w
      · exact hpmax_nn
    exact hg3.trans (add_le_add h1 h2)

lemma p0_shortFactorError_le {n r : ℕ} (hn1 : 1 ≤ n) (hcut_n : cutoff0 ≤ n)
    (hinc_sc : 0 ≤ (sc₀ n).increment r) (hshort_sc : ∀ v, 0 ≤ (sc₀ n).shortSurvival r v)
    (hinc_le : (certifiedPlan cutoff0 eta0 n).increment r ≤ (n : ℝ) ^ (-eta0 / 5))
    {st : State} (hlong_p : ∀ z, 0 < st.longSurvival z)
    {w d' : Point} (hd'_mem : d' ∈ shortDirections cutoff0)
    (hδw : |shortSampleMass (certifiedPlan cutoff0 eta0 n) r st w d' -
      shortLoadStep (certifiedPlan cutoff0 eta0 n) r w d' /
        Bench.Tier1ODE.psi (clock (load (certifiedPlan cutoff0 eta0 n) w d' r))| ≤
      2 * Real.exp UShort * (certifiedPlan cutoff0 eta0 n).increment r * g3ShortErrCoeff n r +
        (certifiedPlan cutoff0 eta0 n).increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)) :
    let plan := certifiedPlan cutoff0 eta0 n
    let δ_val := 2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
      plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)
    shortFactorError plan r st w d' δ_val ≤
      shortFactorCap *
        ((2 + UShort) * (2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r) +
          (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3)) *
            plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)) := by
  intro plan δ_val
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hinc_nn : 0 ≤ plan.increment r := certified_increment_nonneg n r
  have hpow_le : (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) ≤ (n : ℝ) ^ (-eta0 / 5) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
  let pmax : ℝ := plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)
  have hpmax_nn : 0 ≤ pmax := mul_nonneg hinc_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  obtain ⟨hsize', hprim', hor'⟩ := mem_shortDirections_iff.mp hd'_mem
  unfold shortFactorError
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans one_le_shortFactorCap)
  have hvu : clock (load plan w d' (r + 1)) - clock (load plan w d' r) ≤ UShort := by
    have hU := certifiedPlan_clock_le_U (t := r + 1) hcut_n w d' hsize' hprim' hor'
    have h0 := clock_nonneg (load plan w d' r)
    linarith
  have hload_step : shortLoadStep plan r w d' ≤ 2 * plan.increment r := by
    unfold shortLoadStep
    have hdiv := lineVertices_rect_card_div_le_two hn1 hcut_n (plan.rectangle r) w d' hd'_mem
    have hpg : plan.grid = RawNibbleTarget.grid n := certifiedPlan_grid_eq n
    have hps : plan.side = n := certifiedPlan_side_eq n
    rw [hpg, hps, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hdiv hinc_nn).trans_eq (by ring)
  have hload_nn : 0 ≤ shortLoadStep plan r w d' := by
    unfold shortLoadStep; positivity
  have hload_sq : shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3 ≤
      (4 / cShortGap ^ 3) * plan.increment r * (n : ℝ) ^ (-eta0 / 5) := by
    have hsq : shortLoadStep plan r w d' ^ 2 ≤ 4 * plan.increment r ^ 2 := by
      have := pow_le_pow_left₀ hload_nn hload_step 2
      rw [mul_pow] at this; norm_num at this; exact this
    have hsq2 : 4 * plan.increment r ^ 2 ≤ 4 * plan.increment r * (n : ℝ) ^ (-eta0 / 5) := by
      have hm := mul_le_mul_of_nonneg_left hinc_le hinc_nn
      calc
        4 * plan.increment r ^ 2 = 4 * (plan.increment r * plan.increment r) := by rw [sq]
        _ ≤ 4 * (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) := mul_le_mul_of_nonneg_left hm (by norm_num)
        _ = 4 * plan.increment r * (n : ℝ) ^ (-eta0 / 5) := by ring
    have hpos : 0 < cShortGap ^ 3 := pow_pos cShortGap_pos 3
    calc
      shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3
        ≤ (4 * plan.increment r * (n : ℝ) ^ (-eta0 / 5)) / cShortGap ^ 3 :=
            div_le_div_of_nonneg_right (hsq.trans hsq2) hpos.le
      _ = _ := by ring
  have hsm_le : shortSampleMass plan r st w d' ≤ (4 * Real.exp UShort + 1) * plan.increment r := by
    have hpsi_lo : Real.exp (-UShort) ≤ Bench.Tier1ODE.psi (clock (load plan w d' r)) := by
      have hU := certifiedPlan_clock_le_U (t := r) hcut_n w d' hsize' hprim' hor'
      have hc0 := clock_nonneg (load plan w d' r)
      calc
        Real.exp (-UShort) ≤ Real.exp (-(clock (load plan w d' r))) :=
          Real.exp_le_exp.mpr (neg_le_neg hU)
        _ ≤ Bench.Tier1ODE.psi (clock (load plan w d' r)) := by
          unfold Bench.Tier1ODE.psi
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (show (1 : ℝ) ≤ 1 + clock (load plan w d' r) by linarith) (Real.exp_nonneg _)
    have hpsi_pos : 0 < Bench.Tier1ODE.psi (clock (load plan w d' r)) :=
      (Real.exp_pos _).trans_le hpsi_lo
    have hinv : (Bench.Tier1ODE.psi (clock (load plan w d' r)))⁻¹ ≤ Real.exp UShort := by
      rw [inv_le_comm₀ hpsi_pos (Real.exp_pos UShort)]; simpa [Real.exp_neg] using hpsi_lo
    have hdiv_le : shortLoadStep plan r w d' / Bench.Tier1ODE.psi (clock (load plan w d' r)) ≤
        2 * Real.exp UShort * plan.increment r := by
      rw [div_eq_mul_inv]
      calc
        shortLoadStep plan r w d' * (Bench.Tier1ODE.psi (clock (load plan w d' r)))⁻¹
          ≤ (2 * plan.increment r) * Real.exp UShort :=
              mul_le_mul hload_step hinv (inv_nonneg.mpr hpsi_pos.le) (by linarith)
        _ = _ := by ring
    have hδ_le : δ_val ≤ (2 * Real.exp UShort + 1) * plan.increment r := by
      have hg1 : g3ShortErrCoeff n r ≤ 1 := g3ShortErrCoeff_le_one n r
      have hp1 : pmax ≤ plan.increment r := by
        have hpow1 : (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow1 hinc_nn
      have hnn : 0 ≤ 2 * Real.exp UShort * plan.increment r := by positivity
      have hmul := mul_le_mul_of_nonneg_left hg1 hnn
      have hsum := add_le_add hmul hp1
      exact hsum.trans_eq (by ring)
    have hsub : shortSampleMass plan r st w d' -
        shortLoadStep plan r w d' / Bench.Tier1ODE.psi (clock (load plan w d' r)) ≤ δ_val :=
      (abs_le.mp hδw).2
    linarith [hsub, hdiv_le, hδ_le]
  have hsm_nn : 0 ≤ shortSampleMass plan r st w d' := by
    unfold shortSampleMass
    have hinc_p : 0 ≤ (schedule plan).increment r := by
      rw [NibbleP0Observable.schedule_certifiedPlan_eq]; exact hinc_sc
    have hshort_p : ∀ x, 0 ≤ (schedule plan).shortSurvival r x := by
      intro x; rw [NibbleP0Observable.schedule_certifiedPlan_eq]; exact hshort_sc x
    exact Finset.sum_nonneg fun z _ =>
      roundProbs_nonneg (schedule plan) r st hinc_p hshort_p (fun x => (hlong_p x).le) z
  have hsm_sq : 2 * shortSampleMass plan r st w d' ^ 2 ≤
      2 * (4 * Real.exp UShort + 1) ^ 2 * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
    have hsq := pow_le_pow_left₀ hsm_nn hsm_le 2
    have h1 : 2 * shortSampleMass plan r st w d' ^ 2 ≤
        2 * (4 * Real.exp UShort + 1) ^ 2 * plan.increment r ^ 2 := by
      rw [mul_pow] at hsq
      exact (mul_le_mul_of_nonneg_left hsq zero_le_two).trans_eq (by ring)
    have h2 : plan.increment r ^ 2 ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
      have hstep1 : plan.increment r ^ 2 ≤ plan.increment r * (n : ℝ) ^ (-eta0 / 5) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hinc_le hinc_nn
      have hnn : 0 ≤ plan.increment r * (n : ℝ) ^ (-eta0 / 5) :=
        mul_nonneg hinc_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      exact hstep1.trans (by
        calc
          plan.increment r * (n : ℝ) ^ (-eta0 / 5)
            = (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) * 1 := (mul_one _).symm
          _ ≤ (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) * (1 + Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left h1log hnn
          _ = plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by ring)
    exact h1.trans ((mul_le_mul_of_nonneg_left h2
      (show 0 ≤ 2 * (4 * Real.exp UShort + 1) ^ 2 by positivity)).trans_eq (by ring))
  have hδ_pos : 0 ≤ δ_val + shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3 := by
    have h1 : 0 ≤ δ_val := add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _)) hinc_nn) (g3ShortErrCoeff_nonneg n r))
      hpmax_nn
    have h2 : 0 ≤ shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3 :=
      div_nonneg (sq_nonneg _) (pow_nonneg cShortGap_pos.le 3)
    exact add_nonneg h1 h2
  have hfac : (2 + (clock (load plan w d' (r + 1)) - clock (load plan w d' r))) *
      (δ_val + shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3) ≤
      (2 + UShort) * (2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
        (1 + 4 / cShortGap ^ 3) * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)) := by
    have h1 := mul_le_mul_of_nonneg_right
      (show 2 + (clock (load plan w d' (r + 1)) - clock (load plan w d' r)) ≤ 2 + UShort by linarith) hδ_pos
    have hp_le : pmax ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
      have hnn : 0 ≤ plan.increment r * (n : ℝ) ^ (-eta0 / 5) :=
        mul_nonneg hinc_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      calc
        pmax ≤ plan.increment r * (n : ℝ) ^ (-eta0 / 5) := mul_le_mul_of_nonneg_left hpow_le hinc_nn
        _ = (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) * 1 := (mul_one _).symm
        _ ≤ (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) * (1 + Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1log hnn
        _ = plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by ring
    have hls_le : shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3 ≤
        (4 / cShortGap ^ 3) * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
      have hnn : 0 ≤ (4 / cShortGap ^ 3) * plan.increment r * (n : ℝ) ^ (-eta0 / 5) := by
        have := cShortGap_pos; positivity
      calc
        shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3
          ≤ (4 / cShortGap ^ 3) * plan.increment r * (n : ℝ) ^ (-eta0 / 5) := hload_sq
        _ = ((4 / cShortGap ^ 3) * plan.increment r * (n : ℝ) ^ (-eta0 / 5)) * 1 := (mul_one _).symm
        _ ≤ ((4 / cShortGap ^ 3) * plan.increment r * (n : ℝ) ^ (-eta0 / 5)) * (1 + Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1log hnn
        _ = (4 / cShortGap ^ 3) * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by ring
    have hsum_in : δ_val + shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3 ≤
        2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
          (1 + 4 / cShortGap ^ 3) * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
      calc
        δ_val + shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3
          = 2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
              (pmax + shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3) := by
              dsimp only [δ_val, pmax]; ring
        _ ≤ 2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
              (plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) +
                (4 / cShortGap ^ 3) * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)) :=
              add_le_add le_rfl (add_le_add hp_le hls_le)
        _ = _ := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left hsum_in (by linarith [UShort_nonneg]))
  exact (add_le_add hsm_sq hfac).trans_eq (by ring)

end NibbleP0Drift
