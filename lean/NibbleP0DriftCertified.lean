import NibbleP0DriftHelpers

/-! Certified two-sided one-step conditional drift bound `p0Observable_certified_step_drift_le`. -/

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

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst UShort cShortGap

/-- Certified two-sided one-step conditional drift bound for `p0Observable` on `P`-good states. -/
theorem p0Observable_certified_step_drift_le :
    ∀ᶠ n : ℕ in atTop, ∀ horizon ≤ R₀ n, ∀ r < horizon, ∀ st : State,
      Reachable (sc₀ n) r 0 initial st →
      GoodPrefix (sc₀ n) (P n) r st →
      (r = 0 ∧ st = initial ∨ P n r st) →
      |expectationFrom (sc₀ n)
          (fun out => p0Observable (certifiedPlan cutoff0 eta0 n) (r + 1) horizon out) 1 r st -
        p0Observable (certifiedPlan cutoff0 eta0 n) r horizon st| ≤
        p0DriftRate n r * p0Observable (certifiedPlan cutoff0 eta0 n) r horizon st := by
  filter_upwards [eventually_ge_atTop (max 3 cutoff0), certifiedSchedule_setup cutoff0 eta0,
    sampling_le_of_P_or_zero, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active, offDiagPairMass_le_of_active] with
    n hn hsetup hsamp hlong_pos hlongR hoff
  obtain ⟨_, _, hinc_sc, hshort_sc⟩ := hsetup
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hcut_n : cutoff0 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hpow_le : (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) ≤ (n : ℝ) ^ (-eta0 / 5) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
  intro horizon hhor r hrh st hreach hgp hst
  have hrR : r < R₀ n := lt_of_lt_of_le hrh hhor
  let plan := certifiedPlan cutoff0 eta0 n
  have hinc_nn : 0 ≤ plan.increment r := certified_increment_nonneg n r
  have hinc_le : plan.increment r ≤ (n : ℝ) ^ (-eta0 / 5) := by
    rw [NibbleMedLineGamma.certifiedPlan_increment_eq n r]
    exact certifiedSchedule_increment_le cutoff0 eta0 n r hn1
  have hlong_p : ∀ z, 0 < st.longSurvival z := hlong_pos r st hreach hgp
  let pmax : ℝ := plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)
  have hpmax_nn : 0 ≤ pmax := mul_nonneg hinc_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hcap_p : ∀ z, sampling (sc₀ n) r st z ≤ pmax := (hsamp r st hst).1
  have hcap_half : ∀ z, sampling (sc₀ n) r st z ≤ 1 / 2 := (hsamp r st hst).2
  let δ_val : ℝ := 2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r + pmax
  have hδ_bound : ∀ w ∈ plan.grid ∩ plan.rectangle horizon,
      OpenFlipWitness.IsOpen (st.raw : Set Point) w →
      ∀ d' ∈ shortDirections cutoff0,
        |shortSampleMass plan r st w d' -
          shortLoadStep plan r w d' / Bench.Tier1ODE.psi (clock (load plan w d' r))| ≤ δ_val := by
    intro w hw ho d' hd'_mem
    have hwG : w ∈ RawNibbleTarget.grid n := by
      rw [← certifiedPlan_grid_eq n]; exact (Finset.mem_inter.mp hw).1
    exact p0_shortSampleMass_err_le hn1 hcut_n (hinc_sc 0) (hshort_sc 0) hst hlong_p
      hpmax_nn hcap_p hcap_half hwG hd'_mem ho
  have hw_act_of_mem : ∀ w ∈ plan.grid ∩ plan.rectangle horizon, w ∈ activeVertices n r := by
    intro w hw
    have hw_rect : w ∈ plan.rectangle horizon := (Finset.mem_inter.mp hw).2
    have hm_sub : plan.rectangle horizon ⊆ activeVertices n horizon := by
      rw [certifiedPlan_rectangle_eq]
      exact rectangle_subset_activeVertices n horizon
    exact activeVertices_anti (Nat.le_of_lt hrh) (hm_sub hw_rect)
  have hR_all : ∀ w ∈ plan.grid ∩ plan.rectangle horizon,
      OpenFlipWitness.IsOpen (st.raw : Set Point) w → 1 / 2 ≤ longRatio plan r st w :=
    fun w hw ho => hlongR r hrR st hreach hst w (hw_act_of_mem w hw) ho
  have hstep := p0Observable_step_drift_le hcut_n (by omega : r + 1 ≤ horizon) st hlong_p hR_all
    (fun _ _ => δ_val) hδ_bound
  dsimp only at hstep
  rw [NibbleP0Observable.schedule_certifiedPlan_eq n] at hstep
  let E_main : ℝ :=
    ((shortDirections cutoff0).card : ℝ) * shortFactorCap ^ ((shortDirections cutoff0).card + 1) *
      (2 + UShort) * (2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r)
  let E_sec : ℝ :=
    (certifiedVertexCap * (1 + activeCodegConst) +
      ((shortDirections cutoff0).card : ℝ) * shortFactorCap ^ ((shortDirections cutoff0).card + 1) *
        (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3))) *
      plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)
  have hnum_le : ∀ w ∈ plan.grid ∩ plan.rectangle horizon,
      OpenFlipWitness.IsOpen (st.raw : Set Point) w →
      certifiedVertexCap * exceptionalDrawMean (sc₀ n) r st w +
        certifiedShortProductError n r st w (fun _ => δ_val) ≤ E_main + E_sec := by
    intro w hw ho
    have hex : exceptionalDrawMean (sc₀ n) r st w ≤
        (1 + activeCodegConst) * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
      have h1 := exceptionalDrawMean_le plan r st w hpmax_nn
        (by rw [NibbleP0Observable.schedule_certifiedPlan_eq]; exact fun z => hcap_p z.1) hinc_nn (fun z => (hlong_p z).le)
      rw [NibbleP0Observable.schedule_certifiedPlan_eq n, certifiedPlan_rectangle_eq n r] at h1
      have hoff_w := hoff r hrR st hreach hst w (hw_act_of_mem w hw) ho
      have hp_le : pmax ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
        have hnn : 0 ≤ plan.increment r * (n : ℝ) ^ (-eta0 / 5) :=
          mul_nonneg hinc_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        calc
          pmax ≤ plan.increment r * (n : ℝ) ^ (-eta0 / 5) := mul_le_mul_of_nonneg_left hpow_le hinc_nn
          _ = (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) * 1 := (mul_one _).symm
          _ ≤ (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) * (1 + Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left h1log hnn
          _ = plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by ring
      have hq_le : plan.increment r ^ 2 * offDiagPairMass (sc₀ n) r st w ((sc₀ n).rectangle r) ≤
          activeCodegConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
        calc
          plan.increment r ^ 2 * offDiagPairMass (sc₀ n) r st w ((sc₀ n).rectangle r)
            ≤ plan.increment r ^ 2 * (activeCodegConst * (1 + Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hoff_w (sq_nonneg _)
          _ = (plan.increment r * plan.increment r) * (activeCodegConst * (1 + Real.log (n : ℝ))) := by rw [sq]
          _ ≤ (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) * (activeCodegConst * (1 + Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinc_le hinc_nn)
                  (mul_nonneg activeCodegConst_nonneg (by linarith))
          _ = _ := by ring
      exact h1.trans ((add_le_add hp_le hq_le).trans_eq (by ring))
    have hprod_err : certifiedShortProductError n r st w (fun _ => δ_val) ≤
        E_main +
        ((shortDirections cutoff0).card : ℝ) * shortFactorCap ^ ((shortDirections cutoff0).card + 1) *
          (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3)) *
          plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
      unfold certifiedShortProductError
      dsimp only
      have hsum_le : ∑ d' ∈ shortDirections cutoff0, shortFactorError plan r st w d' δ_val ≤
          ((shortDirections cutoff0).card : ℝ) * (shortFactorCap *
            ((2 + UShort) * (2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r) +
              (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3)) *
                plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5))) := by
        calc
          ∑ d' ∈ shortDirections cutoff0, shortFactorError plan r st w d' δ_val
            ≤ ∑ _d' ∈ shortDirections cutoff0, (shortFactorCap *
                ((2 + UShort) * (2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r) +
                  (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3)) *
                    plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5))) :=
                Finset.sum_le_sum fun d' hd' =>
                  p0_shortFactorError_le hn1 hcut_n (hinc_sc r) (hshort_sc r) hinc_le hlong_p hd'
                    (hδ_bound w hw ho d' hd')
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hpow_nn : 0 ≤ shortFactorCap ^ (shortDirections cutoff0).card :=
        pow_nonneg (zero_le_one.trans one_le_shortFactorCap) _
      calc
        shortFactorCap ^ (shortDirections cutoff0).card *
            ∑ d' ∈ shortDirections cutoff0, shortFactorError plan r st w d' δ_val
          ≤ shortFactorCap ^ (shortDirections cutoff0).card *
              (((shortDirections cutoff0).card : ℝ) * (shortFactorCap *
                ((2 + UShort) * (2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r) +
                  (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3)) *
                    plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)))) :=
              mul_le_mul_of_nonneg_left hsum_le hpow_nn
        _ = E_main +
            ((shortDirections cutoff0).card : ℝ) * shortFactorCap ^ ((shortDirections cutoff0).card + 1) *
              (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3)) *
              plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
            dsimp only [E_main]
            have hpow_eq : shortFactorCap ^ ((shortDirections cutoff0).card + 1) =
                shortFactorCap ^ (shortDirections cutoff0).card * shortFactorCap := pow_succ _ _
            rw [hpow_eq]
            generalize shortFactorCap ^ (shortDirections cutoff0).card = sfPow
            ring
    have hcap_nn : 0 ≤ certifiedVertexCap := by
      unfold certifiedVertexCap
      have := zero_le_one.trans one_le_shortFactorCap
      positivity
    have hmul_ex := mul_le_mul_of_nonneg_left hex hcap_nn
    exact (add_le_add hmul_ex hprod_err).trans_eq (by
      dsimp only [E_main, E_sec]
      generalize shortFactorCap ^ ((shortDirections cutoff0).card + 1) = sfPow1
      ring)
  have hrate_eq : (E_main + E_sec) / certifiedHarmonicLower = p0DriftRate n r := by
    unfold p0DriftRate p0MainConst p0SecConst
    dsimp only [E_main, E_sec]
    generalize shortFactorCap ^ ((shortDirections cutoff0).card + 1) = sfPow1
    ring
  refine hstep.trans ?_
  have hterm_le : ∀ w ∈ (plan.grid ∩ plan.rectangle horizon).filter
      (fun w => OpenFlipWitness.IsOpen (st.raw : Set Point) w),
      (certifiedVertexCap * exceptionalDrawMean (sc₀ n) r st w +
        certifiedShortProductError n r st w (fun _ => δ_val)) / compensator (sc₀ n) r st w ≤
      p0DriftRate n r * (vertexHarmonic plan st.raw r horizon w / compensator (sc₀ n) r st w) := by
    intro w hw
    obtain ⟨hw_mem, ho⟩ := Finset.mem_filter.mp hw
    have hcomp_pos : 0 < compensator (sc₀ n) r st w := by
      unfold compensator
      have hsc : sc₀ n = schedule plan := (NibbleP0Observable.schedule_certifiedPlan_eq n).symm
      rw [hsc, schedule_shortSurvival_eq]
      exact mul_pos (shortWeight_pos plan r w) (hlong_p w)
    have hH_lo : certifiedHarmonicLower ≤ vertexHarmonic plan st.raw r horizon w :=
      (certified_vertexHarmonic_bounds hcut_n (Nat.le_of_lt hrh) st w ho).1
    have hrate_nn : 0 ≤ p0DriftRate n r := p0DriftRate_nonneg n r
    have hnum_bound : certifiedVertexCap * exceptionalDrawMean (sc₀ n) r st w +
        certifiedShortProductError n r st w (fun _ => δ_val) ≤
        p0DriftRate n r * vertexHarmonic plan st.raw r horizon w := by
      calc
        certifiedVertexCap * exceptionalDrawMean (sc₀ n) r st w +
            certifiedShortProductError n r st w (fun _ => δ_val)
          ≤ E_main + E_sec := hnum_le w hw_mem ho
        _ = p0DriftRate n r * certifiedHarmonicLower := by
            rw [← hrate_eq, div_mul_cancel₀ _ certifiedHarmonicLower_pos.ne']
        _ ≤ p0DriftRate n r * vertexHarmonic plan st.raw r horizon w :=
            mul_le_mul_of_nonneg_left hH_lo hrate_nn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum_bound hcomp_pos.le
  calc
    (1 / (plan.side : ℝ)) *
        ∑ w ∈ (plan.grid ∩ plan.rectangle horizon).filter (fun w => OpenFlipWitness.IsOpen (st.raw : Set Point) w),
          (certifiedVertexCap * exceptionalDrawMean (sc₀ n) r st w +
            certifiedShortProductError n r st w (fun _ => δ_val)) / compensator (sc₀ n) r st w
      ≤ (1 / (plan.side : ℝ)) *
          ∑ w ∈ (plan.grid ∩ plan.rectangle horizon).filter (fun w => OpenFlipWitness.IsOpen (st.raw : Set Point) w),
            p0DriftRate n r * (vertexHarmonic plan st.raw r horizon w / compensator (sc₀ n) r st w) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le)
          (div_nonneg zero_le_one (Nat.cast_nonneg _))
    _ = p0DriftRate n r * p0Observable plan r horizon st := by
        unfold p0Observable
        rw [← Finset.mul_sum, Finset.sum_filter, NibbleP0Observable.schedule_certifiedPlan_eq n]
        ring

end NibbleP0Drift
