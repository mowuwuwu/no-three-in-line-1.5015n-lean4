import NibbleG3Proxy

/-! Certified one-step conditional upper drift for `medLineObservable` on `GoodPrefix`
histories. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 150000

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
open NibbleBitExposure NibbleBitRoundLaw NibbleBitCentering
open NibbleGammaSystem NibbleGammaPairBounds NibbleReplayBridge NibbleRoundDriftProbability
open NibbleP1DirectionSplit NibbleRound0Codegree
open NibbleCertifiedActiveCountClosure NibbleG3shortClosure NibbleG3shortFreedman
open NibbleG3UpperBridge NibbleG3Observable NibbleG3LineFactor NibbleG3Proxy
open NibbleOverlapFactors NibbleDirectionIndependence
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine PrefixBernoulli Filter
open scoped BigOperators Classical Topology

namespace NibbleG3Drift

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] certifiedHarmonicLower shortFactorCap UShort cShortGap

/-- Leading drift constant for `medLineObservable`. -/
noncomputable def medMainConst : ℝ :=
  ((shortDirections cutoff0).card : ℝ) *
    shortFactorCap ^ ((shortDirections cutoff0).card + 1) *
    (1 + UShort) ^ (shortDirections cutoff0).card *
    ((2 + UShort) * (2 * Real.exp UShort))

/-- Secondary drift constant for `medLineObservable`. -/
noncomputable def medSecConst : ℝ :=
  ((shortDirections cutoff0).card : ℝ) *
    shortFactorCap ^ ((shortDirections cutoff0).card + 1) *
    (1 + UShort) ^ (shortDirections cutoff0).card *
    (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3))

theorem medMainConst_nonneg : 0 ≤ medMainConst := by
  unfold medMainConst
  have h1 : 0 ≤ shortFactorCap := zero_le_one.trans one_le_shortFactorCap
  have h2 : 0 ≤ 1 + UShort := by linarith [UShort_nonneg]
  have h3 : 0 ≤ 2 + UShort := by linarith [UShort_nonneg]
  positivity

theorem medSecConst_nonneg : 0 ≤ medSecConst := by
  unfold medSecConst
  have h1 : 0 ≤ shortFactorCap := zero_le_one.trans one_le_shortFactorCap
  have h2 : 0 ≤ 1 + UShort := by linarith [UShort_nonneg]
  have h3 : 0 ≤ 2 + UShort := by linarith [UShort_nonneg]
  have h4 : 0 < cShortGap := cShortGap_pos
  positivity

/-- Step drift rate coefficient at `(n, r)` for `medLineObservable`. -/
noncomputable def medDriftRate (n r : ℕ) : ℝ :=
  medMainConst * (certifiedPlan cutoff0 eta0 n).increment r * g3ShortErrCoeff n r +
    medSecConst * (certifiedPlan cutoff0 eta0 n).increment r * (n : ℝ) ^ (-eta0 / 5)

theorem medDriftRate_nonneg (n r : ℕ) : 0 ≤ medDriftRate n r := by
  unfold medDriftRate
  have hinc := certified_increment_nonneg n r
  have hm := medMainConst_nonneg
  have hs := medSecConst_nonneg
  have he := g3ShortErrCoeff_nonneg n r
  have hrp : 0 ≤ (n : ℝ) ^ (-eta0 / 5) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  exact add_nonneg (mul_nonneg (mul_nonneg hm hinc) he) (mul_nonneg (mul_nonneg hs hinc) hrp)

private theorem lineSupport_card_lt_two_of_isOpen' {drawn : Finset Point} {w d' : Point}
    (ho : OpenFlipWitness.IsOpen (drawn : Set Point) w) (hd'_ne : d' ≠ (0, 0)) :
    (lineSupport drawn w d').card < 2 := by
  by_contra hge
  push Not at hge
  have h1 : 1 < (lineSupport drawn w d').card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  have ha_mem := Finset.mem_filter.mp ha
  have hb_mem := Finset.mem_filter.mp hb
  have ha_raw : a ∈ (drawn : Set Point) := (Finset.mem_erase.mp ha_mem.1).2
  have hb_raw : b ∈ (drawn : Set Point) := (Finset.mem_erase.mp hb_mem.1).2
  have hdet : det w a b = 0 := by
    have hda : detFromLine w d' a = 0 := ha_mem.2
    have hdb : detFromLine w d' b = 0 := hb_mem.2
    unfold detFromLine at hda hdb
    unfold det
    have h1' : d'.1 * ((a.1 - w.1) * (b.2 - w.2) - (a.2 - w.2) * (b.1 - w.1)) = 0 := by
      linear_combination (a.1 - w.1) * hdb - (b.1 - w.1) * hda
    have h2' : d'.2 * ((a.1 - w.1) * (b.2 - w.2) - (a.2 - w.2) * (b.1 - w.1)) = 0 := by
      linear_combination (a.2 - w.2) * hdb - (b.2 - w.2) * hda
    by_contra hnz
    exact hd'_ne (Prod.ext ((mul_eq_zero.mp h1').resolve_right hnz)
      ((mul_eq_zero.mp h2').resolve_right hnz))
  exact ho.2 a ha_raw b hb_raw hab hdet

private theorem shortFactorError_med_le {n r : ℕ} (hn1 : 1 ≤ n) (hcut_n : cutoff0 ≤ n)
    (st : State) (w d' : Point) (hd'_mem : d' ∈ shortDirections cutoff0)
    (hlong_p : ∀ z, 0 < st.longSurvival z)
    (hinc_le : (certifiedPlan cutoff0 eta0 n).increment r ≤ (n : ℝ) ^ (-eta0 / 5))
    (hδw : let plan := certifiedPlan cutoff0 eta0 n
      |shortSampleMass plan r st w d' - shortLoadStep plan r w d' /
        Bench.Tier1ODE.psi (clock (load plan w d' r))| ≤
      2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
        plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)) :
    let plan := certifiedPlan cutoff0 eta0 n
    let δ_val := 2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
      plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)
    shortFactorError plan r st w d' δ_val ≤
      shortFactorCap *
        ((2 + UShort) * (2 * Real.exp UShort) * plan.increment r * g3ShortErrCoeff n r +
          (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3)) *
            plan.increment r * (n : ℝ) ^ (-eta0 / 5)) := by
  intro plan δ_val
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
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
    rw [certifiedPlan_grid_eq n, certifiedPlan_side_eq n, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hdiv hinc_nn).trans_eq (by ring)
  have hload_nn : 0 ≤ shortLoadStep plan r w d' := by
    unfold shortLoadStep; exact div_nonneg (mul_nonneg hinc_nn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hinc_sq : plan.increment r ^ 2 ≤ plan.increment r * (n : ℝ) ^ (-eta0 / 5) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hinc_le hinc_nn
  have hload_sq : shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3 ≤
      (4 / cShortGap ^ 3) * (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) := by
    have hsq : shortLoadStep plan r w d' ^ 2 ≤ 4 * plan.increment r ^ 2 := by
      have h1 := pow_le_pow_left₀ hload_nn hload_step 2
      rw [mul_pow] at h1; norm_num at h1; exact h1
    have hsq2 : 4 * plan.increment r ^ 2 ≤ 4 * (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) :=
      mul_le_mul_of_nonneg_left hinc_sq (by norm_num)
    have hpos : 0 < cShortGap ^ 3 := pow_pos cShortGap_pos 3
    calc
      shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3
        ≤ (4 * (plan.increment r * (n : ℝ) ^ (-eta0 / 5))) / cShortGap ^ 3 :=
            div_le_div_of_nonneg_right (hsq.trans hsq2) hpos.le
      _ = _ := by rw [mul_div_right_comm]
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
      have h1 : 2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r ≤
          2 * Real.exp UShort * plan.increment r := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hg1
          (mul_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _)) hinc_nn)
      dsimp only [δ_val]
      calc
        2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r + pmax
          ≤ 2 * Real.exp UShort * plan.increment r + plan.increment r := add_le_add h1 hp1
        _ = (2 * Real.exp UShort + 1) * plan.increment r := by ring
    have hδw_ub : shortSampleMass plan r st w d' -
        shortLoadStep plan r w d' / Bench.Tier1ODE.psi (clock (load plan w d' r)) ≤ δ_val :=
      (abs_le.mp hδw).2
    calc
      shortSampleMass plan r st w d'
        ≤ shortLoadStep plan r w d' / Bench.Tier1ODE.psi (clock (load plan w d' r)) + δ_val := by
            linarith
      _ ≤ 2 * Real.exp UShort * plan.increment r + (2 * Real.exp UShort + 1) * plan.increment r :=
            add_le_add hdiv_le hδ_le
      _ = (4 * Real.exp UShort + 1) * plan.increment r := by ring
  have hsm_nn : 0 ≤ shortSampleMass plan r st w d' := by
    unfold shortSampleMass
    exact Finset.sum_nonneg fun z _ => roundProbs_nonneg _ _ _
      (by rw [NibbleMedLineGamma.schedule_certifiedPlan_eq, ← NibbleG3shortFreedman.certifiedPlan_increment_eq]; exact hinc_nn)
      (fun x => schedule_shortSurvival_nonneg plan r x) (fun x => (hlong_p x).le) z
  have hsm_sq : 2 * shortSampleMass plan r st w d' ^ 2 ≤
      2 * (4 * Real.exp UShort + 1) ^ 2 * (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) := by
    have hsq := pow_le_pow_left₀ hsm_nn hsm_le 2
    rw [mul_pow] at hsq
    have h1 := mul_le_mul_of_nonneg_left hsq zero_le_two
    have h2 := mul_le_mul_of_nonneg_left hinc_sq (mul_nonneg zero_le_two (sq_nonneg (4 * Real.exp UShort + 1)))
    linarith
  have hδ_pos : 0 ≤ δ_val + shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3 :=
    add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _)) hinc_nn)
        (g3ShortErrCoeff_nonneg n r)) hpmax_nn)
      (div_nonneg (sq_nonneg _) (pow_nonneg cShortGap_pos.le 3))
  have hfac : (2 + (clock (load plan w d' (r + 1)) - clock (load plan w d' r))) *
      (δ_val + shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3) ≤
      (2 + UShort) * (2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
        (1 + 4 / cShortGap ^ 3) * (plan.increment r * (n : ℝ) ^ (-eta0 / 5))) := by
    have h1 := mul_le_mul_of_nonneg_right
      (show 2 + (clock (load plan w d' (r + 1)) - clock (load plan w d' r)) ≤ 2 + UShort by linarith) hδ_pos
    have hp_le : pmax ≤ plan.increment r * (n : ℝ) ^ (-eta0 / 5) :=
      mul_le_mul_of_nonneg_left hpow_le hinc_nn
    have hsum_in : δ_val + shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3 ≤
        2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
          (1 + 4 / cShortGap ^ 3) * (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) := by
      dsimp only [δ_val]
      calc
        2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r + pmax +
            shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3
          ≤ 2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
              plan.increment r * (n : ℝ) ^ (-eta0 / 5) +
              4 / cShortGap ^ 3 * (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) :=
            add_le_add (add_le_add le_rfl hp_le) hload_sq
        _ = _ := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left hsum_in (by linarith [UShort_nonneg]))
  calc
    2 * shortSampleMass plan r st w d' ^ 2 +
        (2 + (clock (load plan w d' (r + 1)) - clock (load plan w d' r))) *
          (δ_val + shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3)
      ≤ 2 * (4 * Real.exp UShort + 1) ^ 2 * (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) +
          (2 + UShort) * (2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
            (1 + 4 / cShortGap ^ 3) * (plan.increment r * (n : ℝ) ^ (-eta0 / 5))) :=
          add_le_add hsm_sq hfac
    _ = _ := by ring

private theorem certifiedMedShortProductError_med_le {n r : ℕ} (hn1 : 1 ≤ n) (hcut_n : cutoff0 ≤ n)
    (st : State) (w : Point) (hlong_p : ∀ z, 0 < st.longSurvival z)
    (hinc_le : (certifiedPlan cutoff0 eta0 n).increment r ≤ (n : ℝ) ^ (-eta0 / 5))
    (hδ_all : ∀ d' ∈ shortDirections cutoff0,
      let plan := certifiedPlan cutoff0 eta0 n
      |shortSampleMass plan r st w d' - shortLoadStep plan r w d' /
        Bench.Tier1ODE.psi (clock (load plan w d' r))| ≤
      2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
        plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)) :
    let plan := certifiedPlan cutoff0 eta0 n
    let δ_val := 2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
      plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)
    certifiedMedShortProductError n r st w (fun _ => δ_val) *
        (1 + UShort) ^ (shortDirections cutoff0).card ≤
      medDriftRate n r := by
  intro plan δ_val
  have hsum_e := Finset.sum_le_sum fun d' hd' =>
    shortFactorError_med_le hn1 hcut_n st w d' hd' hlong_p hinc_le (hδ_all d' hd')
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_e
  have hmul : certifiedMedShortProductError n r st w (fun _ => δ_val) ≤
      shortFactorCap ^ (shortDirections cutoff0).card *
        (((shortDirections cutoff0).card : ℝ) * (shortFactorCap *
          ((2 + UShort) * (2 * Real.exp UShort) * plan.increment r * g3ShortErrCoeff n r +
            (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3)) *
              plan.increment r * (n : ℝ) ^ (-eta0 / 5)))) := by
    unfold certifiedMedShortProductError
    exact mul_le_mul_of_nonneg_left hsum_e
      (pow_nonneg (zero_le_one.trans one_le_shortFactorCap) (shortDirections cutoff0).card)
  have hmul2 := mul_le_mul_of_nonneg_right hmul
    (pow_nonneg (by linarith [UShort_nonneg] : (0 : ℝ) ≤ 1 + UShort) (shortDirections cutoff0).card)
  refine hmul2.trans_eq ?_
  unfold medDriftRate medMainConst medSecConst
  rw [pow_succ shortFactorCap (shortDirections cutoff0).card]
  generalize shortFactorCap ^ (shortDirections cutoff0).card = p1
  generalize (1 + UShort) ^ (shortDirections cutoff0).card = p2
  generalize ((shortDirections cutoff0).card : ℝ) = D
  ring

private theorem shortSampleMass_med_bound {n r : ℕ} (hn1 : 1 ≤ n) (hcut_n : cutoff0 ≤ n)
    (st : State) (hst : (r = 0 ∧ st = initial) ∨ P n r st)
    (hlong_p : ∀ z, 0 < st.longSurvival z)
    (hsamp_r : (∀ z, sampling (sc₀ n) r st z ≤
        (certifiedPlan cutoff0 eta0 n).increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)) ∧
      (∀ z, sampling (sc₀ n) r st z ≤ 1 / 2))
    {w d' : Point} (hwG : w ∈ RawNibbleTarget.grid n) (hd'_mem : d' ∈ shortDirections cutoff0)
    (hwOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) w) :
    let plan := certifiedPlan cutoff0 eta0 n
    |shortSampleMass plan r st w d' - shortLoadStep plan r w d' /
      Bench.Tier1ODE.psi (clock (load plan w d' r))| ≤
    2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
      plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) := by
  intro plan
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hinc_nn : 0 ≤ plan.increment r := certified_increment_nonneg n r
  let pmax : ℝ := plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)
  have hpmax_nn : 0 ≤ pmax := mul_nonneg hinc_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hcap_half : ∀ z : (sc₀ n).grid, sampling (sc₀ n) r st z.val ≤ 1 / 2 := fun z => hsamp_r.2 z.val
  have hmax_le2 : max (((lineVertices (plan.grid ∩ plan.rectangle r) w d').card : ℝ) / plan.side)
      (g3Floor n) ≤ 2 := by
    refine max_le ?_ ((Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])).trans (by norm_num))
    rw [certifiedPlan_grid_eq, certifiedPlan_side_eq]
    exact lineVertices_rect_card_div_le_two hn1 hcut_n (plan.rectangle r) w d' hd'_mem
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
            dsimp only [sc₀]
            rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n]
            simp [compensator, initial, schedule_shortSurvival_eq, shortWeight_initial]
          rw [hc, mul_one, sc₀_side_eq, certifiedPlan_side_eq]
        rw [Finset.sum_congr rfl hcomp, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hmass : shortSampleMass plan 0 initial w d' =
          plan.increment 0 * hittingWeight (sc₀ n) 0 initial (lineVertices plan.grid w d') -
            (if w ∈ candidates (sc₀ n) 0 initial then sampling (sc₀ n) 0 initial w else 0) :=
        shortSampleMass_eq_increment_mul_hittingWeight_sub hn1 initial w d' hcap_half
      rw [hmass, hhit0, hpsi0, div_one]
      have heq : plan.increment 0 *
          (((lineVertices (plan.grid ∩ plan.rectangle 0) w d').card : ℝ) / plan.side) =
          shortLoadStep plan 0 w d' := by unfold shortLoadStep; ring
      rw [heq, sub_sub_cancel_left, abs_neg]
      split_ifs with hwC
      · have hs_nn : 0 ≤ sampling (sc₀ n) 0 initial w :=
          sampling_nonneg _ _ _ _
            (by rw [← NibbleG3shortFreedman.certifiedPlan_increment_eq]; exact hinc_nn)
            (by dsimp only [sc₀]
                rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n]
                exact schedule_shortSurvival_nonneg _ _ _)
            (by simp [initial])
        rw [abs_of_nonneg hs_nn]
        exact hsamp_r.1 w
      · rw [abs_zero]; exact hpmax_nn
    exact h0_direct.trans (le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _)) hinc_nn)
        (g3ShortErrCoeff_nonneg n 0)))
  · have hg3 := shortSampleMass_abs_sub_le_of_G3short hcut_n (P_g3short hP) hwG hd'_mem hwOpen
      (hlong_p w).le hcap_half
    dsimp only at hg3
    have h1 : Real.exp UShort * plan.increment r * g3ShortErrCoeff n r *
        max (((lineVertices (plan.grid ∩ plan.rectangle r) w d').card : ℝ) / plan.side) (g3Floor n) ≤
        2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r := by
      have hnn : 0 ≤ Real.exp UShort * plan.increment r * g3ShortErrCoeff n r :=
        mul_nonneg (mul_nonneg (Real.exp_nonneg _) hinc_nn) (g3ShortErrCoeff_nonneg n r)
      have := mul_le_mul_of_nonneg_left hmax_le2 hnn
      linarith
    have h2 : (if w ∈ candidates (sc₀ n) r st then sampling (sc₀ n) r st w else 0) ≤ pmax := by
      split_ifs
      · exact hsamp_r.1 w
      · exact hpmax_nn
    exact hg3.trans (add_le_add h1 h2)

/-- **Certified one-step upper drift** for `medLineObservable` on `GoodPrefix` histories. -/
theorem medLineObservable_step_drift_le :
    ∀ᶠ n : ℕ in atTop, ∀ (m r : ℕ), r < m → m ≤ R₀ n →
      ∀ st, Reachable (sc₀ n) r 0 initial st →
      GoodPrefix (sc₀ n) (P n) r st →
      ∀ v ∈ RawNibbleTarget.grid n,
      ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        let plan := certifiedPlan cutoff0 eta0 n
        (lineVertices plan.grid v d ∩ st.raw).card ≤ 1 →
        expect (roundProbs (sc₀ n) r st)
            (fun bits => medLineObservable plan (r + 1) m (transition (sc₀ n) r st bits) v d) -
            medLineObservable plan r m st v d ≤
          medDriftRate n r * medLineObservable plan r m st v d := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    sampling_le_of_P_or_zero, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active] with n hn3 hcut hsamp hlong_pos hlongR
  have hn1 : 1 ≤ n := by omega
  have hcut_n : cutoff0 ≤ n := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  intro m r hrm hmR st hreach hgood v hv d hd plan hcard
  have hrR : r < R₀ n := lt_of_lt_of_le hrm hmR
  obtain ⟨hd_aStar, hd_gt⟩ := Finset.mem_filter.mp hd
  obtain ⟨_, hprim, _, _⟩ := shortDirection_data hd_aStar
  have hst : (r = 0 ∧ st = initial) ∨ P n r st := by
    cases r with
    | zero => left; exact ⟨rfl, (reachable_replay (sc₀ n) 0 st hreach).symm⟩
    | succ q =>
      right
      have hdec := reachable_replay (sc₀ n) (q + 1) st hreach
      have hp := hgood q (Nat.lt_succ_self q)
      rwa [hdec] at hp
  have hs_sub : st.raw ⊆ plan.grid := by
    rw [certifiedPlan_grid_eq, ← sc₀_grid_eq]
    exact reachable_raw_subset_grid (sc₀ n) r 0 initial st (by simp [initial]) hreach
  have hlong_p : ∀ w, 0 < st.longSurvival w := hlong_pos r st hreach hgood
  have hinc_le : plan.increment r ≤ (n : ℝ) ^ (-eta0 / 5) := by
    rw [NibbleG3shortFreedman.certifiedPlan_increment_eq]
    exact certifiedSchedule_increment_le cutoff0 eta0 n r hn1
  let δ_val : ℝ := 2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
    plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)
  have hδ_bound : ∀ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
      IsOpenExceptLine v d (st.raw : Set Point) w →
      ∀ d' ∈ shortDirections cutoff0,
        |shortSampleMass plan r st w d' - shortLoadStep plan r w d' /
          Bench.Tier1ODE.psi (clock (load plan w d' r))| ≤ δ_val := by
    intro w hw ho d' hd'_mem
    have hwL : w ∈ lineVertices plan.grid v d := by
      simp only [lineVertices, Finset.mem_filter, Finset.mem_inter] at hw ⊢
      exact ⟨hw.1.1, hw.2⟩
    have hwOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) w :=
      (isOpen_iff_isOpenExceptLine hs_sub hcard hwL).mpr ho
    have hwG : w ∈ RawNibbleTarget.grid n := by
      rw [← certifiedPlan_grid_eq n]; exact (Finset.mem_filter.mp hwL).1
    exact shortSampleMass_med_bound hn1 hcut_n st hst hlong_p (hsamp r st hst) hwG hd'_mem hwOpen
  have hw_act_of_mem : ∀ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d, w ∈ activeVertices n r := by
    intro w hw
    have hw_rect : w ∈ plan.rectangle m := (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
    have hm_sub : plan.rectangle m ⊆ activeVertices n m := by
      rw [certifiedPlan_rectangle_eq]
      exact rectangle_subset_activeVertices n m
    exact activeVertices_anti (Nat.le_of_lt hrm) (hm_sub hw_rect)
  have hR_all : ∀ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
      IsOpenExceptLine v d (st.raw : Set Point) w → 0 < longRatio plan r st w := by
    intro w hw ho
    have hwL : w ∈ lineVertices plan.grid v d := by
      simp only [lineVertices, Finset.mem_filter, Finset.mem_inter] at hw ⊢
      exact ⟨hw.1.1, hw.2⟩
    have hwOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) w :=
      (isOpen_iff_isOpenExceptLine hs_sub hcard hwL).mpr ho
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hlongR r hrR st hreach hst w (hw_act_of_mem w hw) hwOpen)
  have hreach_p : Reachable (schedule plan) r 0 initial st := by
    dsimp only [plan]; rw [NibbleMedLineGamma.schedule_certifiedPlan_eq n]; exact hreach
  have hstep := medLineObservable_step_drift_upper hcut_n (by omega : r + 1 ≤ m) st v d hprim hd_gt
    hreach_p hcard hlong_p hR_all (fun _ _ => δ_val) hδ_bound
  dsimp only at hstep
  rw [NibbleMedLineGamma.schedule_certifiedPlan_eq n] at hstep
  have hgamma_nn : 0 ≤ medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode st) r :=
    medLineGamma_nonneg (sc₀ n) (lineVertices plan.grid v d) (decode st) r
      (fun j => certifiedSchedule_increment_nonneg_all n j)
      (fun j z => by
        dsimp only [sc₀]
        rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n]
        exact schedule_shortSurvival_nonneg plan j z)
  have hpref_nn : 0 ≤ medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode st) r / (plan.side : ℝ) :=
    div_nonneg hgamma_nn (Nat.cast_nonneg _)
  have hinner : (∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
      if IsOpenExceptLine v d (st.raw : Set Point) w then
        certifiedMedShortProductError n r st w (fun _ => δ_val) / compensator (sc₀ n) r st w
      else 0) ≤
      medDriftRate n r *
        ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
          if IsOpenExceptLine v d (st.raw : Set Point) w then
            vertexHarmonicExcept plan st.raw r m w d / compensator (sc₀ n) r st w
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    by_cases ho : IsOpenExceptLine v d (st.raw : Set Point) w
    · rw [ite_eq_left ho, ite_eq_left ho]
      have hcomp_pos : 0 < compensator (sc₀ n) r st w := by
        dsimp only [sc₀]
        rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n]; unfold compensator
        rw [schedule_shortSurvival_eq]
        exact mul_pos (shortWeight_pos plan r w) (hlong_p w)
      have hwL : w ∈ lineVertices plan.grid v d := by
        simp only [lineVertices, Finset.mem_filter, Finset.mem_inter] at hw ⊢
        exact ⟨hw.1.1, hw.2⟩
      have hwOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) w :=
        (isOpen_iff_isOpenExceptLine hs_sub hcard hwL).mpr ho
      have hlt2 : ∀ d' ∈ (shortDirections cutoff0).erase d, (lineSupport st.raw w d').card < 2 := by
        intro d' hd'
        obtain ⟨_, _, _, hd'_ne⟩ := shortDirection_data (Finset.mem_of_mem_erase hd')
        exact lineSupport_card_lt_two_of_isOpen' hwOpen hd'_ne
      have hlo := (certified_vertexHarmonicExcept_bounds hcut_n (Nat.le_of_lt hrm) st w d hlt2).1
      have h1_le : 1 ≤ (1 + UShort) ^ (shortDirections cutoff0).card *
          vertexHarmonicExcept plan st.raw r m w d := by
        unfold certifiedHarmonicLower at hlo
        have hpos_p : 0 < (1 + UShort) ^ (shortDirections cutoff0).card :=
          pow_pos (by linarith [UShort_nonneg]) _
        have hmul := mul_le_mul_of_nonneg_left hlo hpos_p.le
        rwa [mul_inv_cancel₀ hpos_p.ne'] at hmul
      have herr_nn : 0 ≤ certifiedMedShortProductError n r st w (fun _ => δ_val) := by
        unfold certifiedMedShortProductError
        refine mul_nonneg (pow_nonneg (zero_le_one.trans one_le_shortFactorCap) _)
          (Finset.sum_nonneg fun d' hd' => ?_)
        unfold shortFactorError
        have hinc_nn : 0 ≤ plan.increment r := certified_increment_nonneg n r
        have hδ_nn : 0 ≤ δ_val := add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _)) hinc_nn)
            (g3ShortErrCoeff_nonneg n r))
          (mul_nonneg hinc_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _))
        have hcd_nn : 0 ≤ clock (load plan w d' (r + 1)) - clock (load plan w d' r) := by
          have h0 : 0 ≤ load plan w d' r := by
            unfold load
            exact Finset.sum_nonneg fun j _ =>
              div_nonneg (mul_nonneg (certified_increment_nonneg n j) (Nat.cast_nonneg _))
                (Nat.cast_nonneg _)
          have hle : load plan w d' r ≤ load plan w d' (r + 1) := by
            unfold load
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ r))
              (fun j _ _ => div_nonneg (mul_nonneg (certified_increment_nonneg n j) (Nat.cast_nonneg _))
                (Nat.cast_nonneg _))
          have hlt2 : load plan w d' (r + 1) < 2 :=
            (certifiedPlan_load_le_gap hcut_n w d' hd').trans_lt (by linarith [cShortGap_pos])
          linarith [clock_mono h0 hle hlt2]
        exact mul_nonneg (zero_le_one.trans one_le_shortFactorCap)
          (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
            (mul_nonneg (by linarith) (add_nonneg hδ_nn
              (div_nonneg (sq_nonneg _) (pow_nonneg cShortGap_pos.le 3)))))
      have hvh_nn : 0 ≤ vertexHarmonicExcept plan st.raw r m w d := by
        have h2 : 0 ≤ 1 + UShort := by linarith [UShort_nonneg]
        exact (show (0 : ℝ) ≤ certifiedHarmonicLower by
          unfold certifiedHarmonicLower; exact inv_nonneg.mpr (pow_nonneg h2 _)).trans hlo
      have hnum_w := certifiedMedShortProductError_med_le hn1 hcut_n st w hlong_p hinc_le
        (hδ_bound w hw ho)
      have hnum2 : certifiedMedShortProductError n r st w (fun _ => δ_val) ≤
          medDriftRate n r * vertexHarmonicExcept plan st.raw r m w d := by
        calc
          certifiedMedShortProductError n r st w (fun _ => δ_val)
            ≤ certifiedMedShortProductError n r st w (fun _ => δ_val) *
                ((1 + UShort) ^ (shortDirections cutoff0).card *
                  vertexHarmonicExcept plan st.raw r m w d) := by
              simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le herr_nn
          _ = (certifiedMedShortProductError n r st w (fun _ => δ_val) *
                (1 + UShort) ^ (shortDirections cutoff0).card) *
                vertexHarmonicExcept plan st.raw r m w d := (mul_assoc _ _ _).symm
          _ ≤ medDriftRate n r * vertexHarmonicExcept plan st.raw r m w d :=
              mul_le_mul_of_nonneg_right hnum_w hvh_nn
      exact (div_le_div_of_nonneg_right hnum2 hcomp_pos.le).trans_eq (mul_div_assoc _ _ _)
    · rw [ite_eq_right ho, ite_eq_right ho, mul_zero]
  have hsum_obs : (medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode st) r / (plan.side : ℝ)) *
      (∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
        if IsOpenExceptLine v d (st.raw : Set Point) w then
          certifiedMedShortProductError n r st w (fun _ => δ_val) / compensator (sc₀ n) r st w
        else 0) ≤
      medDriftRate n r * medLineObservable plan r m st v d := by
    have hmul := mul_le_mul_of_nonneg_left hinner hpref_nn
    refine hmul.trans_eq ?_
    unfold medLineObservable
    rw [NibbleMedLineGamma.schedule_certifiedPlan_eq n]
    exact (mul_left_comm _ _ _).symm
  exact hstep.trans hsum_obs

end NibbleG3Drift
