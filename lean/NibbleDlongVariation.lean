import NibbleDlongVariationPartner
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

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
open NibbleG3shortBitExposure NibbleQlongDrift NibbleQlongBitExposure NibbleQlongExceptions
open NibbleQlongJumpBounds NibbleDlongDrift NibbleDlongBitExposure NibbleDlongExceptions
open NibbleDlongExtraExceptions NibbleDlongJumpBounds
open NibbleLongQuadraticCosts PrefixQuadraticCost
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleDlongVariation

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst
attribute [local irreducible] qlongAConst qlongBConst qlongStepConst
attribute [local irreducible] compStepRatio wMaxConst
attribute [local irreducible] qlongLineOrder qlongActOrder
attribute [local irreducible] event5bMeanConst event6Order
attribute [local irreducible] dlongCapConst CM_dlong

section DlongVariationBounds

attribute [local irreducible] dlongVarPerRoundConst CV_dlong
theorem dlong_round_variation_increment_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ m, t + 1 ≤ m → m < R₀ n →
      ∀ v ∈ RawNibbleTarget.grid n,
        ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k),
        ∀ r (st : ExposureState (sc₀ n)) (x : (sc₀ n).grid → Bool),
          dlongRoundGood n t m v r st.state →
          (∀ jstep < k, dlongActive n t m v order hk (k * r + jstep)
            (roundExposurePath (sc₀ n) order hk (dlongActive n t m v order hk)
              (dlongScore n m v) r st x jstep) = true) →
          (∀ w ∈ activeVertices n r, OpenFlipWitness.IsOpen (st.state.raw : Set Point) w →
            WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st.state w) x ≤
              event2Thresh n r) →
          WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st.state v) x ≤
            dlongEvent3Thresh n →
          (roundExposurePath (sc₀ n) order hk (dlongActive n t m v order hk)
              (dlongScore n m v) r st x k).variation - st.variation ≤
            dlongVarPerRoundConst * (1 + Real.log (n : ℝ)) ^ 5 *
              (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) *
              (certifiedPlan cutoff0 eta0 n).increment r := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, dlong_active_gap_sharp_le,
    candidateActiveWeight_le_of_active, offDiagPairMass_le_of_active,
    sampling_le_of_P_or_zero, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active, dlong_event3Long_mean_le, dlong_variation_step, dlong_variation_partner] with
    n hn3 hcut hsetup hgap_sharp hdeg hoff hsamp hlong_pos hlongR he3_mean hstepVar hpartner
  obtain ⟨_, hgrid, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hcut_n : cutoff0 ≤ n := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hside := sc₀_side_eq n
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have h1log2 : 1 ≤ (1 + Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hPwr_nn : 0 ≤ (n : ℝ) ^ (-(eta0 / 8)) := Real.rpow_nonneg hn_pos.le _
  intro t ht m htm hmR v hvG k order hk r st x hgood hact_all hex2_ok hex3v_ok
  have hsum0 := hstepVar t ht m htm hmR v hvG k order hk r st x hgood hact_all hex2_ok hex3v_ok
  have hpart0 := hpartner t ht m htm hmR v hvG k order hk r st x hgood hact_all hex2_ok hex3v_ok
  obtain ⟨hrt, hreach, hgp, hP0, _, hv_act, hv_raw, hobs_le, _⟩ := hgood
  have hrR : r < R₀ n := lt_of_le_of_lt hrt ht
  have hrm : r ≤ m := by omega
  have hlong_p : ∀ u, 0 < st.state.longSurvival u := hlong_pos r st.state hreach hgp
  have hlong_nn : ∀ u, 0 ≤ st.state.longSurvival u := fun u => (hlong_p u).le
  have hinc_nn : 0 ≤ (certifiedPlan cutoff0 eta0 n).increment r := certified_increment_nonneg n r
  have hinc_eq : (sc₀ n).increment r = (certifiedPlan cutoff0 eta0 n).increment r :=
    (NibbleMedLineGamma.certifiedPlan_increment_eq n r).symm
  have hinc_le1 : (certifiedPlan cutoff0 eta0 n).increment r ≤ 1 := by
    rw [← hinc_eq]
    exact (certifiedSchedule_increment_le cutoff0 eta0 n r hn1).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
  set plan := certifiedPlan cutoff0 eta0 n
  set p := roundProbs (sc₀ n) r st.state
  set act := dlongActive n t m v order hk
  set sc_fn := dlongScore n m v
  set path := roundExposurePath (sc₀ n) order hk act sc_fn r st x
  have hp0 : ∀ u, 0 ≤ p u := roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) hlong_nn
  have hp1 : ∀ u, p u ≤ 1 := roundProbs_le_one (sc₀ n) r st.state
  have hcomp_pos : ∀ u, 0 < compensator (sc₀ n) r st.state u := fun u => by
    unfold compensator
    apply mul_pos _ (hlong_p u)
    rw [show sc₀ n = schedule plan from (NibbleMedLineGamma.schedule_certifiedPlan_eq n).symm, schedule_shortSurvival_eq]
    exact shortWeight_pos plan r u
  have hR_open : ∀ w ∈ openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle m),
      1 / 2 ≤ longRatio plan r st.state w := by
    intro w hw
    obtain ⟨_, hwm, ho⟩ := (mem_openInRectangle _ _ _ _).mp hw
    exact hlongR r hrR st.state hreach hP0 w
      (activeVertices_anti hrm (rectangle_subset_activeVertices n m hwm)) ho
  let M_sharp : ℝ := CM_dlong * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8))
  have hM_nn : 0 ≤ M_sharp := mul_nonneg (mul_nonneg CM_dlong_pos.le (sq_nonneg _)) hPwr_nn
  let P_x : Finset (sc₀ n).grid := Finset.univ.filter (fun u => x u = true)
  let nu : (sc₀ n).grid → ℝ := fun u => (if u ∈ P_x then 1 else 0) + p u
  have hnu_nn : ∀ u, 0 ≤ nu u := fun u => add_nonneg (by split_ifs <;> norm_num) (hp0 u)
  let T := dlongPartnerSet n r m st.state v
  let coeff := certifiedVertexCap * compStepRatio⁻¹
  have hcoeff_nn : 0 ≤ coeff :=
    mul_nonneg certifiedVertexCap_nonneg (inv_nonneg.mpr compStepRatio_pos.le)
  let vg : (sc₀ n).grid := ⟨v, hgrid.symm ▸ hvG⟩
  have hsum_z := hsum0 vg rfl
  have hper_w := hpart0 vg rfl
  -- Estimate (d): `∑_{z ∈ A} p_z * B1(z) ≤ 17 * (1 + log n) * inc r`
  have hEst_d : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
        p z * (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) else 0) ≤
      17 * (1 + Real.log (n : ℝ)) * plan.increment r := by
    have hle : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
          p z * (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) else 0) ≤
        ∑ z : (sc₀ n).grid, p z * dlongEvent3LongWeight n r m st.state v z := by
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg
      · rw [ite_eq_left hz]
        refine mul_le_mul_of_nonneg_left ?_ (hp0 z)
        unfold dlongEvent3LongWeight
        by_cases hst : aStar0 n < stepSize v z.val
        · rw [ite_eq_left ⟨hz.1, fun h => hz.2 (Subtype.ext h), hst⟩, ← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun w _ _ => dlongInvW_nonneg n r st.state (hshort r) hlong_nn w)
          intro w hw
          obtain ⟨hwT, hwz, hdet⟩ := Finset.mem_filter.mp hw
          obtain ⟨hwO, hwv, _⟩ := Finset.mem_filter.mp hwT
          exact Finset.mem_filter.mpr ⟨hwO, hwv, hwz, (det_cyclic_zero hdet).2.2.1⟩
        · rw [ite_eq_right (fun h => hst h.2.2)]
          refine (Finset.sum_eq_zero fun w hwT => ite_eq_right fun h => hst ?_).le
          obtain ⟨_, hwv, hwstep⟩ := Finset.mem_filter.mp hwT
          have heq : stepSize v z.val = stepSize v w :=
            (NibbleGammaSystem.stepSize_eq_of_det_zero hwv.symm (fun heq => hz.2 (Subtype.ext heq.symm)) h.2).symm
          exact heq ▸ hwstep
      · rw [ite_eq_right hz]
        exact mul_nonneg (hp0 z) (dlongEvent3LongWeight_nonneg n r m st.state v (hshort r) hlong_nn z)
    refine hle.trans ?_
    have hm := he3_mean r hrR st.state hreach hP0 m hrm hmR v hv_act
    rw [hinc_eq] at hm
    linarith
  -- Estimate (a): `∑_{w ∈ T} h_w * (b_w + U_w(nu)) ≤ (dlongCapConst / certifiedHarmonicLower + 1 + 17) * (1 + log n)^2`
  -- Note: define `U_all w := ∑ u, if u ∈ cand ∧ u ≠ v ∧ u ≠ w ∧ det v w u = 0 then nu u else 0` (independent of `z`!).
  let U_all : Point → ℝ := fun w =>
    ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ u.val ≠ w ∧
        det v w u.val = 0 then nu u else 0
  have hU_le_all : ∀ w z, dlongU n r st.state v w z nu ≤ U_all w := fun w z =>
    Finset.sum_le_sum fun u _ => by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2⟩
      · exact hnu_nn u
      · exact le_rfl
  have hEst_a : (∑ w ∈ T, dlongInvW n r st.state w * (dlongB st.state v w + U_all w)) ≤
      (dlongCapConst / certifiedHarmonicLower + 1 + 17) * (1 + Real.log (n : ℝ)) ^ 2 := by
    have hsplit : (∑ w ∈ T, dlongInvW n r st.state w * (dlongB st.state v w + U_all w)) =
        (∑ w ∈ T, dlongInvW n r st.state w * dlongB st.state v w) +
        (∑ w ∈ T, dlongInvW n r st.state w * U_all w) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => mul_add _ _ _
    rw [hsplit]
    -- Old part: `≤ (dlongCapConst / certifiedHarmonicLower) * (1 + log n)`
    have hOld : (∑ w ∈ T, dlongInvW n r st.state w * dlongB st.state v w) ≤
        (dlongCapConst / certifiedHarmonicLower) * (1 + Real.log (n : ℝ)) := by
      have h1 : (∑ w ∈ T, dlongInvW n r st.state w * dlongB st.state v w) ≤
          (1 / certifiedHarmonicLower) * dlongObservable n m r st.state v := by
        unfold dlongObservable leaveOutLongWeight
        have heq_raw : (leaveOutState st.state v).raw = st.state.raw := Finset.erase_eq_of_notMem hv_raw
        have hN : activeLongNeighborhood (schedule plan) r (leaveOutState st.state v) (aStar0 n) v ((sc₀ n).rectangle m) =
            T.filter (fun w => (witnesses st.state v w).card = 1) := by
          rw [NibbleMedLineGamma.schedule_certifiedPlan_eq n]
          ext w
          simp only [activeLongNeighborhood, T, dlongPartnerSet, Finset.mem_filter,
            mem_openInRectangle, heq_raw, witnesses]
          tauto
        dsimp only
        erw [hN, Finset.mul_sum]
        have hrew : (∑ w ∈ T, dlongInvW n r st.state w * dlongB st.state v w) =
            ∑ w ∈ T.filter (fun w => (witnesses st.state v w).card = 1), dlongInvW n r st.state w := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ => ?_
          unfold dlongB; split_ifs <;> ring
        rw [hrew]
        refine Finset.sum_le_sum fun w hw => ?_
        obtain ⟨hwT, _⟩ := Finset.mem_filter.mp hw
        have ho := ((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hwT).1).2.2
        have hH := (certified_vertexHarmonic_bounds hcut_n hrm st.state w ho).1
        have hcomp_nn : 0 ≤ ((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state w :=
          mul_nonneg (Nat.cast_nonneg _) (hcomp_pos w).le
        have hsc_eq : schedule plan = sc₀ n := NibbleMedLineGamma.schedule_certifiedPlan_eq n
        erw [heq_raw, hsc_eq]
        have hmul := mul_le_mul_of_nonneg_right hH (dlongInvW_nonneg n r st.state (hshort r) hlong_nn w)
        have hle := (le_div_iff₀ NibbleG4CertifiedRoundDrift.certifiedHarmonicLower_pos).mpr
          ((mul_comm _ _).le.trans hmul)
        refine hle.trans_eq ?_
        change vertexHarmonic plan st.state.raw r m w * dlongInvW n r st.state w / certifiedHarmonicLower =
          1 / certifiedHarmonicLower * (vertexHarmonic plan st.state.raw r m w /
            (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state w))
        unfold dlongInvW
        ring
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hobs_le (div_nonneg zero_le_one NibbleG4CertifiedRoundDrift.certifiedHarmonicLower_pos.le))
      exact h2.trans_eq (by ring)
    -- New part: `U_all w` splits into `P_x` part (Event 3) + `p` part (`he3_mean`)
    have hNew : (∑ w ∈ T, dlongInvW n r st.state w * U_all w) ≤
        (1 + 17) * (1 + Real.log (n : ℝ)) ^ 2 := by
      have hswap : (∑ w ∈ T, dlongInvW n r st.state w * U_all w) ≤
          ∑ u : (sc₀ n).grid, dlongEvent3LongWeight n r m st.state v u * nu u := by
        have h1 : (∑ w ∈ T, dlongInvW n r st.state w * U_all w) =
            ∑ u : (sc₀ n).grid,
              (∑ w ∈ T, if u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ u.val ≠ w ∧
                  det v w u.val = 0 then dlongInvW n r st.state w else 0) * nu u := by
          trans ∑ w ∈ T, ∑ u : (sc₀ n).grid,
              (if u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ u.val ≠ w ∧
                  det v w u.val = 0 then dlongInvW n r st.state w else 0) * nu u
          · refine Finset.sum_congr rfl fun w _ => ?_
            dsimp only [U_all]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_; split_ifs <;> ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
        rw [h1]
        refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (hnu_nn u)
        unfold dlongEvent3LongWeight
        by_cases hu : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ aStar0 n < stepSize v u.val
        · rw [ite_eq_left hu, ← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun w _ _ => dlongInvW_nonneg n r st.state (hshort r) hlong_nn w)
          intro w hw
          obtain ⟨hwT, _, _, huw, hdet⟩ := Finset.mem_filter.mp hw
          obtain ⟨hwO, hwv, _⟩ := Finset.mem_filter.mp hwT
          exact Finset.mem_filter.mpr ⟨hwO, hwv, huw.symm, (det_cyclic_zero hdet).2.2.1⟩
        · rw [ite_eq_right hu]
          refine (Finset.sum_eq_zero fun w hwT => ite_eq_right fun h => hu ?_).le
          obtain ⟨_, hwv, hwstep⟩ := Finset.mem_filter.mp hwT
          have heq : stepSize v u.val = stepSize v w :=
            (NibbleGammaSystem.stepSize_eq_of_det_zero hwv.symm h.2.1.symm h.2.2.2).symm
          exact ⟨h.1, h.2.1, heq ▸ hwstep⟩
      refine hswap.trans ?_
      have hsp : (∑ u : (sc₀ n).grid, dlongEvent3LongWeight n r m st.state v u * nu u) =
          WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st.state v) x +
          ∑ u : (sc₀ n).grid, p u * dlongEvent3LongWeight n r m st.state v u := by
        unfold WeightedBernoulliChernoff.score
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hbit : (if u ∈ P_x then (1 : ℝ) else 0) = PrefixBernoulli.bit (x u) := by
          cases hx : x u <;> simp [P_x, hx, PrefixBernoulli.bit]
        dsimp only [nu]; rw [hbit]; ring
      rw [hsp]
      have hm := he3_mean r hrR st.state hreach hP0 m hrm hmR v hv_act
      rw [hinc_eq] at hm
      have hm2 : 17 * plan.increment r * (1 + Real.log (n : ℝ)) ≤ 17 * (1 + Real.log (n : ℝ)) ^ 2 := by
        have h1 : 17 * plan.increment r ≤ 17 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + Real.log (n : ℝ))]
      unfold dlongEvent3Thresh at hex3v_ok
      linarith [hex3v_ok, hm, hm2]
    have hOld2 : (dlongCapConst / certifiedHarmonicLower) * (1 + Real.log (n : ℝ)) ≤
        (dlongCapConst / certifiedHarmonicLower) * (1 + Real.log (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (div_nonneg dlongCapConst_pos.le NibbleG4CertifiedRoundDrift.certifiedHarmonicLower_pos.le)
    linarith [hOld, hOld2, hNew]
  -- Estimates (b)+(c) + self term: uniform per-`w` bound
  -- Swap `∑ z` and `∑ w` for Term 2 + Term 3 and apply `hper_w` and `hEst_a`
  have hS_total : (∑ z : (sc₀ n).grid,
        if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
          p z * ((∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) +
            (if z.val ∈ T then dlongInvW n r st.state z.val *
              (dlongB st.state v z.val + dlongU n r st.state v z.val z nu) else 0) +
            (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
              dlongInvW n r st.state w *
                (dlongB st.state v w + dlongU n r st.state v w z nu) *
                (dlongD st.state w z.val + dlongV n r st.state v w z nu) else 0))
        else 0) ≤
      (17 + (dlongCapConst / certifiedHarmonicLower + 1 + 17) *
        (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
          30 * wMaxConst + activeCodegConst)) *
        (1 + Real.log (n : ℝ)) ^ 3 * plan.increment r := by
    have hsp : (∑ z : (sc₀ n).grid,
          if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
            p z * ((∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) +
              (if z.val ∈ T then dlongInvW n r st.state z.val *
                (dlongB st.state v z.val + dlongU n r st.state v z.val z nu) else 0) +
              (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
                dlongInvW n r st.state w *
                  (dlongB st.state v w + dlongU n r st.state v w z nu) *
                  (dlongD st.state w z.val + dlongV n r st.state v w z nu) else 0))
          else 0) ≤
        (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
          p z * (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) else 0) +
        (∑ w ∈ T, dlongInvW n r st.state w * (dlongB st.state v w + U_all w) *
          (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
            p z * ((if z.val = w then (1 : ℝ) else 0) +
              (if w ≠ z.val ∧ det v w z.val ≠ 0 then
                dlongD st.state w z.val + dlongV n r st.state v w z nu else 0)) else 0)) := by
      have hrhs_sw : (∑ w ∈ T, dlongInvW n r st.state w * (dlongB st.state v w + U_all w) *
            (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
              p z * ((if z.val = w then (1 : ℝ) else 0) +
                (if w ≠ z.val ∧ det v w z.val ≠ 0 then
                  dlongD st.state w z.val + dlongV n r st.state v w z nu else 0)) else 0)) =
          ∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
            p z * ((if z.val ∈ T then dlongInvW n r st.state z.val *
                (dlongB st.state v z.val + U_all z.val) else 0) +
              (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
                dlongInvW n r st.state w * (dlongB st.state v w + U_all w) *
                  (dlongD st.state w z.val + dlongV n r st.state v w z nu) else 0))
          else 0 := by
        trans ∑ w ∈ T, ∑ z : (sc₀ n).grid,
            if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
              p z * (dlongInvW n r st.state w * (dlongB st.state v w + U_all w) *
                ((if z.val = w then (1 : ℝ) else 0) +
                 (if w ≠ z.val ∧ det v w z.val ≠ 0 then
                   dlongD st.state w z.val + dlongV n r st.state v w z nu else 0)))
            else 0
        · refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs <;> ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg
          · simp only [ite_eq_left hz, ← Finset.mul_sum]
            congr 1
            have hsum_add : (∑ w ∈ T, dlongInvW n r st.state w * (dlongB st.state v w + U_all w) *
                  ((if z.val = w then (1 : ℝ) else 0) +
                   (if w ≠ z.val ∧ det v w z.val ≠ 0 then
                     dlongD st.state w z.val + dlongV n r st.state v w z nu else 0))) =
                (∑ w ∈ T, if z.val = w then dlongInvW n r st.state w * (dlongB st.state v w + U_all w) else 0) +
                (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
                  dlongInvW n r st.state w * (dlongB st.state v w + U_all w) *
                    (dlongD st.state w z.val + dlongV n r st.state v w z nu) else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [mul_add]; congr 1
              · split_ifs <;> ring
              · split_ifs <;> ring
            rw [hsum_add]; congr 1
            by_cases hzT : z.val ∈ T
            · rw [ite_eq_left hzT, Finset.sum_eq_single z.val]
              · rw [ite_eq_left rfl]
              · intro w _ hwz; exact ite_eq_right hwz.symm
              · intro hnot; exact absurd hzT hnot
            · rw [ite_eq_right hzT]
              exact Finset.sum_eq_zero fun w hw => ite_eq_right fun (heq : z.val = w) => hzT (heq.symm ▸ hw)
          · simp only [hz, ite_false, Finset.sum_const_zero]
      rw [hrhs_sw, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg
      · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left hz, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hp0 z)
        rw [add_assoc]
        refine add_le_add le_rfl (add_le_add ?_ (Finset.sum_le_sum fun w _ => ?_))
        · split_ifs with hzT
          · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hU_le_all z.val z))
              (dlongInvW_nonneg n r st.state (hshort r) hlong_nn z.val)
          · exact le_rfl
        · split_ifs
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hU_le_all w z))
                (dlongInvW_nonneg n r st.state (hshort r) hlong_nn w))
              (add_nonneg (dlongD_nonneg st.state w z.val) (dlongV_nonneg n r st.state v w z hnu_nn))
          · exact le_rfl
      · simp only [hz, ite_false, add_zero, le_rfl]
    refine hsp.trans ?_
    set Cinf := 1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
      30 * wMaxConst + activeCodegConst
    have hCinf_nn : 0 ≤ Cinf := by
      dsimp only [Cinf]
      have ha : 0 ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst :=
        mul_nonneg (Nat.cast_nonneg _) wMaxConst_pos.le
      linarith [ha, activeDegConst_nonneg, wMaxConst_pos, activeCodegConst_nonneg]
    have hpart2 : (∑ w ∈ T, dlongInvW n r st.state w * (dlongB st.state v w + U_all w) *
          (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
            p z * ((if z.val = w then (1 : ℝ) else 0) +
              (if w ≠ z.val ∧ det v w z.val ≠ 0 then
                dlongD st.state w z.val + dlongV n r st.state v w z nu else 0)) else 0)) ≤
        (dlongCapConst / certifiedHarmonicLower + 1 + 17) * Cinf *
          (1 + Real.log (n : ℝ)) ^ 3 * plan.increment r := by
      have h1 : (∑ w ∈ T, dlongInvW n r st.state w * (dlongB st.state v w + U_all w) *
            (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
              p z * ((if z.val = w then (1 : ℝ) else 0) +
                (if w ≠ z.val ∧ det v w z.val ≠ 0 then
                  dlongD st.state w z.val + dlongV n r st.state v w z nu else 0)) else 0)) ≤
          (∑ w ∈ T, dlongInvW n r st.state w * (dlongB st.state v w + U_all w)) *
            (Cinf * (1 + Real.log (n : ℝ)) * plan.increment r) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun w hw => ?_
        have hnn_w : 0 ≤ dlongInvW n r st.state w * (dlongB st.state v w + U_all w) :=
          mul_nonneg (dlongInvW_nonneg n r st.state (hshort r) hlong_nn w)
            (add_nonneg (dlongB_nonneg st.state v w)
              (Finset.sum_nonneg fun u _ => by split_ifs; exact hnu_nn u; exact le_rfl))
        exact mul_le_mul_of_nonneg_left (hper_w w hw) hnn_w
      refine h1.trans ?_
      have h2 := mul_le_mul_of_nonneg_right hEst_a
        (mul_nonneg (mul_nonneg hCinf_nn (zero_le_one.trans h1log)) hinc_nn)
      exact h2.trans_eq (by ring)
    have hEst_d3 : 17 * (1 + Real.log (n : ℝ)) * plan.increment r ≤
        17 * (1 + Real.log (n : ℝ)) ^ 3 * plan.increment r := by
      have hpow : 1 + Real.log (n : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ h1log (by decide : 1 ≤ 3)
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 17)) hinc_nn]
    linarith [hEst_d, hEst_d3, hpart2]
  refine (hsum_z.trans (mul_le_mul_of_nonneg_left hS_total (mul_nonneg hM_nn hcoeff_nn))).trans ?_
  have hC_le : CM_dlong * coeff *
      (17 + (dlongCapConst / certifiedHarmonicLower + 1 + 17) *
        (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
          30 * wMaxConst + activeCodegConst)) ≤ dlongVarPerRoundConst := by
    unfold dlongVarPerRoundConst; dsimp only [coeff]; linarith
  have hpow_le : (n : ℝ) ^ (-(eta0 / 8)) ≤ (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
  have hrew : M_sharp * coeff *
      ((17 + (dlongCapConst / certifiedHarmonicLower + 1 + 17) *
        (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
          30 * wMaxConst + activeCodegConst)) *
        (1 + Real.log (n : ℝ)) ^ 3 * plan.increment r) =
      (CM_dlong * coeff *
        (17 + (dlongCapConst / certifiedHarmonicLower + 1 + 17) *
          (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
            30 * wMaxConst + activeCodegConst))) *
        ((1 + Real.log (n : ℝ)) ^ 5 * (n : ℝ) ^ (-(eta0 / 8)) * plan.increment r) := by
    dsimp only [M_sharp]; ring
  rw [hrew]
  calc
    _ ≤ dlongVarPerRoundConst *
          ((1 + Real.log (n : ℝ)) ^ 5 * (n : ℝ) ^ (-(eta0 / 8)) * plan.increment r) :=
        mul_le_mul_of_nonneg_right hC_le
          (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hPwr_nn) hinc_nn)
    _ ≤ dlongVarPerRoundConst *
          ((1 + Real.log (n : ℝ)) ^ 5 * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) * plan.increment r) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (by linarith) _)) hinc_nn)
          dlongVarPerRoundConst_pos.le
    _ = _ := by ring

end DlongVariationBounds

end NibbleDlongVariation
