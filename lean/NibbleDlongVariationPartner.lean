import NibbleDlongVariationStep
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

private theorem dlongJump_plan_cutoff (n : ℕ) : (certifiedPlan cutoff0 eta0 n).cutoff = cutoff0 := rfl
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
theorem dlong_variation_partner :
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
          ∀ vg : (sc₀ n).grid, vg.val = v →
          let plan := certifiedPlan cutoff0 eta0 n
          let p := roundProbs (sc₀ n) r st.state
          let act := dlongActive n t m v order hk
          let sc_fn := dlongScore n m v
          let path := roundExposurePath (sc₀ n) order hk act sc_fn r st x
          let M_sharp : ℝ := CM_dlong * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8))
          let P_x : Finset (sc₀ n).grid := Finset.univ.filter (fun u => x u = true)
          let nu : (sc₀ n).grid → ℝ := fun u => (if u ∈ P_x then 1 else 0) + p u
          let T := dlongPartnerSet n r m st.state v
          let coeff := certifiedVertexCap * compStepRatio⁻¹
          ∀ w ∈ T,
              (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
                p z * ((if z.val = w then (1 : ℝ) else 0) +
                  (if w ≠ z.val ∧ det v w z.val ≠ 0 then
                    dlongD st.state w z.val + dlongV n r st.state v w z nu else 0)) else 0) ≤
              (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
                30 * wMaxConst + activeCodegConst) * (1 + Real.log (n : ℝ)) * plan.increment r := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, dlong_active_gap_sharp_le,
    candidateActiveWeight_le_of_active, offDiagPairMass_le_of_active,
    sampling_le_of_P_or_zero, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active, dlong_event3Long_mean_le] with
    n hn3 hcut hsetup hgap_sharp hdeg hoff hsamp hlong_pos hlongR he3_mean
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
  intro vg₀ hvg
  have hEqVG : vg₀ = (⟨v, hgrid.symm ▸ hvG⟩ : (sc₀ n).grid) := Subtype.ext hvg
  subst vg₀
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
  have hper_w : ∀ w ∈ T,
      (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
        p z * ((if z.val = w then (1 : ℝ) else 0) +
          (if w ≠ z.val ∧ det v w z.val ≠ 0 then
            dlongD st.state w z.val + dlongV n r st.state v w z nu else 0)) else 0) ≤
      (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
        30 * wMaxConst + activeCodegConst) * (1 + Real.log (n : ℝ)) * plan.increment r := by
    intro w hwT
    obtain ⟨hwO, _, _⟩ := Finset.mem_filter.mp hwT
    obtain ⟨hw_gr, hw_rm, hw_open⟩ := (mem_openInRectangle _ _ _ _).mp hwO
    have hw_act : w ∈ activeVertices n r := activeVertices_anti hrm (rectangle_subset_activeVertices n m hw_rm)
    have hwG : w ∈ RawNibbleTarget.grid n := hgrid ▸ hw_gr
    have hle5 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
          p z * ((if z.val = w then (1 : ℝ) else 0) +
            (if w ≠ z.val ∧ det v w z.val ≠ 0 then
              dlongD st.state w z.val + dlongV n r st.state v w z nu else 0)) else 0) ≤
        (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w = z.val then p z else 0) +
        (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
            ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then p z else 0) +
        (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
            ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then p z else 0) +
        (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
            p z * ∑ u : (sc₀ n).grid, if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
          else 0) +
        (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
            p z * ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
          else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      have hnn1 : 0 ≤ (if z.val ∈ candidates (sc₀ n) r st.state ∧ w = z.val then p z else 0) := by
        split_ifs; exact hp0 z; exact le_rfl
      have hnn2 : 0 ≤ (if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
          ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then p z else 0) := by
        split_ifs; exact hp0 z; exact le_rfl
      have hnn3 : 0 ≤ (if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
          ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then p z else 0) := by
        split_ifs; exact hp0 z; exact le_rfl
      have hnn4 : 0 ≤ (if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
          p z * ∑ u : (sc₀ n).grid, if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0 else 0) := by
        split_ifs; exact mul_nonneg (hp0 z) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num); exact le_rfl
      have hnn5 : 0 ≤ (if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
          p z * ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0 else 0) := by
        split_ifs; exact mul_nonneg (hp0 z) (Finset.sum_nonneg fun u _ => by split_ifs; exact hp0 u; exact le_rfl); exact le_rfl
      by_cases hz : z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg
      · rw [ite_eq_left hz]
        by_cases hwz : w = z.val
        · rw [ite_eq_left hwz.symm, ite_eq_right (fun h => h.1 hwz), add_zero, mul_one,
            ite_eq_left ⟨hz.1, hwz⟩]
          linarith
        · rw [ite_eq_right (Ne.symm hwz), zero_add]
          by_cases hdet : det v w z.val ≠ 0
          · rw [ite_eq_left ⟨hwz, hdet⟩, mul_add]
            have hD_le : p z * dlongD st.state w z.val ≤
                (if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
                    ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then p z else 0) +
                (if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
                    ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then p z else 0) := by
              unfold dlongD
              by_cases hs : ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
              · rw [ite_eq_left (Or.inl hs), mul_one, ite_eq_left ⟨hz.1, hwz, hs⟩]; linarith
              · by_cases ho : ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
                · rw [ite_eq_left (Or.inr ho), mul_one, ite_eq_right (fun h => hs h.2.2), ite_eq_left ⟨hz.1, hwz, ho⟩]; linarith
                · rw [ite_eq_right (not_or.mpr ⟨hs, ho⟩), mul_zero]; linarith
            have hV_le : p z * dlongV n r st.state v w z nu ≤
                (if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
                  p z * ∑ u : (sc₀ n).grid, if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                      u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0 else 0) +
                (if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
                  p z * ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧
                      u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0 else 0) := by
              rw [ite_eq_left ⟨hz.1, hwz⟩, ite_eq_left ⟨hz.1, hwz⟩, ← mul_add]
              refine mul_le_mul_of_nonneg_left ?_ (hp0 z)
              unfold dlongV; rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases hu : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧
                  det w z.val u.val = 0
              · have hc : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 :=
                  ⟨hu.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩
                rw [ite_eq_left hu, ite_eq_left hc]
                dsimp only [nu]
                by_cases hxu : x u = true
                · have huP : u ∈ P_x := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hxu⟩
                  rw [ite_eq_left huP, ite_eq_left (And.intro hxu hc)]
                · have huP : u ∉ P_x := fun h => hxu (Finset.mem_filter.mp h).2
                  rw [ite_eq_right huP, ite_eq_right (fun h => hxu h.1)]
              · rw [ite_eq_right hu]
                exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs; exact hp0 u; exact le_rfl)
            linarith
          · rw [ite_eq_right (fun h => hdet h.2), mul_zero]; linarith
      · rw [ite_eq_right hz]; linarith
    refine hle5.trans ?_
    -- Bound each of the 5 sums
    have hS1 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w = z.val then p z else 0) ≤
        plan.increment r := by
      rw [Finset.sum_eq_single (⟨w, hw_gr⟩ : (sc₀ n).grid)]
      · by_cases h : w ∈ candidates (sc₀ n) r st.state
        · rw [ite_eq_left ⟨h, rfl⟩]
          have hs : p ⟨w, hw_gr⟩ ≤ plan.increment r * (n : ℝ) ^ (-39 / 10 * eta0) :=
            (hsamp r st.state hP0).1 w
          exact hs.trans (mul_le_of_le_one_right hinc_nn
            (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])))
        · rw [ite_eq_right (fun hc => h hc.1)]; exact hinc_nn
      · intro z _ hzw; exact ite_eq_right fun h => hzw (Subtype.ext h.2.symm)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hS2 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
          ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then p z else 0) ≤
        ((shortDirections cutoff0).card : ℝ) * wMaxConst * plan.increment r := by
      have hpt2 : ∀ z : (sc₀ n).grid,
          (if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
              ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then p z else 0) ≤
          ∑ d' ∈ shortDirections cutoff0,
            if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧ detFromLine w d' z.val = 0 then p z else 0 := by
        intro z
        by_cases h : z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
            ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
        · rw [ite_eq_left h]; obtain ⟨h1, h2, d', hd', h3⟩ := h
          refine le_trans ?_ (Finset.single_le_sum (f := fun d => if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧ detFromLine w d z.val = 0 then p z else 0)
            (fun _ _ => by split_ifs; exact hp0 z; exact le_rfl) hd')
          rw [ite_eq_left ⟨h1,h2,h3⟩]
        · rw [ite_eq_right h]
          exact Finset.sum_nonneg fun _ _ => by split_ifs; exact hp0 z; exact le_rfl
      refine (Finset.sum_le_sum fun z _ => hpt2 z).trans ?_
      rw [Finset.sum_comm]
      have hper_d : ∀ d' ∈ shortDirections cutoff0,
          (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
              detFromLine w d' z.val = 0 then p z else 0) ≤ wMaxConst * plan.increment r := by
        intro d' hd'
        have hle_hit : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
              detFromLine w d' z.val = 0 then p z else 0) ≤
            plan.increment r * hittingWeight (sc₀ n) r st.state (lineVertices (sc₀ n).grid w d') := by
          rw [← hinc_eq]; unfold hittingWeight; rw [Finset.mul_sum]
          dsimp only [p, roundProbs]
          rw [Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
          rw [Finset.sum_attach ((sc₀ n).grid) (fun z =>
            if z ∈ candidates (sc₀ n) r st.state ∧ w ≠ z ∧ detFromLine w d' z = 0 then
              sampling (sc₀ n) r st.state z else 0)]
          rw [← Finset.sum_filter]
          have hsub : (sc₀ n).grid.filter (fun z => z ∈ candidates (sc₀ n) r st.state ∧ w ≠ z ∧
                detFromLine w d' z = 0) ⊆ eligible (sc₀ n) r st.state (lineVertices (sc₀ n).grid w d') := by
            intro z hz; obtain ⟨hzG, hzC, _, hdet⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_inter.mpr ⟨hzC, Finset.mem_filter.mpr ⟨hzG, hdet⟩⟩
          refine (Finset.sum_le_sum fun z _ =>
            sampling_le_increment_mul_inverse (sc₀ n) r st.state z (hinc r) (hshort r z) (hlong_nn z)).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
            mul_nonneg (hinc r) (dlongInvW_nonneg n r st.state (hshort r) hlong_nn z)
        refine hle_hit.trans ?_; rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ hinc_nn
        have hwmax_ge : 2 * g3ShortK + 2 * Real.exp UShort ≤ wMaxConst := by
          unfold wMaxConst
          linarith [le_max_left (2 * g3ShortK + 2 * Real.exp UShort) (2 * g3K + 1)]
        rcases hP0 with ⟨rfl, hst0⟩ | hP
        · rw [hst0]; unfold hittingWeight eligible
          have hcomp0 : ∀ u ∈ candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid w d',
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial u) = 1 / (n : ℝ) := by
            intro u _
            have hc : compensator (sc₀ n) 0 initial u = 1 := by
              change compensator (certifiedSchedule cutoff0 eta0 n) 0 initial u = 1
              rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n]
              exact schedule_compensator_initial _ _
            rw [hc, mul_one, hside]
          rw [Finset.sum_congr rfl hcomp0, Finset.sum_const, nsmul_eq_mul, mul_one_div]
          have hsub : candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid w d' ⊆
              lineVertices (RawNibbleTarget.grid n ∩ (sc₀ n).rectangle 0) w d' := by
            intro u hu; obtain ⟨huC, huL⟩ := Finset.mem_inter.mp hu
            have hC := (mem_candidates_iff _ _ _ _).mp huC
            exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hgrid ▸ hC.1, hC.2.1⟩, (Finset.mem_filter.mp huL).2⟩
          have hcast : (_ : ℝ) ≤ (_ : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
          have hdiv := (div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)).trans
            (lineVertices_rect_card_div_le_two hn1 hcut_n ((sc₀ n).rectangle 0) w d' hd')
          have hexp1 : 1 ≤ Real.exp UShort := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr UShort_nonneg
          linarith [hdiv, g3ShortK_nonneg, hwmax_ge]
        · have hcard_le1 : (lineVertices plan.grid w d' ∩ st.state.raw).card ≤ 1 := by
            have hlt2 := open_lineSupport_card_lt_two plan st.state.raw r w hw_open d'
              (by rwa [dlongJump_plan_cutoff])
            have hsub_ls : lineVertices plan.grid w d' ∩ st.state.raw ⊆ lineSupport st.state.raw w d' := by
              intro u hu; obtain ⟨huL, huR⟩ := Finset.mem_inter.mp hu
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hw_open.1 (h ▸ huR), huR⟩,
                (Finset.mem_filter.mp huL).2⟩
            exact (Finset.card_le_card hsub_ls).trans (Nat.lt_succ_iff.mp hlt2)
          have hcap := hittingWeight_le_of_G3short hcut_n (P_g3short hP) hwG hd' hcard_le1
          have hdiv := lineVertices_rect_card_div_le_two hn1 hcut_n (plan.rectangle r) w d' hd'
          have hfl_le : g3ShortFloor n ≤ 2 * Real.exp UShort := by
            unfold g3ShortFloor g3Floor
            have hle1 : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
            nlinarith [Real.exp_pos UShort]
          have hc : hittingWeight (sc₀ n) r st.state (lineVertices (sc₀ n).grid w d') ≤
              g3ShortK * (((lineVertices (RawNibbleTarget.grid n ∩ plan.rectangle r) w d').card : ℝ) / (n : ℝ)) +
                g3ShortFloor n := by
            rw [hgrid]; rw [hplan_grid, hplan_side, mul_div_assoc] at hcap; exact hcap
          linarith [hc, mul_le_mul_of_nonneg_left hdiv g3ShortK_nonneg, hfl_le, hwmax_ge]
      calc
        _ ≤ ∑ _d' ∈ shortDirections cutoff0, wMaxConst * plan.increment r := Finset.sum_le_sum hper_d
        _ = ((shortDirections cutoff0).card : ℝ) * (wMaxConst * plan.increment r) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = _ := by ring
    have hS3 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
          ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then p z else 0) ≤
        activeDegConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
      have hdeg_w := hdeg r hrR st.state hreach hP0 w hw_act hw_open
      have hle_deg : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
            ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then p z else 0) ≤
          plan.increment r * candidateActiveWeight (sc₀ n) r st.state w := by
        rw [← hinc_eq]; unfold candidateActiveWeight; rw [Finset.mul_sum]
        dsimp only [p, roundProbs]
        rw [Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
        rw [Finset.sum_attach ((sc₀ n).grid) (fun z =>
          if z ∈ candidates (sc₀ n) r st.state ∧ w ≠ z ∧
              ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z ∧ det w z u = 0 then
            sampling (sc₀ n) r st.state z else 0)]
        rw [← Finset.sum_filter]
        have hsub : (sc₀ n).grid.filter (fun z => z ∈ candidates (sc₀ n) r st.state ∧ w ≠ z ∧
              ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z ∧ det w z u = 0) ⊆
            (candidates (sc₀ n) r st.state).filter (fun z => z ≠ w ∧ (witnesses st.state w z).card = 1) := by
          intro z hz
          obtain ⟨_, hzC, hwz, u, huR, huw, _, hdet⟩ := Finset.mem_filter.mp hz
          have hwit1 : (witnesses st.state w z).card = 1 := by
            have hu_mem : u ∈ witnesses st.state w z := Finset.mem_filter.mpr ⟨huR, huw, hdet⟩
            have hge1 : 1 ≤ (witnesses st.state w z).card := Finset.one_le_card.mpr ⟨u, hu_mem⟩
            have hle1 : (witnesses st.state w z).card ≤ 1 := by
              by_contra! hgt
              obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
              obtain ⟨haR, _, had⟩ := Finset.mem_filter.mp ha
              obtain ⟨hbR, _, hbd⟩ := Finset.mem_filter.mp hb
              exact hw_open.2 a haR b hbR hab
                ((det_collinear_trans hwz (by intro h; exact hw_open.1 (h ▸ haR))
                  (det_self_left w z) had).2 hbd)
            omega
          exact Finset.mem_filter.mpr ⟨hzC, hwz.symm, hwit1⟩
        refine (Finset.sum_le_sum fun z _ =>
          sampling_le_increment_mul_inverse (sc₀ n) r st.state z (hinc r) (hshort r z) (hlong_nn z)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
          mul_nonneg (hinc r) (dlongInvW_nonneg n r st.state (hshort r) hlong_nn z)
      exact (hle_deg.trans (mul_le_mul_of_nonneg_left hdeg_w hinc_nn)).trans_eq (by ring)
    have hS4 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
          p z * ∑ u : (sc₀ n).grid, if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
        else 0) ≤ 30 * wMaxConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
      have heq_e2 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
            p z * ∑ u : (sc₀ n).grid, if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
          else 0) =
          WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st.state w) x := by
        trans ∑ z : (sc₀ n).grid, ∑ u : (sc₀ n).grid,
            if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
                x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p z else 0
        · refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val
          · rw [ite_eq_left hz, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu : x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 <;> simp [hz.1, hz.2, hu]
          · rw [ite_eq_right hz]
            exact (Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hz ⟨h.1, h.2.1⟩).symm
        · rw [Finset.sum_comm]; unfold WeightedBernoulliChernoff.score
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hxu : x u = true
          · rw [show PrefixBernoulli.bit (x u) = 1 by simp [hxu, PrefixBernoulli.bit], mul_one]
            unfold event2Weight
            by_cases huC : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w
            · rw [ite_eq_left huC]
              have hsimp : (∑ z : (sc₀ n).grid,
                  if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
                      x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                      u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p z else 0) =
                  ∑ z : (sc₀ n).grid,
                    if z.val ∈ candidates (sc₀ n) r st.state ∧ z.val ≠ w ∧
                        z.val ≠ u.val ∧ det w u.val z.val = 0 then sampling (sc₀ n) r st.state z.val else 0 := by
                refine Finset.sum_congr rfl fun z _ => ?_
                have hdet_iff : det w z.val u.val = 0 ↔ det w u.val z.val = 0 :=
                  ⟨fun h => (det_cyclic_zero h).2.2.1, fun h => (det_cyclic_zero h).2.2.1⟩
                have hne_iff : u ≠ z ↔ z.val ≠ u.val :=
                  ⟨fun h hz => h (Subtype.ext hz.symm), fun h hz => h (by rw [hz])⟩
                have hiff : (z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
                    x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0) ↔
                    (z.val ∈ candidates (sc₀ n) r st.state ∧ z.val ≠ w ∧
                    z.val ≠ u.val ∧ det w u.val z.val = 0) := by
                  simp [hxu, huC.1, huC.2, hne_iff, hdet_iff, ne_comm (a := w)]
                exact if_congr hiff rfl rfl
              rw [hsimp, Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
              rw [Finset.sum_attach ((sc₀ n).grid) (fun z' =>
                if z' ∈ candidates (sc₀ n) r st.state ∧ z' ≠ w ∧ z' ≠ u.val ∧ det w u.val z' = 0 then
                  sampling (sc₀ n) r st.state z' else 0)]
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext z'; simp only [Finset.mem_filter]
              constructor
              · rintro ⟨_, hzC, h1, h2, h3⟩; exact ⟨hzC, h1, h2, h3⟩
              · rintro ⟨hzC, h1, h2, h3⟩; exact ⟨((mem_candidates_iff _ _ _ _).mp hzC).1, hzC, h1, h2, h3⟩
            · rw [ite_eq_right huC]
              exact Finset.sum_eq_zero fun z _ => ite_eq_right fun h => huC ⟨h.2.2.2.1, h.2.2.2.2.1⟩
          · rw [show PrefixBernoulli.bit (x u) = 0 by simp [hxu, PrefixBernoulli.bit], mul_zero]
            exact Finset.sum_eq_zero fun z _ => ite_eq_right fun h => hxu h.2.2.1
      rw [heq_e2]
      have hth_eq : event2Thresh n r = 30 * wMaxConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
        unfold event2Thresh; ring
      rw [← hth_eq]; exact hex2_ok w hw_act hw_open
    have hS5 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
          p z * ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
        else 0) ≤ activeCodegConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
      have hle_od : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
            p z * ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
          else 0) ≤
          plan.increment r * plan.increment r * offDiagPairMass (sc₀ n) r st.state w ((sc₀ n).rectangle r) := by
        have hmean := event3_mean_le (sc₀ n) r st.state w ((sc₀ n).rectangle r) (hinc r) (hshort r) hlong_nn
        rw [← hinc_eq, mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hmean (hinc r))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val
        · rw [ite_eq_left hz, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (hp0 z)
          unfold event3Weight
          rw [ite_eq_left ⟨hz.1,hz.2.symm⟩, Finset.mul_sum, ← Finset.sum_filter]
          refine le_trans (b := ∑ u ∈ Finset.univ.filter (fun u : (sc₀ n).grid =>
              u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0),
              (sc₀ n).increment r * dlongInvW n r st.state u.val)
            (Finset.sum_le_sum fun u _ => sampling_le_increment_mul_inverse (sc₀ n) r st.state u.val
              (hinc r) (hshort r _) (hlong_nn _)) ?_
          refine Finset.sum_le_sum_of_injOn Subtype.val (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => le_rfl) ?_
          · intro a ha
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨_, hc, hw, hne, hd⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨(mem_openInRectangle _ _ _ _).mpr
              ((mem_candidates_iff _ _ _ _).mp hc), hw, fun h => hne (Subtype.ext h), hd⟩
          · exact fun u _ _ => mul_nonneg (hinc r) (dlongInvW_nonneg n r st.state (hshort r) hlong_nn u)
        · rw [ite_eq_right hz]
          exact mul_nonneg (hinc r) (mul_nonneg (hp0 z)
            (event3Weight_nonneg _ _ _ _ _ (hshort r) hlong_nn z))
      have hod := hoff r hrR st.state hreach hP0 w hw_act hw_open
      have h1 := hle_od.trans (mul_le_mul_of_nonneg_left hod (mul_nonneg hinc_nn hinc_nn))
      have h2 : plan.increment r * plan.increment r ≤ plan.increment r :=
        mul_le_of_le_one_right hinc_nn hinc_le1
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg activeCodegConst_nonneg (zero_le_one.trans h1log))
      linarith
    have hS1' : plan.increment r ≤ 1 * (1 + Real.log (n : ℝ)) * plan.increment r := by nlinarith
    have hS2' : ((shortDirections cutoff0).card : ℝ) * wMaxConst * plan.increment r ≤
        ((shortDirections cutoff0).card : ℝ) * wMaxConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
      have hnn : 0 ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst :=
        mul_nonneg (Nat.cast_nonneg _) wMaxConst_pos.le
      nlinarith
    linarith [hS1, hS1', hS2, hS2', hS3, hS4, hS5]
  exact hper_w
end DlongVariationBounds

end NibbleDlongVariation
