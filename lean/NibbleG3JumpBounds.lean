import NibbleG3Ex2

/-! Bit-exposure Doob gap decomposition and uniform active jump bound `M_g3`
    for `medLineObservable` on medium directions `cutoff0 < directionSize d ≤ aStar0 n`. -/
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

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
open NibbleG3shortBitExposure NibbleG3UpperBridge NibbleG3Observable NibbleG3LineFactor
open NibbleG3Proxy NibbleG3Drift NibbleG3DriftBudget NibbleG3BitExposure NibbleG3Ex2
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleG3JumpBounds

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst UShort cShortGap

private theorem cq_primitiveLine_le {n q : ℕ} {s : State} (hCq : Cq n q s)
    {z : Point} (hz : z ∈ (sc₀ n).grid) (v d : Point)
    (hOff : detFromLine v d z ≠ 0) :
    ((hittingVertices (sc₀ n).grid z (lineVertices (sc₀ n).grid v d) ∩ s.raw).card : ℝ) ≤
      (n : ℝ) ^ (eta0 / 10) := by
  rw [lineVertices_eq_lineTrace_pointAt_one]
  rw [detFromLine_eq_det_pointAt_one] at hOff
  have hou : v ≠ pointAt v d 1 := by
    intro h
    rw [← h] at hOff
    exact hOff (det_self_left_eq_zero v z)
  rcases (lineTrace (sc₀ n).grid v (pointAt v d 1)).eq_empty_or_nonempty with hempty | hne
  · have hE : hittingVertices (sc₀ n).grid z (lineTrace (sc₀ n).grid v (pointAt v d 1)) = ∅ := by
      rw [hempty]; ext x; simp [hittingVertices]
    rw [hE, Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · by_cases hcard : (lineTrace (sc₀ n).grid v (pointAt v d 1)).card = 1
    · obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hcard
      have ha_mem : a ∈ lineTrace (sc₀ n).grid v (pointAt v d 1) := haEq ▸ Finset.mem_singleton_self a
      have haG : a ∈ (sc₀ n).grid := (Finset.mem_filter.mp ha_mem).1
      have haz : z ∉ codedTrace (sc₀ n).grid a a := by
        rw [codedTrace, ite_eq_left rfl, ← haEq]
        exact fun hzL => hOff (Finset.mem_filter.mp hzL).2
      have hj : (z, a, a) ∈ codedChecks (sc₀ n).grid (sc₀ n).grid := by
        unfold codedChecks
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hz, hz⟩,
            Finset.mem_product.mpr ⟨haG, haG⟩⟩, haz⟩
      have htr : codedTrace (sc₀ n).grid a a = lineTrace (sc₀ n).grid v (pointAt v d 1) := by
        rw [codedTrace, ite_eq_left rfl, haEq]
      simpa only [htr] using hCq (z, a, a) hj
    · obtain ⟨a, _, b, _, hj, htr⟩ :=
        exists_codedCheck_of_nonempty_lineTrace (sc₀ n).grid hz hou hOff hne
      simpa only [htr] using hCq (z, a, b) hj

/-- Round-start goodness condition for the bit-exposure martingale of `(t, v, d)`. -/
def g3RoundGood (n t : ℕ) (v d : Point) (r : ℕ) (st : State) : Prop :=
  r ≤ t ∧
  Reachable (sc₀ n) r 0 initial st ∧
  GoodPrefix (sc₀ n) (P n) r st ∧
  ((r = 0 ∧ st = initial) ∨ P n r st) ∧
  (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ st.raw).card ≤ 1 ∧
  ∀ q ≤ r, medLineObservable (certifiedPlan cutoff0 eta0 n) q (t + 1)
    (run (sc₀ n) (decode st) q) v d ≤ 2 * medLineRef n (t + 1) v d

/-- Score function for the bit-exposure martingale of `(t, v, d)`. -/
noncomputable def g3Score (n t : ℕ) (v d : Point) (r : ℕ) (st : State)
    (y : (sc₀ n).grid → Bool) : ℝ :=
  medLineObservable (certifiedPlan cutoff0 eta0 n) (r + 1) (t + 1)
    (transition (sc₀ n) r st y) v d

/-- Predictable active indicator for the bit-exposure martingale of `(t, v, d)`. -/
noncomputable def g3Active (n t : ℕ) (v d : Point) {k : ℕ}
    (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k)
    (step : ℕ) (st : ExposureState (sc₀ n)) : Bool :=
  let r := step / k
  let z := coordinate order hk step
  decide (g3RoundGood n t v d r st.state ∧
    (detFromLine v d z.val ≠ 0 →
      (((revealed order step).filter fun u =>
        st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
          u.val ∈ hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d)).card : ℝ) ≤
        (n : ℝ) ^ (eta0 / 10)))

/-- One-bit Doob gap bound decomposed as a sum over `w ∈ L`. -/
theorem g3_gap_le_sum :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ v ∈ RawNibbleTarget.grid n,
      ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
      ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k),
      ∀ r (st : ExposureState (sc₀ n)) j, j < k → g3RoundGood n t v d r st.state →
        let plan := certifiedPlan cutoff0 eta0 n
        let z := coordinate order hk (k * r + j)
        let rev := revealed order (k * r + j)
        let p := roundProbs (sc₀ n) r st.state
        |BernoulliDoobExposure.gap p rev st.bits z (g3Score n t v d r st.state)| ≤
          if z.val ∈ candidates (sc₀ n) r st.state then
            ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle (t + 1)) v d,
              if IsOpenExceptLine v d (st.state.raw : Set Point) w then
                (certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))) *
                  ((if w = z.val then (1 : ℝ) else 0) +
                   (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                      ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
                    then 1 else 0) +
                   (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                      ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
                    then 1 else 0) +
                   (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                      ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                        u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                    then 1 else 0) +
                   (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
                      ∑ u : (sc₀ n).grid,
                        if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                           u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                        then p u else 0
                    else 0))
              else 0
          else 0 := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active] with n hn3 hcut hsetup hlong_pos hlongR
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hcut_n : cutoff0 ≤ n := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hgrid := sc₀_grid_eq n
  intro t ht v hv d hd k order hk r st j hjk hgood
  obtain ⟨hrt, hreach, hgp, hP0, hcard, _⟩ := hgood
  have hrR : r < R₀ n := lt_of_le_of_lt hrt ht
  have hrm : r < t + 1 := Nat.lt_succ_of_le hrt
  have hlong_p : ∀ w, 0 < st.state.longSurvival w := hlong_pos r st.state hreach hgp
  have hs_sub : st.state.raw ⊆ (certifiedPlan cutoff0 eta0 n).grid := by
    rw [hplan_grid, ← hgrid]
    exact reachable_raw_subset_grid (sc₀ n) r 0 initial st.state (by simp [initial]) hreach
  intro plan z rev p
  have hp0 : ∀ u, 0 ≤ p u :=
    roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) (fun u => (hlong_p u).le)
  have hp1 : ∀ u, p u ≤ 1 := roundProbs_le_one (sc₀ n) r st.state
  have hfresh : z ∉ rev := coordinate_fresh order hk (k * r + j)
  rw [BernoulliDoobExposure.gap_eq_expected_difference p rev st.bits hfresh]
  have habs : |BernoulliDoobExposure.expectation p rev st.bits
        (fun x => g3Score n t v d r st.state (Function.update x z true) -
          g3Score n t v d r st.state (Function.update x z false))| ≤
      BernoulliDoobExposure.expectation p rev st.bits
        (fun x => |g3Score n t v d r st.state (Function.update x z true) -
          g3Score n t v d r st.state (Function.update x z false)|) := by
    unfold BernoulliDoobExposure.expectation
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [abs_mul, abs_of_nonneg (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)]
  refine habs.trans ?_
  by_cases hzC : z.val ∈ candidates (sc₀ n) r st.state
  · rw [ite_eq_left hzC]
    let L := lineVertices (plan.grid ∩ plan.rectangle (t + 1)) v d
    have hpt : ∀ x : (sc₀ n).grid → Bool,
        PrefixBernoulli.kernel p rev st.bits x ≠ 0 →
        |g3Score n t v d r st.state (Function.update x z true) -
          g3Score n t v d r st.state (Function.update x z false)| ≤
        ∑ w ∈ L, if IsOpenExceptLine v d (st.state.raw : Set Point) w then
          (certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))) *
            ((if w = z.val then (1 : ℝ) else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
              then 1 else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
              then 1 else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then 1 else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
                ∑ u : (sc₀ n).grid,
                  if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                     u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                  then (if x u = true then (1 : ℝ) else 0) else 0
              else 0))
        else 0 := by
      intro x hkx
      have hagree : ∀ u ∈ rev, x u = st.bits u := by
        intro u hu
        by_contra hne
        apply hkx
        unfold PrefixBernoulli.kernel
        refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
        simp [PrefixBernoulli.coordinate, hu, hne]
      have hfl := medLineObservable_flip_le_ne hcut_n hrm st.state hreach v d hd hlong_p x z
      dsimp only at hfl
      rw [ite_eq_left hzC] at hfl
      refine hfl.trans (Finset.sum_le_sum fun w hw => ?_)
      by_cases ho : IsOpenExceptLine v d (st.state.raw : Set Point) w
      · rw [ite_eq_left ho, ite_eq_left ho]
        have hw_act : w ∈ activeVertices n r := by
          have hw_rect : w ∈ plan.rectangle (t + 1) := (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
          have hm_sub : plan.rectangle (t + 1) ⊆ activeVertices n (t + 1) := by
            rw [certifiedPlan_rectangle_eq]; exact rectangle_subset_activeVertices n (t + 1)
          exact activeVertices_anti (Nat.le_of_lt hrm) (hm_sub hw_rect)
        have hwL : w ∈ lineVertices plan.grid v d := by
          simp only [L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hw ⊢
          exact ⟨hw.1.1, hw.2⟩
        have hwOpen : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w :=
          (isOpen_iff_isOpenExceptLine hs_sub hcard hwL).mpr ho
        have hRw : 1 / 2 ≤ longRatio plan r st.state w :=
          hlongR r hrR st.state hreach hP0 w hw_act hwOpen
        have hcomp_step := compensator_step_ge_ratio hcut_n st.state (Function.update x z false) w
          (hlong_p w).le hRw
        have hcomp_pos : 0 < compensator (sc₀ n) r st.state w := by
          have hss : (sc₀ n).shortSurvival r w = shortWeight plan r w := by
            rw [show sc₀ n = schedule plan from (NibbleMedLineGamma.schedule_certifiedPlan_eq n).symm,
              schedule_shortSurvival_eq]
          unfold compensator; rw [hss]
          exact mul_pos (shortWeight_pos plan r w) (hlong_p w)
        have hside_pos : (0 : ℝ) < plan.side := by rw [hplan_side]; exact_mod_cast hn1
        have hpref_le : certifiedVertexCap / ((plan.side : ℝ) *
              compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update x z false)) w) ≤
            certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w)) := by
          refine div_le_div_of_nonneg_left certifiedVertexCap_pos.le
            (mul_pos compStepRatio_pos (mul_pos hside_pos hcomp_pos)) ?_
          have hid : compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w) =
              (plan.side : ℝ) * (compStepRatio * compensator (sc₀ n) r st.state w) := by ring
          rw [hid]
          exact mul_le_mul_of_nonneg_left hcomp_step hside_pos.le
        have hsum_ge :
            (if w = z.val then (1 : ℝ)
             else if detFromLine v d z.val ≠ 0 ∧
                ((∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0) ∨
                 (∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0) ∨
                 (∃ u : (sc₀ n).grid, x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0))
             then 1 else 0) ≤
            (if w = z.val then (1 : ℝ) else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
              then 1 else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
              then 1 else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then 1 else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
                ∑ u : (sc₀ n).grid,
                  if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                     u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                  then (if x u = true then (1 : ℝ) else 0) else 0
              else 0) := by
          have h5_nn : 0 ≤ (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
                ∑ u : (sc₀ n).grid,
                  if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                     u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                  then (if x u = true then (1 : ℝ) else 0) else 0
              else 0) := by
            split_ifs
            · exact Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num
            · exact le_rfl
          by_cases hwz : w = z.val
          · rw [ite_eq_left hwz, ite_eq_left hwz]
            have h20 : (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
              then (1 : ℝ) else 0) = 0 := by simp [hwz]
            have h30 : (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
              then (1 : ℝ) else 0) = 0 := by simp [hwz]
            have h40 : (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then (1 : ℝ) else 0) = 0 := by simp [hwz]
            linarith
          · rw [ite_eq_right hwz, ite_eq_right hwz, zero_add]
            by_cases hcond : detFromLine v d z.val ≠ 0 ∧
              ((∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0) ∨
               (∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0) ∨
               (∃ u : (sc₀ n).grid, x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                 u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0))
            · rw [ite_eq_left hcond]
              obtain ⟨hz_off, hcases⟩ := hcond
              have hnn2 : (0 : ℝ) ≤ if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
                then 1 else 0 := by split_ifs <;> norm_num
              have hnn3 : (0 : ℝ) ≤ if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
                then 1 else 0 := by split_ifs <;> norm_num
              have hnn4 : (0 : ℝ) ≤ if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then 1 else 0 := by split_ifs <;> norm_num
              rcases hcases with hc2 | hc3 | ⟨u, hxu, huC, huw, huz, hdet⟩
              · rw [if_pos ⟨hwz, hz_off, hc2⟩]; linarith
              · have hc3' : w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                    ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 := ⟨hwz, hz_off, hc3⟩
                rw [ite_eq_left hc3']; linarith
              · by_cases hurev : u ∈ rev
                · have hbu : st.bits u = true := by rw [← hagree u hurev]; exact hxu
                  have hc4 : w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                      ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                        u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 :=
                    ⟨hwz, hz_off, u, hurev, hbu, huC, huw, huz, hdet⟩
                  rw [if_pos hc4]
                  linarith
                · have hge1 : (1 : ℝ) ≤ ∑ u' : (sc₀ n).grid,
                      if u' ∉ rev ∧ u'.val ∈ candidates (sc₀ n) r st.state ∧
                         u'.val ≠ w ∧ u' ≠ z ∧ det w z.val u'.val = 0
                      then (if x u' = true then (1 : ℝ) else 0) else 0 := by
                    calc
                      (1 : ℝ) = if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                          u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                        then (if x u = true then (1 : ℝ) else 0) else 0 := by
                          simp [hurev, huC, huw, huz, hdet, hxu]
                      _ ≤ _ := Finset.single_le_sum
                          (f := fun u' : (sc₀ n).grid =>
                            if u' ∉ rev ∧ u'.val ∈ candidates (sc₀ n) r st.state ∧
                               u'.val ≠ w ∧ u' ≠ z ∧ det w z.val u'.val = 0
                            then (if x u' = true then (1 : ℝ) else 0) else 0)
                          (fun u' _ => by split_ifs <;> norm_num)
                          (Finset.mem_univ u)
                  have hc5 : w ≠ z.val ∧ detFromLine v d z.val ≠ 0 := ⟨hwz, hz_off⟩
                  rw [if_pos hc5]
                  linarith
            · rw [ite_eq_right hcond]
              have hnn2 : (0 : ℝ) ≤ if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
                then 1 else 0 := by split_ifs <;> norm_num
              have hnn3 : (0 : ℝ) ≤ if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
                then 1 else 0 := by split_ifs <;> norm_num
              have hnn4 : (0 : ℝ) ≤ if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then 1 else 0 := by split_ifs <;> norm_num
              linarith
        exact mul_le_mul hpref_le hsum_ge (by split_ifs <;> norm_num)
          (div_nonneg certifiedVertexCap_pos.le
            (mul_nonneg compStepRatio_pos.le (mul_nonneg hside_pos.le hcomp_pos.le)))
      · rw [ite_eq_right ho, ite_eq_right ho]
    have hstep1 : BernoulliDoobExposure.expectation p rev st.bits
          (fun x => |g3Score n t v d r st.state (Function.update x z true) -
            g3Score n t v d r st.state (Function.update x z false)|) ≤
        BernoulliDoobExposure.expectation p rev st.bits (fun x =>
          ∑ w ∈ L, if IsOpenExceptLine v d (st.state.raw : Set Point) w then
            (certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))) *
              ((if w = z.val then (1 : ℝ) else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
                then 1 else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
                then 1 else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then 1 else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
                  ∑ u : (sc₀ n).grid,
                    if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                       u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                    then (if x u = true then (1 : ℝ) else 0) else 0
                else 0))
          else 0) := by
      unfold BernoulliDoobExposure.expectation
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hkx : PrefixBernoulli.kernel p rev st.bits x = 0
      · simp [hkx]
      · exact mul_le_mul_of_nonneg_left (hpt x hkx) (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)
    refine hstep1.trans_eq ?_
    unfold BernoulliDoobExposure.expectation
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases ho : IsOpenExceptLine v d (st.state.raw : Set Point) w
    · simp only [ite_eq_left ho]
      set pref := certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))
      set c14 : ℝ := (if w = z.val then (1 : ℝ) else 0) +
        (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
           ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
         then 1 else 0) +
        (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
           ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
         then 1 else 0) +
        (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
           ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
             u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
         then 1 else 0)
      have hker1 : (∑ x : (sc₀ n).grid → Bool, PrefixBernoulli.kernel p rev st.bits x) = 1 :=
        PrefixBernoulli.kernel_sum p rev st.bits
      by_cases hwz : w ≠ z.val ∧ detFromLine v d z.val ≠ 0
      · simp only [ite_eq_left hwz, mul_add]
        rw [Finset.sum_add_distrib]
        have hconst : (∑ x : (sc₀ n).grid → Bool,
            PrefixBernoulli.kernel p rev st.bits x * (pref * c14)) = pref * c14 := by
          rw [← Finset.sum_mul, hker1, one_mul]
        rw [hconst]
        congr 1
        simp_rw [← mul_assoc, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
        · simp only [ite_eq_left hu]
          have hbit_exp : (∑ x : (sc₀ n).grid → Bool,
              PrefixBernoulli.kernel p rev st.bits x * (if x u = true then (1 : ℝ) else 0)) = p u := by
            have h := BernoulliDoobExposure.expectation_split p rev st.bits hu.1
              (fun x => if x u = true then (1 : ℝ) else 0)
            unfold BernoulliDoobExposure.onBit at h
            unfold BernoulliDoobExposure.expectation at h
            dsimp only at h
            have ht_eq : (∑ x : (sc₀ n).grid → Bool,
                PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u true) x *
                  (if x u = true then (1 : ℝ) else 0)) = 1 := by
              calc
                (∑ x : (sc₀ n).grid → Bool,
                    PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u true) x *
                      (if x u = true then (1 : ℝ) else 0))
                  = ∑ x : (sc₀ n).grid → Bool,
                      PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u true) x := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    by_cases hxu : x u = true
                    · simp [hxu]
                    · have hk0 : PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u true) x = 0 := by
                        unfold PrefixBernoulli.kernel
                        refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
                        simp [PrefixBernoulli.coordinate, hxu]
                      simp [hk0]
                _ = 1 := PrefixBernoulli.kernel_sum p (insert u rev) (Function.update st.bits u true)
            have hf_eq : (∑ x : (sc₀ n).grid → Bool,
                PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u false) x *
                  (if x u = true then (1 : ℝ) else 0)) = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              by_cases hxu : x u = true
              · have hk0 : PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u false) x = 0 := by
                  unfold PrefixBernoulli.kernel
                  refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
                  simp [PrefixBernoulli.coordinate, hxu]
                simp [hk0]
              · simp [hxu]
            rw [ht_eq, hf_eq] at h
            linarith
          have hrew : (∑ x : (sc₀ n).grid → Bool,
              PrefixBernoulli.kernel p rev st.bits x * pref * (if x u = true then (1 : ℝ) else 0)) =
              pref * (∑ x : (sc₀ n).grid → Bool,
                PrefixBernoulli.kernel p rev st.bits x * (if x u = true then (1 : ℝ) else 0)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          rw [hrew, hbit_exp]
        · simp only [ite_eq_right hu, mul_zero, Finset.sum_const_zero]
      · simp only [ite_eq_right hwz, add_zero]
        rw [← Finset.sum_mul, hker1, one_mul]
    · simp only [ite_eq_right ho, mul_zero, Finset.sum_const_zero]
  · rw [ite_eq_right hzC]
    have hzero : ∀ x : (sc₀ n).grid → Bool,
        |g3Score n t v d r st.state (Function.update x z true) -
          g3Score n t v d r st.state (Function.update x z false)| = 0 := by
      intro x
      have hfl := medLineObservable_flip_le_ne hcut_n hrm st.state hreach v d hd hlong_p x z
      dsimp only at hfl
      rw [ite_eq_right hzC] at hfl
      exact le_antisymm hfl (abs_nonneg _)
    unfold BernoulliDoobExposure.expectation
    simp [hzero]

/-- Constant for the uniform active one-bit jump bound `M_g3 n = CM_g3 * n^(-19/5 * eta0)`. -/
noncomputable def CM_g3 : ℝ :=
  (4 + ((shortDirections cutoff0).card : ℝ)) * certifiedVertexCap / compStepRatio

theorem CM_g3_pos : 0 < CM_g3 := by
  unfold CM_g3
  exact div_pos (mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) (shortDirections cutoff0).card])
    certifiedVertexCap_pos) compStepRatio_pos

/-- Uniform one-bit jump bound `M_g3 n = CM_g3 * n^(-19/5 * eta0)`. -/
noncomputable def M_g3 (n : ℕ) : ℝ :=
  CM_g3 * (n : ℝ) ^ (-(19 : ℝ) / 5 * eta0)

/-- Active-step gap bound: whenever `g3Active ... (k * r + j) st = true`,
    `|gap| ≤ M_g3 n`. -/
theorem g3_active_gap_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ v ∈ RawNibbleTarget.grid n,
      ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
      ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k),
      ∀ r (st : ExposureState (sc₀ n)) j, j < k →
        g3Active n t v d order hk (k * r + j) st = true →
        |BernoulliDoobExposure.gap (roundProbs (sc₀ n) r st.state)
          (revealed order (k * r + j)) st.bits (coordinate order hk (k * r + j))
          (g3Score n t v d r st.state)| ≤ M_g3 n := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, g3_gap_le_sum,
    compensator_ge_of_goodPrefix_active, eventually_G1a_initial] with
    n hn3 hcut hsetup hgap_sum hcomp_lo hG1a0
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hcut_n : cutoff0 ≤ n := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hgrid := sc₀_grid_eq n
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 10) :=
    Real.one_le_rpow hnR (by norm_num [eta0])
  intro t ht v hv d hd k order hk r st j hjk hact
  obtain ⟨hd_aStar, hd_gt⟩ := Finset.mem_filter.mp hd
  have hdiv : (k * r + j) / k = r := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hjk, Nat.add_zero]
  unfold g3Active at hact
  rw [hdiv, decide_eq_true_eq] at hact
  obtain ⟨hgood, hrev_card⟩ := hact
  have ⟨hrt, hreach, hgp, hP0, hcard, _⟩ := hgood
  have hrR : r < R₀ n := lt_of_le_of_lt hrt ht
  have hrm : r < t + 1 := Nat.lt_succ_of_le hrt
  have hbase := hgap_sum t ht v hv d hd k order hk r st j hjk hgood
  dsimp only at hbase
  set plan := certifiedPlan cutoff0 eta0 n
  set z := coordinate order hk (k * r + j)
  set rev := revealed order (k * r + j)
  set p := roundProbs (sc₀ n) r st.state
  set L := lineVertices (plan.grid ∩ plan.rectangle (t + 1)) v d
  have hM_nn : 0 ≤ M_g3 n := mul_nonneg CM_g3_pos.le (Real.rpow_nonneg hn_pos.le _)
  by_cases hzC : z.val ∈ candidates (sc₀ n) r st.state
  · rw [ite_eq_left hzC] at hbase
    have hlong_nn := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st.state hreach (fun _ => zero_le_one)
    have hpref_unif : ∀ w ∈ L,
        IsOpenExceptLine v d (st.state.raw : Set Point) w →
        certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w)) ≤
          (certifiedVertexCap / compStepRatio) * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) := by
      intro w hw _
      have hw_act : w ∈ activeVertices n r := by
        have hw_rect : w ∈ plan.rectangle (t + 1) := (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
        have hm_sub : plan.rectangle (t + 1) ⊆ activeVertices n (t + 1) := by
          rw [certifiedPlan_rectangle_eq]; exact rectangle_subset_activeVertices n (t + 1)
        exact activeVertices_anti (Nat.le_of_lt hrm) (hm_sub hw_rect)
      have hc_lo := hcomp_lo r hrR st.state hreach hP0 hgp w hw_act
      have hinv := inv_side_comp_le_rpow hn1 hc_lo
      rw [hplan_side]
      have hid : ∀ (C r0 s c : ℝ), C / (r0 * (s * c)) = (C / r0) * (1 / (s * c)) :=
        fun _ _ _ _ => by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hinv (div_nonneg certifiedVertexCap_pos.le compStepRatio_pos.le)
    have hpull : (∑ w ∈ L,
          if IsOpenExceptLine v d (st.state.raw : Set Point) w then
            (certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))) *
              ((if w = z.val then (1 : ℝ) else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
                then 1 else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
                then 1 else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then 1 else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
                  ∑ u : (sc₀ n).grid,
                    if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                       u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                    then p u else 0
                else 0))
          else 0) ≤
        ((certifiedVertexCap / compStepRatio) * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)) *
          ((∑ w ∈ L, if w = z.val then (1 : ℝ) else 0) +
           (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
            then (1 : ℝ) else 0) +
           (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
            then (1 : ℝ) else 0) +
           (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
            then (1 : ℝ) else 0) +
           (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
              ∑ u : (sc₀ n).grid,
                if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                   u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then p u else 0
            else 0)) := by
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      have hterm_nn : 0 ≤ (if w = z.val then (1 : ℝ) else 0) +
          (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
             ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
           then 1 else 0) +
          (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
             ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
           then 1 else 0) +
          (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
             ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
               u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
           then 1 else 0) +
          (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
             ∑ u : (sc₀ n).grid,
               if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
               then p u else 0
           else 0) := by
        have hp0 : ∀ u, 0 ≤ p u := roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) hlong_nn
        refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
        · split_ifs <;> norm_num
        · split_ifs <;> norm_num
        · split_ifs <;> norm_num
        · split_ifs <;> norm_num
        · split_ifs
          · exact Finset.sum_nonneg fun u _ => by split_ifs; exact hp0 u; exact le_rfl
          · exact le_rfl
      by_cases ho : IsOpenExceptLine v d (st.state.raw : Set Point) w
      · rw [ite_eq_left ho]
        exact mul_le_mul_of_nonneg_right (hpref_unif w hw ho) hterm_nn
      · rw [ite_eq_right ho]
        exact mul_nonneg (mul_nonneg (div_nonneg certifiedVertexCap_pos.le compStepRatio_pos.le)
          (Real.rpow_nonneg hn_pos.le _)) hterm_nn
    have hS1 : (∑ w ∈ L, if w = z.val then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    have hS2 : (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
        then (1 : ℝ) else 0) ≤ ((shortDirections cutoff0).card : ℝ) := by
      rw [Finset.sum_boole]
      have hcard_le : (L.filter fun w => w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0).card ≤
          (shortDirections cutoff0).card := by
        let S := L.filter fun w => w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
        have hex : ∀ w ∈ S, ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 :=
          fun w hw => (Finset.mem_filter.mp hw).2.2.2
        refine Finset.card_le_card_of_injOn
          (fun w => if h : w ∈ S then (hex w h).choose else (0, 0))
          (fun w hw => by
            have hw' : w ∈ S := Finset.mem_coe.mp hw
            dsimp only
            rw [dite_eq_left hw']
            exact Finset.mem_coe.mpr (hex w hw').choose_spec.1) ?_
        intro w1 hw1 w2 hw2 heq
        have hw1' : w1 ∈ S := Finset.mem_coe.mp hw1
        have hw2' : w2 ∈ S := Finset.mem_coe.mp hw2
        dsimp only at heq
        rw [dite_eq_left hw1', dite_eq_left hw2'] at heq
        set d' := (hex w1 hw1').choose
        have hd' : d' ∈ shortDirections cutoff0 := (hex w1 hw1').choose_spec.1
        have h1 : detFromLine w1 d' z.val = 0 := (hex w1 hw1').choose_spec.2
        have h2 : detFromLine w2 d' z.val = 0 := by rw [heq]; exact (hex w2 hw2').choose_spec.2
        have hw1L : detFromLine v d w1 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1').1).2
        have hw2L : detFromLine v d w2 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2').1).2
        by_contra hne
        have hdw12 : detFromLine w1 d w2 = 0 := by unfold detFromLine at hw1L hw2L ⊢; linarith
        have hd'w12 : detFromLine w1 d' w2 = 0 := by unfold detFromLine at h1 h2 ⊢; linarith
        have heqd := eq_of_mem_shortDirections_detFromLine_gen hd_aStar hd'
          (Ne.symm hne) hdw12 hd'w12
        have hsize' := (mem_shortDirections_iff.mp hd').1
        rw [← heqd] at hsize'
        omega
      exact_mod_cast hcard_le
    have hS3 : (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
        then (1 : ℝ) else 0) ≤ (n : ℝ) ^ (eta0 / 10) := by
      by_cases hz_off : detFromLine v d z.val ≠ 0
      · rcases hP0 with ⟨_, hinit⟩ | hP
        · have h0 : ∀ w ∈ L, (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
            then (1 : ℝ) else 0) = 0 := by
            intro w _; rw [hinit]; simp [initial]
          rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
          exact Real.rpow_nonneg hn_pos.le _
        · rw [Finset.sum_boole]
          let S := L.filter fun w => w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
            ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
          have hex : ∀ w ∈ S, ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 :=
            fun w hw => (Finset.mem_filter.mp hw).2.2.2
          have hsub : S.card ≤ (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d) ∩
              st.state.raw).card := by
            refine Finset.card_le_card_of_injOn
              (fun w => if h : w ∈ S then (hex w h).choose else (0, 0)) ?_ ?_
            · intro w hw
              have hw' : w ∈ S := Finset.mem_coe.mp hw
              dsimp only
              rw [dite_eq_left hw']
              set u := (hex w hw').choose
              obtain ⟨huR, _, huz, hdet⟩ := (hex w hw').choose_spec
              have huG : u ∈ (sc₀ n).grid :=
                reachable_raw_subset_grid (sc₀ n) r 0 initial st.state (by simp [initial]) hreach huR
              have hwG : w ∈ lineVertices (sc₀ n).grid v d := by
                have hw'' := (Finset.mem_filter.mp hw').1
                simp only [L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hw'' ⊢
                exact ⟨hgrid.symm ▸ hplan_grid ▸ hw''.1.1, hw''.2⟩
              exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨huG, huz, w, hwG,
                by change det w z.val u = 0 at hdet; unfold det at hdet ⊢; linear_combination hdet⟩, huR⟩)
            · intro w1 hw1 w2 hw2 heq
              have hw1' : w1 ∈ S := Finset.mem_coe.mp hw1
              have hw2' : w2 ∈ S := Finset.mem_coe.mp hw2
              dsimp only at heq
              rw [dite_eq_left hw1', dite_eq_left hw2'] at heq
              set u := (hex w1 hw1').choose
              obtain ⟨_, _, huz, h1⟩ := (hex w1 hw1').choose_spec
              have h2 : det w2 z.val u = 0 := by rw [heq]; exact (hex w2 hw2').choose_spec.2.2.2
              exact eq_of_detFromLine_two hz_off
                (Finset.mem_filter.mp (Finset.mem_filter.mp hw1').1).2
                (Finset.mem_filter.mp (Finset.mem_filter.mp hw2').1).2 h1 h2 huz
          exact (show (S.card : ℝ) ≤ _ by exact_mod_cast hsub).trans
            (cq_primitiveLine_le (P_cq hP) z.property v d hz_off)
      · have h0 : ∀ w ∈ L, (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
            ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
          then (1 : ℝ) else 0) = 0 := fun w _ => by simp [hz_off]
        rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
        exact Real.rpow_nonneg hn_pos.le _
    have hS4 : (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
        then (1 : ℝ) else 0) ≤ (n : ℝ) ^ (eta0 / 10) := by
      by_cases hz_off : detFromLine v d z.val ≠ 0
      · rw [Finset.sum_boole]
        let S := L.filter fun w => w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
        have hex : ∀ w ∈ S, ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 :=
          fun w hw => (Finset.mem_filter.mp hw).2.2.2
        have hsub : S.card ≤ (rev.filter fun u =>
            st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ∈ hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d)).card := by
          refine Finset.card_le_card_of_injOn
            (fun w => if h : w ∈ S then (hex w h).choose else z) ?_ ?_
          · intro w hw
            have hw' : w ∈ S := Finset.mem_coe.mp hw
            dsimp only
            rw [dite_eq_left hw']
            set u := (hex w hw').choose
            obtain ⟨hurev, hbu, huC, _, huz, hdet⟩ := (hex w hw').choose_spec
            have huz_val : u.val ≠ z.val := fun h => huz (Subtype.ext h)
            have hwG : w ∈ lineVertices (sc₀ n).grid v d := by
              have hw'' := (Finset.mem_filter.mp hw').1
              simp only [L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hw'' ⊢
              exact ⟨hgrid.symm ▸ hplan_grid ▸ hw''.1.1, hw''.2⟩
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hurev, hbu, huC,
              Finset.mem_filter.mpr ⟨u.property, huz_val, w, hwG,
                by change det w z.val u.val = 0 at hdet; unfold det at hdet ⊢; linear_combination hdet⟩⟩)
          · intro w1 hw1 w2 hw2 heq
            have hw1' : w1 ∈ S := Finset.mem_coe.mp hw1
            have hw2' : w2 ∈ S := Finset.mem_coe.mp hw2
            dsimp only at heq
            rw [dite_eq_left hw1', dite_eq_left hw2'] at heq
            set u := (hex w1 hw1').choose
            obtain ⟨_, _, _, _, huz, h1⟩ := (hex w1 hw1').choose_spec
            have h2 : det w2 z.val u.val = 0 := by rw [heq]; exact (hex w2 hw2').choose_spec.2.2.2.2.2
            exact eq_of_detFromLine_two hz_off
              (Finset.mem_filter.mp (Finset.mem_filter.mp hw1').1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp hw2').1).2 h1 h2
              (fun h => huz (Subtype.ext h))
        exact (show (S.card : ℝ) ≤ _ by exact_mod_cast hsub).trans (hrev_card hz_off)
      · have h0 : ∀ w ∈ L, (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
            ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
          then (1 : ℝ) else 0) = 0 := fun w _ => by simp [hz_off]
        rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
        exact Real.rpow_nonneg hn_pos.le _
    have hS5 : (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
          ∑ u : (sc₀ n).grid,
            if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
               u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
            then p u else 0
        else 0) ≤ 1 := by
      by_cases hz_off : detFromLine v d z.val ≠ 0
      · have hswap : (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
            ∑ u : (sc₀ n).grid,
              if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                 u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then p u else 0
          else 0) ≤
          ∑ u : (sc₀ n).grid,
            if u.val ∈ eligible (sc₀ n) r st.state
                (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))
            then p u else 0 := by
          have hle_in : (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
              ∑ u : (sc₀ n).grid,
                if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                   u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then p u else 0
            else 0) =
            ∑ u : (sc₀ n).grid, ∑ w ∈ L,
              if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                 u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                 u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then p u else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hwz : w ≠ z.val ∧ detFromLine v d z.val ≠ 0
            · simp only [ite_eq_left hwz]
              refine Finset.sum_congr rfl fun u _ => by simp [hwz]
            · simp only [ite_eq_right hwz]
              symm
              refine Finset.sum_eq_zero fun u _ => by rw [if_neg (fun h => hwz ⟨h.1, h.2.1⟩)]
          rw [hle_in]
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hex : ∃ w ∈ L, w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
          · obtain ⟨w0, hw0L, _, _, _, huC, _, huz, hdet0⟩ := hex
            have hu_elig : u.val ∈ eligible (sc₀ n) r st.state
                (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d)) := by
              have hw0G : w0 ∈ lineVertices (sc₀ n).grid v d := by
                simp only [L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hw0L ⊢
                exact ⟨hgrid.symm ▸ hplan_grid ▸ hw0L.1.1, hw0L.2⟩
              exact Finset.mem_inter.mpr ⟨huC, Finset.mem_filter.mpr
                ⟨u.property, fun h => huz (Subtype.ext h), w0, hw0G, by unfold det at hdet0 ⊢; linarith⟩⟩
            rw [ite_eq_left hu_elig]
            have huniq : ∀ w ∈ L, w ≠ w0 →
                (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                   u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                   u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                 then p u else 0) = 0 := by
              intro w hwL hne
              split_ifs with h
              · exfalso
                exact hne (eq_of_detFromLine_two hz_off
                  (Finset.mem_filter.mp hwL).2 (Finset.mem_filter.mp hw0L).2
                  h.2.2.2.2.2.2 hdet0 (fun h' => huz (Subtype.ext h')))
              · rfl
            rw [Finset.sum_eq_single w0 huniq (fun h => absurd hw0L h)]
            split_ifs
            · exact le_rfl
            · exact roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) hlong_nn u
          · push Not at hex
            have h0 : ∀ w ∈ L, (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then p u else 0) = 0 := fun w hw => by
              split_ifs with h
              · exact absurd h.2.2.2.2.2.2 (hex w hw h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1)
              · rfl
            rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
            split_ifs
            · exact roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) hlong_nn u
            · exact le_rfl
        have hG1a_r : G1a n r st.state := by
          rcases hP0 with ⟨rfl, hst0⟩ | hP
          · rw [hst0]; exact hG1a0
          · exact P_g1a hP
        have hhit := hittingWeight_primitiveLine_le_of_G1a hn1 hG1a_r z.property v d hz_off
        have hmean : (∑ u : (sc₀ n).grid,
              if u.val ∈ eligible (sc₀ n) r st.state
                  (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))
              then p u else 0) ≤
            (sc₀ n).increment r *
              hittingWeight (sc₀ n) r st.state
                (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d)) := by
          have h1 : (∑ u : (sc₀ n).grid,
                if u.val ∈ eligible (sc₀ n) r st.state
                    (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))
                then p u else 0) ≤
              ∑ u : (sc₀ n).grid,
                if u.val ∈ eligible (sc₀ n) r st.state
                    (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))
                then (sc₀ n).increment r * (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state u.val))
                else 0 := by
            refine Finset.sum_le_sum fun u _ => ?_
            split_ifs
            · change sampling (sc₀ n) r st.state u.val ≤ _
              unfold sampling
              split_ifs
              · exact (min_le_right _ _).trans_eq (div_eq_mul_one_div _ _)
              · exact mul_nonneg (hinc r) (div_nonneg zero_le_one
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r u.val) (hlong_nn u.val))))
            · exact le_rfl
          refine h1.trans_eq ?_
          rw [Finset.univ_eq_attach, Finset.sum_attach (sc₀ n).grid
            (fun u => if u ∈ eligible (sc₀ n) r st.state
                (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))
              then (sc₀ n).increment r * (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state u))
              else 0)]
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          congr 1
          have hfeq : (sc₀ n).grid.filter (fun u => u ∈ eligible (sc₀ n) r st.state
              (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))) =
              eligible (sc₀ n) r st.state
                (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d)) := by
            ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
            intro hu; exact ((mem_candidates_iff _ _ _ _).mp (Finset.mem_inter.mp hu).1).1
          rw [hfeq]; rfl
        have hinc_le : (sc₀ n).increment r ≤ (n : ℝ) ^ (-eta0 / 5) :=
          certifiedSchedule_increment_le cutoff0 eta0 n r hn1
        refine hswap.trans (hmean.trans ?_)
        calc
          (sc₀ n).increment r * hittingWeight (sc₀ n) r st.state
              (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))
            ≤ (n : ℝ) ^ (-eta0 / 5) * (n : ℝ) ^ (eta0 / 20) :=
              mul_le_mul hinc_le hhit
                (Finset.sum_nonneg fun u _ => div_nonneg zero_le_one
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r u) (hlong_nn u))))
                (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
      · have h0 : ∀ w ∈ L, (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
            ∑ u : (sc₀ n).grid,
              if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                 u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then p u else 0
          else 0) = 0 := fun w _ => by simp [hz_off]
        rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
        exact zero_le_one
    have hsum_tot :
        (∑ w ∈ L, if w = z.val then (1 : ℝ) else 0) +
        (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
           ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
         then (1 : ℝ) else 0) +
        (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
           ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
         then (1 : ℝ) else 0) +
        (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
           ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
             u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
         then (1 : ℝ) else 0) +
        (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
           ∑ u : (sc₀ n).grid,
             if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
             then p u else 0
         else 0) ≤
        (4 + ((shortDirections cutoff0).card : ℝ)) * (n : ℝ) ^ (eta0 / 10) := by
      have hD_le : ((shortDirections cutoff0).card : ℝ) ≤
          ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 10) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hpow1
      linarith
    refine hbase.trans (hpull.trans ?_)
    have hmul_le := mul_le_mul_of_nonneg_left hsum_tot
      (mul_nonneg (div_nonneg certifiedVertexCap_pos.le compStepRatio_pos.le)
        (Real.rpow_nonneg hn_pos.le (-(39 : ℝ) / 10 * eta0)))
    refine hmul_le.trans_eq ?_
    unfold M_g3 CM_g3
    have hpow_comb : (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) * (n : ℝ) ^ (eta0 / 10) =
        (n : ℝ) ^ (-(19 : ℝ) / 5 * eta0) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hid : ∀ (C r0 D p1 p2 p3 : ℝ), p1 * p2 = p3 →
        (C / r0 * p1) * (D * p2) = (D * C / r0) * p3 := by
      intro C r0 D p1 p2 p3 h; rw [← h]; ring
    exact hid certifiedVertexCap compStepRatio (4 + ((shortDirections cutoff0).card : ℝ))
      ((n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)) ((n : ℝ) ^ (eta0 / 10))
      ((n : ℝ) ^ (-(19 : ℝ) / 5 * eta0)) hpow_comb
  · rw [ite_eq_right hzC] at hbase
    exact hbase.trans hM_nn

end NibbleG3JumpBounds
