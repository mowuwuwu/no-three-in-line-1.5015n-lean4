import NibbleG3UpperBridge

/-! Medium-direction line observable `medLineObservable`, its initial and terminal
identities, nonnegativity, and `medLineGamma` transition/replay recurrence. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 600000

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
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleG3Observable

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
private theorem schedule_grid_eq (p : Plan) : (schedule p).grid = p.grid := rfl
private theorem schedule_rectangle_eq (p : Plan) (t : ℕ) : (schedule p).rectangle t = p.rectangle t := rfl
private theorem schedule_side_eq (p : Plan) : (schedule p).side = p.side := rfl

attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst

/-! ### `medLineGamma` replay and transition recurrence -/

/-- Transitioning from a reachable state `st` at step `r` multiplies `medLineGamma`
by the pre-sampling factor `medLineFactor sc L r st`, independent of the current-round `bits`. -/
theorem medLineGamma_transition_succ (sc : Schedule) (L : Finset Point) (r : ℕ)
    (st : State) (bits : sc.grid → Bool) (hreach : Reachable sc r 0 initial st) :
    medLineGamma sc L (decode (transition sc r st bits)) (r + 1) =
      medLineGamma sc L (decode st) r * medLineFactor sc L r st := by
  rw [medLineGamma_succ]
  congr 1
  · unfold medLineGamma
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjr : j ≤ r := Nat.le_of_lt (Finset.mem_range.mp hj)
    rw [run_decode_transition_eq_of_le sc r st bits hjr]
  · rw [run_decode_transition_eq_of_le sc r st bits le_rfl, reachable_replay sc r st hreach]

/-- `medLineGamma` evaluated on a prefix replay state agrees with the full history. -/
theorem medLineGamma_run_decode (sc : Schedule) (L : Finset Point)
    (bits : ℕ → Point → Bool) (r : ℕ) :
    medLineGamma sc L (decode (run sc bits r)) r = medLineGamma sc L bits r := by
  unfold medLineGamma
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [replay_eq sc bits (Nat.le_of_lt (Finset.mem_range.mp hj))]

/-! ### Medium directions vs. short directions -/

/-- A direction with `cutoff < directionSize d` does not belong to `shortDirections cutoff`. -/
theorem not_mem_shortDirections_of_gt {cutoff : ℕ} {d : Point} (hd : cutoff < directionSize d) :
    d ∉ shortDirections cutoff := by
  intro hmem
  exact (not_lt_of_ge (mem_shortDirections_iff.mp hmem).1) hd

/-- Erasing a medium direction `d` (`cutoff < directionSize d`) leaves `shortDirections cutoff`
unchanged. -/
theorem shortDirections_erase_of_gt {cutoff : ℕ} {d : Point} (hd : cutoff < directionSize d) :
    (shortDirections cutoff).erase d = shortDirections cutoff :=
  Finset.erase_eq_of_notMem (not_mem_shortDirections_of_gt hd)

/-- For a medium direction `d` (`plan.cutoff < directionSize d`), `vertexHarmonicExcept`
equals the full `vertexHarmonic`. -/
theorem vertexHarmonicExcept_eq_vertexHarmonic (plan : Plan) (drawn : Finset Point)
    (r horizon : ℕ) (w d : Point) (hd : plan.cutoff < directionSize d) :
    vertexHarmonicExcept plan drawn r horizon w d =
      vertexHarmonic plan drawn r horizon w := by
  unfold vertexHarmonicExcept vertexHarmonic phiProduct
  rw [shortDirections_erase_of_gt hd]

/-! ### Medium-line observable definition and boundary values -/

/-- Medium-direction line observable `M_r` for target horizon `horizon` and line `L(v, d)`. -/
noncomputable def medLineObservable (plan : Plan) (r horizon : ℕ) (st : State)
    (v d : Point) : ℝ :=
  (medLineGamma (schedule plan) (lineVertices plan.grid v d) (decode st) r / (plan.side : ℝ)) *
    ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle horizon) v d,
      if IsOpenExceptLine v d (st.raw : Set Point) w then
        vertexHarmonicExcept plan st.raw r horizon w d / compensator (schedule plan) r st w
      else 0

/-- At `r = 0`, `M_0 = |L ∩ rectangle(horizon)| / plan.side`. -/
theorem medLineObservable_initial (plan : Plan) (horizon : ℕ) (v d : Point) :
    medLineObservable plan 0 horizon initial v d =
      ((lineVertices (plan.grid ∩ plan.rectangle horizon) v d).card : ℝ) / (plan.side : ℝ) := by
  unfold medLineObservable
  rw [medLineGamma_zero]
  have hterm : ∀ w ∈ lineVertices (plan.grid ∩ plan.rectangle horizon) v d,
      (if IsOpenExceptLine v d (initial.raw : Set Point) w then
        vertexHarmonicExcept plan initial.raw 0 horizon w d / compensator (schedule plan) 0 initial w
      else 0) = 1 := by
    intro w _
    have ho : IsOpenExceptLine v d (initial.raw : Set Point) w :=
      ⟨by simp [initial], fun a ha _ _ _ _ => by simp [initial] at ha⟩
    have hc : compensator (schedule plan) 0 initial w = 1 := by
      simp [compensator, initial, schedule_shortSurvival_eq, shortWeight_initial]
    rw [ite_eq_left ho, show initial.raw = ∅ from rfl, vertexHarmonicExcept_initial, hc, div_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
    div_mul_eq_mul_div, one_mul]

/-- Exact terminal identity: when `(L ∩ st.raw).card ≤ 1` and `st.raw ⊆ plan.grid`,
`M_horizon = medLineGamma * hittingWeight`. -/
theorem medLineObservable_terminal (plan : Plan) (horizon : ℕ) (st : State) (v d : Point)
    (hsub : st.raw ⊆ plan.grid)
    (hcard : (lineVertices plan.grid v d ∩ st.raw).card ≤ 1) :
    medLineObservable plan horizon horizon st v d =
      medLineGamma (schedule plan) (lineVertices plan.grid v d) (decode st) horizon *
        hittingWeight (schedule plan) horizon st (lineVertices plan.grid v d) := by
  classical
  let sc := schedule plan
  have hgrid : sc.grid = plan.grid := schedule_grid_eq plan
  have hrect : sc.rectangle horizon = plan.rectangle horizon := schedule_rectangle_eq plan horizon
  have hside : sc.side = plan.side := schedule_side_eq plan
  unfold medLineObservable hittingWeight eligible
  rw [div_eq_mul_inv, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  have hfilter : candidates sc horizon st ∩ lineVertices plan.grid v d =
      (lineVertices (plan.grid ∩ plan.rectangle horizon) v d).filter
        (fun w => IsOpenExceptLine v d (st.raw : Set Point) w) := by
    ext w
    simp only [Finset.mem_inter, mem_candidates_iff, lineVertices, Finset.mem_filter,
      hgrid, hrect]
    constructor
    · rintro ⟨⟨hwG, hwR, hwO⟩, ⟨_, hdet⟩⟩
      have hwL : w ∈ lineVertices plan.grid v d := Finset.mem_filter.mpr ⟨hwG, hdet⟩
      exact ⟨⟨⟨hwG, hwR⟩, hdet⟩, (isOpen_iff_isOpenExceptLine hsub hcard hwL).mp hwO⟩
    · rintro ⟨⟨⟨hwG, hwR⟩, hdet⟩, hwOE⟩
      have hwL : w ∈ lineVertices plan.grid v d := Finset.mem_filter.mpr ⟨hwG, hdet⟩
      exact ⟨⟨hwG, hwR, (isOpen_iff_isOpenExceptLine hsub hcard hwL).mpr hwOE⟩, ⟨hwG, hdet⟩⟩
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw => ?_
  by_cases ho : IsOpenExceptLine v d (st.raw : Set Point) w
  · rw [ite_eq_left ho, ite_eq_left ho]
    have hwL : w ∈ lineVertices plan.grid v d := by
      simp only [lineVertices, Finset.mem_filter, Finset.mem_inter] at hw ⊢
      exact ⟨hw.1.1, hw.2⟩
    have hwO : OpenFlipWitness.IsOpen (st.raw : Set Point) w :=
      (isOpen_iff_isOpenExceptLine hsub hcard hwL).mpr ho
    have hterm1 : vertexHarmonicExcept plan st.raw horizon horizon w d = 1 := by
      refine vertexHarmonicExcept_terminal plan st.raw horizon w d fun d' hd' => ?_
      have hd'_mem := Finset.mem_of_mem_erase hd'
      obtain ⟨_, _, _, hd'_ne⟩ := shortDirection_data hd'_mem
      by_contra hge
      push Not at hge
      have h1 : 1 < (lineSupport st.raw w d').card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
      have ha_mem := Finset.mem_filter.mp ha
      have hb_mem := Finset.mem_filter.mp hb
      have ha_raw : a ∈ (st.raw : Set Point) := (Finset.mem_erase.mp ha_mem.1).2
      have hb_raw : b ∈ (st.raw : Set Point) := (Finset.mem_erase.mp hb_mem.1).2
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
      exact hwO.2 a ha_raw b hb_raw hab hdet
    rw [hterm1, hside]
    ring
  · rw [ite_eq_right ho, ite_eq_right ho, mul_zero]

/-- Nonnegativity of `medLineObservable` for the certified plan. -/
theorem medLineObservable_nonneg {n : ℕ} (hcut : cutoff0 ≤ n) (r horizon : ℕ)
    (st : State) (v d : Point) (hr : r ≤ horizon)
    (hlong : ∀ w, 0 ≤ st.longSurvival w) :
    0 ≤ medLineObservable (certifiedPlan cutoff0 eta0 n) r horizon st v d := by
  let plan := certifiedPlan cutoff0 eta0 n
  unfold medLineObservable
  have hgamma_nn : 0 ≤ medLineGamma (schedule plan) (lineVertices plan.grid v d) (decode st) r :=
    medLineGamma_nonneg (schedule plan) (lineVertices plan.grid v d) (decode st) r
      (fun j => by
        rw [NibbleMedLineGamma.schedule_certifiedPlan_eq n]
        exact certifiedSchedule_increment_nonneg_all n j)
      (fun j w => schedule_shortSurvival_nonneg plan j w)
  have hpref : 0 ≤ medLineGamma (schedule plan) (lineVertices plan.grid v d) (decode st) r /
      (plan.side : ℝ) := div_nonneg hgamma_nn (Nat.cast_nonneg _)
  refine mul_nonneg hpref (Finset.sum_nonneg fun w _ => ?_)
  split_ifs
  · unfold compensator
    refine div_nonneg ?_ (mul_nonneg (schedule_shortSurvival_nonneg plan r w) (hlong w))
    unfold vertexHarmonicExcept
    refine Finset.prod_nonneg fun d' hd' => ?_
    unfold shortLineHarmonic
    have hd'_mem : d' ∈ shortDirections cutoff0 := by
      rw [certifiedPlan_cutoff n] at hd'; exact Finset.mem_of_mem_erase hd'
    have hload0 : 0 ≤ load plan w d' r :=
      load_nonneg plan w d' r (fun j _ => certified_increment_nonneg n j)
    have hload_le : load plan w d' r ≤ load plan w d' horizon :=
      load_mono plan w d' (certified_increment_nonneg n) hr
    have hload_lt : load plan w d' horizon < 2 :=
      (certifiedPlan_load_le_gap hcut w d' hd'_mem).trans_lt
        (sub_lt_self 2 (mul_pos two_pos cShortGap_pos))
    have hu : 0 ≤ clock (load plan w d' r) := clock_nonneg _
    have huv : clock (load plan w d' r) ≤ clock (load plan w d' horizon) :=
      clock_mono hload0 hload_le hload_lt
    unfold NoThreeInLine.HarmonicLine.harmonic
    refine div_nonneg (mul_nonneg ?_ (psi_pos hu).le) (psi_pos (hu.trans huv)).le
    cases (lineSupport st.raw w d').card with
    | zero => exact mul_nonneg (add_nonneg zero_le_one (sub_nonneg.mpr huv)) (Real.exp_nonneg _)
    | succ k =>
      cases k with
      | zero => exact Real.exp_nonneg _
      | succ _ => exact le_rfl
  · exact le_rfl

end NibbleG3Observable
