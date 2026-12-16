import NibbleDlongExtraExceptions
import NibbleLongQuadraticCosts

/-! Part 2c (`DlongExtraExceptions` + `DlongFlipAndGapBounds` + `DlongVariationBounds`) of the
    unconditional `Comp.dlong` closure:
    1. Stopped Event-1 (`dlongEx1`) and long-line Event-3 (`dlongEx3Long`, without requiring
       `IsOpen` on the center `v`) exceptions and probability tails.
    2. `dlongRoundGood`, `dlongScore`, `dlongActive`, explicit constants `CM_dlong`, `CV_dlong`,
       `dlongVarPerRoundConst`, and the active one-bit Doob gap bound `dlong_active_gap_le`
       (using `NibbleDlongExceptions` + `NibbleLongQuadraticCosts.conditional_event6_le_selected`).
    3. Single-round conditional quadratic variation increment bound
       `dlong_round_variation_increment_le` following the mixed-term and prefix-uniform
       `ν = 1_P + p` argument. -/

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
open NibbleDlongExtraExceptions
open NibbleLongQuadraticCosts PrefixQuadraticCost
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleDlongJumpBounds

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

theorem dlong_expectation_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (f g : (ι → Bool) → ℝ) :
    BernoulliDoobExposure.expectation p s a (fun x => f x + g x) =
      BernoulliDoobExposure.expectation p s a f + BernoulliDoobExposure.expectation p s a g := by
  simp [BernoulliDoobExposure.expectation, mul_add, Finset.sum_add_distrib]

theorem dlong_expectation_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (c : ℝ) :
    BernoulliDoobExposure.expectation p s a (fun _ => c) = c := by
  rw [BernoulliDoobExposure.expectation, ← Finset.sum_mul, PrefixBernoulli.kernel_sum, one_mul]

theorem dlong_expectation_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (c : ℝ) (f : (ι → Bool) → ℝ) :
    BernoulliDoobExposure.expectation p s a (fun x => c * f x) =
      c * BernoulliDoobExposure.expectation p s a f := by
  simp only [BernoulliDoobExposure.expectation, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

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

section DlongFlipAndGapBounds

/-- Explicit positive cap constant for `dlongObservable` along good rounds. -/
noncomputable def dlongCapConst : ℝ := 16 * B0 + 2

theorem dlongCapConst_pos : 0 < dlongCapConst := by
  unfold dlongCapConst; linarith [B0_nonneg]

attribute [local irreducible] dlongCapConst

/-- Good round state predicate for `Comp.dlong` bit-exposure martingale at horizon `t + 1`
and target rectangle `m`. -/
def dlongRoundGood (n t m : ℕ) (v : Point) (r : ℕ) (st : State) : Prop :=
  r ≤ t ∧
  Reachable (sc₀ n) r 0 initial st ∧
  GoodPrefix (sc₀ n) (P n) r st ∧
  ((r = 0 ∧ st = initial) ∨ P n r st) ∧
  qlongFutureGood n r m m st ∧
  v ∈ activeVertices n r ∧
  v ∉ st.raw ∧
  (dlongObservable n m r st v ≤ dlongCapConst * (1 + Real.log (n : ℝ))) ∧
  (∀ q < r, dlongObservable n m q (run (sc₀ n) (decode st) q) v ≤
    dlongCapConst * (1 + Real.log (n : ℝ)))

/-- Round score function for `dlongObservable n m`. -/
noncomputable def dlongScore (n m : ℕ) (v : Point) (r : ℕ) (st : State)
    (bits : (sc₀ n).grid → Bool) : ℝ :=
  dlongObservable n m (r + 1) (transition (sc₀ n) r st bits) v

/-- Active indicator for `Comp.dlong` bit-exposure steps. -/
noncomputable def dlongActive (n t m : ℕ) (v : Point) {k : ℕ}
    (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k)
    (step : ℕ) (st : ExposureState (sc₀ n)) : Bool :=
  let r := step / k
  let rev := revealed order step
  let z := coordinate order hk step
  decide (dlongRoundGood n t m v r st.state ∧
    (∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
      ((rev.filter (fun u => st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
          u.val ∈ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2))).card : ℝ) ≤
        (n : ℝ) ^ (eta0 / 10) - 1) ∧
    (∑ u ∈ rev, if st.bits u = true then dlongEvent3LongWeight n r m st.state v u else 0) ≤
      dlongEvent3Thresh n ∧
    (z.val ∈ candidates (sc₀ n) r st.state → z.val ≠ v →
      (∑ u ∈ rev, if st.bits u = true then dlongEvent3LongWeight n r m st.state z.val u else 0) ≤
        dlongEvent3Thresh n ∧
      (∑ u ∈ rev, if st.bits u = true then
        event4Weight (sc₀ n) r st.state (aStar0 n) v ((sc₀ n).rectangle m) z.val u else 0) ≤
        event4Thresh n ∧
      (∑ u ∈ rev, if st.bits u = true then
        event5aWeight (sc₀ n) r st.state (aStar0 n) v z.val ((sc₀ n).rectangle m) u else 0) ≤
        event5aThresh n ∧
      (∑ u ∈ rev, if st.bits u = true then
        event5bWeight (sc₀ n) r st.state (aStar0 n) z.val u else 0) ≤
        event5bThresh n ∧
      GammaMinusOneTail.quadScore
        (event6Matrix (sc₀ n) r st.state (aStar0 n) v z.val ((sc₀ n).rectangle m))
        (fun u => decide (u ∈ rev ∧ st.bits u = true)) ≤ event6Thresh n))

/-- Explicit positive jump amplitude constant for `Comp.dlong`. -/
noncomputable def CM_dlong : ℝ :=
  (certifiedVertexCap * compStepRatio⁻¹) *
    (1 + 1 + (1 + ((shortDirections cutoff0).card : ℝ)) + 2 + 2 +
      2 * ((shortDirections cutoff0).card : ℝ) + 4 + 1) + 1

theorem CM_dlong_pos : 0 < CM_dlong := by
  unfold CM_dlong
  have h1 : 0 ≤ certifiedVertexCap * compStepRatio⁻¹ :=
    mul_nonneg certifiedVertexCap_nonneg (inv_nonneg.mpr compStepRatio_pos.le)
  have h2 : 0 ≤ (1 : ℝ) + 1 + (1 + ((shortDirections cutoff0).card : ℝ)) + 2 + 2 +
      2 * ((shortDirections cutoff0).card : ℝ) + 4 + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (shortDirections cutoff0).card]
  linarith [mul_nonneg h1 h2]

attribute [local irreducible] CM_dlong

noncomputable def dlongPartnerSet (n r m : ℕ) (st : State) (v : Point) : Finset Point :=
  (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter (fun w => w ≠ v ∧ aStar0 n < stepSize v w)

noncomputable def dlongInvW (n r : ℕ) (st : State) (w : Point) : ℝ :=
  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)

noncomputable def dlongB (st : State) (v w : Point) : ℝ :=
  if (witnesses st v w).card = 1 then 1 else 0

noncomputable def dlongU (n r : ℕ) (st : State) (v w : Point) (z : (sc₀ n).grid)
    (x : (sc₀ n).grid → ℝ) : ℝ :=
  ∑ u : (sc₀ n).grid,
    if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧
        det v w u.val = 0 then x u else 0

noncomputable def dlongD (st : State) (w z : Point) : ℝ :=
  if (∃ d' ∈ shortDirections cutoff0, detFromLine w d' z = 0) ∨
      (∃ u ∈ st.raw, u ≠ w ∧ u ≠ z ∧ det w z u = 0) then 1 else 0

noncomputable def dlongV (n r : ℕ) (st : State) (v w : Point) (z : (sc₀ n).grid)
    (x : (sc₀ n).grid → ℝ) : ℝ :=
  ∑ u : (sc₀ n).grid,
    if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧
        det w z.val u.val = 0 then x u else 0

theorem dlongInvW_nonneg (n r : ℕ) (st : State)
    (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w) (hlong : ∀ w, 0 ≤ st.longSurvival w) (w : Point) :
    0 ≤ dlongInvW n r st w :=
  div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))

theorem dlongB_nonneg (st : State) (v w : Point) : 0 ≤ dlongB st v w := by
  unfold dlongB; split_ifs <;> norm_num

theorem dlongD_nonneg (st : State) (w z : Point) : 0 ≤ dlongD st w z := by
  unfold dlongD; split_ifs <;> norm_num

private theorem dlongU_nonneg (n r : ℕ) (st : State) (v w : Point) (z : (sc₀ n).grid)
    {x : (sc₀ n).grid → ℝ} (hx : ∀ u, 0 ≤ x u) :
    0 ≤ dlongU n r st v w z x :=
  Finset.sum_nonneg fun u _ => by split_ifs; exact hx u; exact le_rfl

theorem dlongV_nonneg (n r : ℕ) (st : State) (v w : Point) (z : (sc₀ n).grid)
    {x : (sc₀ n).grid → ℝ} (hx : ∀ u, 0 ≤ x u) :
    0 ≤ dlongV n r st v w z x :=
  Finset.sum_nonneg fun u _ => by split_ifs; exact hx u; exact le_rfl

/-- Exact `B_z(I)` one-bit flip bound on the partner set `T` (`dlongPartnerSet`),
splitting into direct activation line, self term `w = z`, and off-line cross term. -/
theorem dlongScore_flip_le_B {n r m : ℕ} (hcut : cutoff0 ≤ n) (hr : r + 1 ≤ m)
    (st : State) (v z : (sc₀ n).grid) (y : (sc₀ n).grid → Bool)
    (hv : v.val ∉ st.raw) (hzv : z ≠ v) (hz : z.val ∈ candidates (sc₀ n) r st)
    (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w)
    (hlong : ∀ x, 0 < st.longSurvival x)
    (hR : ∀ w ∈ openInRectangle (sc₀ n) st ((sc₀ n).rectangle m),
      1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st w) :
    let xvec : (sc₀ n).grid → ℝ := fun u => PrefixBernoulli.bit (y u)
    |dlongScore n m v.val r st (Function.update y z true) -
      dlongScore n m v.val r st (Function.update y z false)| ≤
      (certifiedVertexCap * compStepRatio⁻¹) *
        ((∑ w ∈ dlongPartnerSet n r m st v.val,
            if w ≠ z.val ∧ det v.val w z.val = 0 then dlongInvW n r st w else 0) +
         (if z.val ∈ dlongPartnerSet n r m st v.val then
            dlongInvW n r st z.val * min 1 (dlongB st v.val z.val + dlongU n r st v.val z.val z xvec)
          else 0) +
         (∑ w ∈ dlongPartnerSet n r m st v.val,
            if w ≠ z.val ∧ det v.val w z.val ≠ 0 then
              dlongInvW n r st w *
                (dlongB st v.val w + dlongU n r st v.val w z xvec) *
                (dlongD st w z.val + dlongV n r st v.val w z xvec)
            else 0)) := by
  intro xvec
  let y' : (sc₀ n).grid → Bool := Function.update y v false
  have hy'v : y' v = false := Function.update_self v false y
  have hscore_eq (b : Bool) :
      dlongScore n m v.val r st (Function.update y z b) =
        dlongScore n m v.val r st (Function.update y' z b) := by
    unfold dlongScore
    apply dlongObservable_advance_congr
    intro w hw
    unfold liftBits
    split_ifs with hwg
    · have hne_v : (⟨w, hwg⟩ : (sc₀ n).grid) ≠ v := fun h => hw (congrArg Subtype.val h)
      by_cases hne_z : (⟨w, hwg⟩ : (sc₀ n).grid) = z
      · rw [hne_z, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hne_z, Function.update_of_ne hne_z]
        dsimp only [y']
        rw [Function.update_of_ne hne_v]
    · rfl
  rw [hscore_eq true, hscore_eq false]
  let sc := sc₀ n
  let plan := certifiedPlan cutoff0 eta0 n
  let out (b : Bool) := transition sc r st (Function.update y' z b)
  let T := dlongPartnerSet n r m st v.val
  let test (b : Bool) (w : Point) :=
    w ∈ activeLongNeighborhood sc (r + 1) (out b) (aStar0 n) v.val (sc.rectangle m)
  let weight (b : Bool) (w : Point) :=
    vertexHarmonic plan (out b).raw (r + 1) m w /
      (((sc.side : ℝ) * compensator sc (r + 1) (out b) w))
  have hsc : schedule plan = sc := NibbleMedLineGamma.schedule_certifiedPlan_eq n
  have hvout (b : Bool) : v.val ∉ (out b).raw := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hv h
    · have hbit := (Finset.mem_filter.mp h).2
      rw [liftBits_at sc.grid (Function.update y' z b) v,
        Function.update_of_ne hzv.symm, hy'v] at hbit
      exact Bool.false_ne_true hbit
  have hraw (b : Bool) : st.raw ⊆ (out b).raw := fun _ hw => Finset.mem_union_left _ hw
  have hsub (b : Bool) : ∀ w, test b w → w ∈ T := by
    intro w hw
    obtain ⟨hO, hwv, hstep, _⟩ := Finset.mem_filter.mp hw
    obtain ⟨hg, hrect, ho⟩ := (mem_openInRectangle _ _ _ _).mp hO
    exact Finset.mem_filter.mpr
      ⟨(mem_openInRectangle _ _ _ _).mpr ⟨hg, hrect,
        OpenFlipWitness.isOpen_of_subset (fun _ hx => hraw b hx) ho⟩, hwv, hstep⟩
  have hobs (b : Bool) : dlongScore n m v.val r st (Function.update y' z b) =
      ∑ w ∈ T, if test b w then weight b w else 0 := by
    have hN : activeLongNeighborhood sc (r + 1) (leaveOutState (out b) v.val) (aStar0 n) v.val (sc.rectangle m) =
        activeLongNeighborhood sc (r + 1) (out b) (aStar0 n) v.val (sc.rectangle m) := by
      have he : (leaveOutState (out b) v.val).raw = (out b).raw := Finset.erase_eq_of_notMem (hvout b)
      ext w
      simp only [activeLongNeighborhood, Finset.mem_filter, mem_openInRectangle, he]
      have hw : witnesses (leaveOutState (out b) v.val) v.val w = witnesses (out b) v.val w := by
        unfold witnesses; rw [he]
      rw [hw]
    unfold dlongScore dlongObservable leaveOutLongWeight
    change (∑ w ∈ activeLongNeighborhood (schedule plan) (r + 1) (leaveOutState (out b) v.val) (aStar0 n)
      v.val (sc.rectangle m), _) = _
    rw [hsc, hN, ← Finset.sum_filter]
    have he : T.filter (test b) =
        activeLongNeighborhood sc (r + 1) (out b) (aStar0 n) v.val (sc.rectangle m) := by
      ext w
      exact ⟨fun hw => (Finset.mem_filter.mp hw).2, fun hw => Finset.mem_filter.mpr ⟨hsub b w hw, hw⟩⟩
    rw [he]
    refine Finset.sum_congr rfl fun w _ => ?_
    have he' : (leaveOutState (out b) v.val).raw = (out b).raw := Finset.erase_eq_of_notMem (hvout b)
    rw [he']; rfl
  have ho_test (b : Bool) (w : Point) (hw : test b w) :
      OpenFlipWitness.IsOpen ((out b).raw : Set Point) w :=
    ((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw).1).2.2
  have hbnd (w : Point) (hw : w ∈ T) (b : Bool) :
      (if test b w then weight b w else 0) ∈ Set.Icc 0
        ((certifiedVertexCap * compStepRatio⁻¹) * dlongInvW n r st w) := by
    have hwG : w ∈ openInRectangle sc st (sc.rectangle m) := (Finset.mem_filter.mp hw).1
    have hcomp : 0 < compensator sc r st w := by
      unfold compensator
      rw [← hsc, schedule_shortSurvival_eq]
      exact mul_pos (shortWeight_pos plan r w) (hlong w)
    have hstep := compensator_step_ge_ratio hcut st (Function.update y' z b) w (hlong w).le (hR w hwG)
    have hprod : 0 < compStepRatio * compensator sc r st w := mul_pos compStepRatio_pos hcomp
    have hden : 0 ≤ (sc.side : ℝ) * compensator sc (r + 1) (out b) w :=
      mul_nonneg (Nat.cast_nonneg _) (hprod.le.trans hstep)
    have hu : 0 ≤ (certifiedVertexCap * compStepRatio⁻¹) * dlongInvW n r st w :=
      mul_nonneg (mul_nonneg certifiedVertexCap_nonneg (inv_nonneg.mpr compStepRatio_pos.le))
        (dlongInvW_nonneg n r st hshort (fun x => (hlong x).le) w)
    by_cases htest : test b w
    · have hh := certified_vertexHarmonic_bounds hcut hr (out b) w (ho_test b w htest)
      rw [ite_eq_left htest]
      refine ⟨div_nonneg (NibbleG4CertifiedRoundDrift.certifiedHarmonicLower_pos.le.trans hh.1) hden, ?_⟩
      have hq := one_div_le_one_div_of_le hprod hstep
      let a := (sc.side : ℝ)
      let c := compensator sc r st w
      let d := compensator sc (r + 1) (out b) w
      have ha : 0 ≤ a := Nat.cast_nonneg _
      have hid (p a d : ℝ) : p / (a * d) = p * a⁻¹ * (1 / d) := by ring
      calc
        weight b w ≤ certifiedVertexCap / (a * d) := div_le_div_of_nonneg_right hh.2 hden
        _ ≤ (certifiedVertexCap * compStepRatio⁻¹) * dlongInvW n r st w := by
          unfold dlongInvW
          rw [hid]
          refine (mul_le_mul_of_nonneg_left hq
            (mul_nonneg certifiedVertexCap_nonneg (inv_nonneg.mpr ha))).trans_eq ?_
          change _ = (certifiedVertexCap * compStepRatio⁻¹) * (1 / (a * c))
          ring
    · rw [ite_eq_right htest]; exact ⟨le_rfl, hu⟩
  have hx_nn : ∀ u, 0 ≤ xvec u := fun u => by
    dsimp only [xvec, PrefixBernoulli.bit]; split_ifs <;> norm_num
  have hwit_imp (w : Point) (_hwT : w ∈ T)
      (hcard : (witnesses (out false) v.val w).card = 1)
      (ho0 : OpenFlipWitness.IsOpen ((out false).raw : Set Point) w) :
      1 ≤ dlongB st v.val w + dlongU n r st v.val w z xvec := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (witnesses (out false) v.val w).card)
    obtain ⟨haraw, hav, hdet⟩ := Finset.mem_filter.mp ha
    have haw : a ≠ w := fun h => ho0.1 (h ▸ haraw)
    rcases Finset.mem_union.mp haraw with ha_st | ha_dr
    · have hsub_w : witnesses st v.val w ⊆ witnesses (out false) v.val w := by
        intro u hu
        obtain ⟨hu1, hu2, hu3⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hu1, hu2, hu3⟩
      have hle1 : (witnesses st v.val w).card ≤ 1 :=
        (Finset.card_le_card hsub_w).trans_eq hcard
      have hge1 : 1 ≤ (witnesses st v.val w).card :=
        Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha_st, hav, hdet⟩⟩
      have hB1 : dlongB st v.val w = 1 := ite_eq_left (by omega)
      rw [hB1]
      exact le_add_of_nonneg_right (dlongU_nonneg n r st v.val w z hx_nn)
    · obtain ⟨haC, haB⟩ := Finset.mem_filter.mp ha_dr
      have haG : a ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp haC).1
      let ua : sc.grid := ⟨a, haG⟩
      rw [liftBits_at sc.grid (Function.update y' z false) ua] at haB
      have huaz : ua ≠ z := by
        intro heq; rw [heq, Function.update_self] at haB; exact Bool.false_ne_true haB
      rw [Function.update_of_ne huaz] at haB
      have huav : ua ≠ v := fun heq => hav (congrArg Subtype.val heq)
      dsimp only [y'] at haB
      rw [Function.update_of_ne huav] at haB
      have h1 : (if ua.val ∈ candidates sc r st ∧ ua.val ≠ v.val ∧ ua.val ≠ w ∧ ua ≠ z ∧
          det v.val w ua.val = 0 then xvec ua else 0) = 1 := by
        rw [ite_eq_left ⟨haC, hav, haw, huaz, hdet⟩]
        simp [xvec, haB, PrefixBernoulli.bit]
      have hU1 : 1 ≤ dlongU n r st v.val w z xvec := by
        unfold dlongU
        exact h1.symm.le.trans (Finset.single_le_sum
          (f := fun u : sc.grid => if u.val ∈ candidates sc r st ∧ u.val ≠ v.val ∧
            u.val ≠ w ∧ u ≠ z ∧ det v.val w u.val = 0 then xvec u else 0)
          (fun u _ => by split_ifs; exact hx_nn u; exact le_rfl) (Finset.mem_univ ua))
      exact le_add_of_nonneg_of_le (dlongB_nonneg st v.val w) hU1
  have hva_imp (w : Point) (hwz : w ≠ z.val)
      (hva : vertexAffected n r st y' z w) :
      1 ≤ dlongD st w z.val + dlongV n r st v.val w z xvec := by
    rcases hva with rfl | hshort_d | hold_u | hfresh_u
    · exact absurd rfl hwz
    · have hD1 : dlongD st w z.val = 1 := ite_eq_left (Or.inl hshort_d)
      rw [hD1]; exact le_add_of_nonneg_right (dlongV_nonneg n r st v.val w z hx_nn)
    · have hD1 : dlongD st w z.val = 1 := ite_eq_left (Or.inr hold_u)
      rw [hD1]; exact le_add_of_nonneg_right (dlongV_nonneg n r st v.val w z hx_nn)
    · obtain ⟨u, hyu, huC, huw, huz, hdet⟩ := hfresh_u
      have huv : u ≠ v := by
        intro heq; rw [heq, hy'v] at hyu; exact Bool.false_ne_true hyu
      have hyu' : y u = true := by dsimp only [y'] at hyu; rwa [Function.update_of_ne huv] at hyu
      have h1 : (if u.val ∈ candidates sc r st ∧ u.val ≠ v.val ∧ u.val ≠ w ∧ u ≠ z ∧
          det w z.val u.val = 0 then xvec u else 0) = 1 := by
        rw [ite_eq_left ⟨huC, fun h => huv (Subtype.ext h), huw, huz, hdet⟩]
        simp [xvec, hyu', PrefixBernoulli.bit]
      have hV1 : 1 ≤ dlongV n r st v.val w z xvec := by
        unfold dlongV
        exact h1.symm.le.trans (Finset.single_le_sum
          (f := fun u' : sc.grid => if u'.val ∈ candidates sc r st ∧ u'.val ≠ v.val ∧
            u'.val ≠ w ∧ u' ≠ z ∧ det w z.val u'.val = 0 then xvec u' else 0)
          (fun u' _ => by split_ifs; exact hx_nn u'; exact le_rfl) (Finset.mem_univ u))
      linarith [dlongD_nonneg st w z.val]
  rw [hobs true, hobs false, ← Finset.sum_sub_distrib]
  have hsum_abs := Finset.abs_sum_le_sum_abs
    (fun w => (if test true w then weight true w else 0) - (if test false w then weight false w else 0)) T
  have hterm_le : ∀ w ∈ T,
      |(if test true w then weight true w else 0) - (if test false w then weight false w else 0)| ≤
      (certifiedVertexCap * compStepRatio⁻¹) *
        ((if w ≠ z.val ∧ det v.val w z.val = 0 then dlongInvW n r st w else 0) +
         (if w = z.val then
            dlongInvW n r st w * min 1 (dlongB st v.val w + dlongU n r st v.val w z xvec)
          else 0) +
         (if w ≠ z.val ∧ det v.val w z.val ≠ 0 then
            dlongInvW n r st w *
              (dlongB st v.val w + dlongU n r st v.val w z xvec) *
              (dlongD st w z.val + dlongV n r st v.val w z xvec)
          else 0)) := by
    intro w hwT
    have hcoeff_nn : 0 ≤ certifiedVertexCap * compStepRatio⁻¹ :=
      mul_nonneg certifiedVertexCap_nonneg (inv_nonneg.mpr compStepRatio_pos.le)
    have hinv_nn := dlongInvW_nonneg n r st hshort (fun x => (hlong x).le) w
    have h1 := hbnd w hwT true
    have h0 := hbnd w hwT false
    have hdiff_le : |(if test true w then weight true w else 0) -
        (if test false w then weight false w else 0)| ≤
        (certifiedVertexCap * compStepRatio⁻¹) * dlongInvW n r st w :=
      abs_le.mpr ⟨by linarith only [h1.1, h0.2], by linarith only [h1.2, h0.1]⟩
    by_cases hwz : w = z.val
    · subst hwz
      have hnt1 : ¬ test true z.val := by
        intro ht1
        have ho1 := ho_test true z.val ht1
        have hz_raw : z.val ∈ (out true).raw := by
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, ?_⟩)
          rw [liftBits_at sc.grid (Function.update y' z true) z, Function.update_self]
        exact ho1.1 hz_raw
      simp only [ne_eq, not_true_eq_false, false_and, ite_false, zero_add, ite_true, add_zero]
      by_cases ht0 : test false z.val
      · have hcard0 := (Finset.mem_filter.mp ht0).2.2.2
        have hge1 := hwit_imp z.val hwT hcard0 (ho_test false z.val ht0)
        rw [min_eq_left hge1, mul_one]
        exact hdiff_le
      · rw [ite_eq_right hnt1, ite_eq_right ht0, sub_self, abs_zero]
        exact mul_nonneg hcoeff_nn (mul_nonneg hinv_nn (le_min zero_le_one
          (add_nonneg (dlongB_nonneg st v.val z.val)
            (dlongU_nonneg n r st v.val z.val z hx_nn))))
    · by_cases hdet : det v.val w z.val = 0
      · rw [show (if w ≠ z.val ∧ det v.val w z.val = 0 then dlongInvW n r st w else 0) =
              dlongInvW n r st w from ite_eq_left ⟨hwz, hdet⟩,
            show (if w = z.val then dlongInvW n r st w *
              min 1 (dlongB st v.val w + dlongU n r st v.val w z xvec) else 0) = 0 from ite_eq_right hwz,
            show (if w ≠ z.val ∧ det v.val w z.val ≠ 0 then
              dlongInvW n r st w * (dlongB st v.val w + dlongU n r st v.val w z xvec) *
              (dlongD st w z.val + dlongV n r st v.val w z xvec) else 0) = 0 from
              ite_eq_right (fun h => h.2 hdet), add_zero, add_zero]
        exact hdiff_le
      · rw [show (if w ≠ z.val ∧ det v.val w z.val = 0 then dlongInvW n r st w else 0) = 0 from
              ite_eq_right (fun h => hdet h.2),
            show (if w = z.val then dlongInvW n r st w *
              min 1 (dlongB st v.val w + dlongU n r st v.val w z xvec) else 0) = 0 from ite_eq_right hwz,
            show (if w ≠ z.val ∧ det v.val w z.val ≠ 0 then
              dlongInvW n r st w * (dlongB st v.val w + dlongU n r st v.val w z xvec) *
              (dlongD st w z.val + dlongV n r st v.val w z xvec) else 0) =
              dlongInvW n r st w * (dlongB st v.val w + dlongU n r st v.val w z xvec) *
              (dlongD st w z.val + dlongV n r st v.val w z xvec) from ite_eq_left ⟨hwz, hdet⟩,
            zero_add, zero_add]
        have hsurv : compensator sc (r + 1) (out true) w = compensator sc (r + 1) (out false) w := rfl
        have hraw_eq : (out true).raw = insert z.val (out false).raw := by
          ext u
          simp only [out, transition, advance, Finset.mem_union, Finset.mem_insert, drawn, Finset.mem_filter]
          by_cases huz : u = z.val
          · subst huz; simp only [true_or, iff_true]; right
            exact ⟨hz, by rw [liftBits_at sc.grid (Function.update y' z true) z, Function.update_self]⟩
          · constructor
            · rintro (h | ⟨huC, huB⟩)
              · exact Or.inr (Or.inl h)
              · right; right; refine ⟨huC, ?_⟩
                have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
                rw [liftBits, dite_eq_left huG] at huB ⊢
                have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
                rwa [Function.update_of_ne hne] at huB ⊢
            · rintro (h | h | ⟨huC, huB⟩)
              · exact absurd h huz
              · exact Or.inl h
              · right; refine ⟨huC, ?_⟩
                have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
                rw [liftBits, dite_eq_left huG] at huB ⊢
                have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
                rwa [Function.update_of_ne hne] at huB ⊢
        have hwit_eq : witnesses (out true) v.val w = witnesses (out false) v.val w := by
          ext u
          simp only [witnesses, Finset.mem_filter, hraw_eq, Finset.mem_insert]
          constructor
          · rintro ⟨hu | hu, huv, hd⟩
            · exact absurd (hu ▸ hd) hdet
            · exact ⟨hu, huv, hd⟩
          · rintro ⟨hu, huv, hd⟩; exact ⟨Or.inr hu, huv, hd⟩
        have hprod_nn : 0 ≤ (dlongB st v.val w + dlongU n r st v.val w z xvec) *
            (dlongD st w z.val + dlongV n r st v.val w z xvec) :=
          mul_nonneg (add_nonneg (dlongB_nonneg st v.val w) (dlongU_nonneg n r st v.val w z hx_nn))
            (add_nonneg (dlongD_nonneg st w z.val) (dlongV_nonneg n r st v.val w z hx_nn))
        by_cases ht0 : test false w
        · by_cases hva : vertexAffected n r st y' z w
          · have hge1 := hwit_imp w hwT (Finset.mem_filter.mp ht0).2.2.2 (ho_test false w ht0)
            have hge2 := hva_imp w hwz hva
            have h1le : (1 : ℝ) ≤ (dlongB st v.val w + dlongU n r st v.val w z xvec) *
                (dlongD st w z.val + dlongV n r st v.val w z xvec) := by nlinarith
            calc
              _ ≤ (certifiedVertexCap * compStepRatio⁻¹) * (dlongInvW n r st w * 1) := by
                rw [mul_one]; exact hdiff_le
              _ ≤ _ := by
                rw [mul_assoc (dlongInvW n r st w)]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1le hinv_nn) hcoeff_nn
          · have hpres : OpenFlipWitness.IsOpen ((out true).raw : Set Point) w ∧
                vertexHarmonic plan (out true).raw (r + 1) m w =
                  vertexHarmonic plan (out false).raw (r + 1) m w := by
              have ho0 := ho_test false w ht0
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · rw [Finset.mem_coe, hraw_eq, Finset.mem_insert]
                rintro (h | h); · exact hwz h
                · exact ho0.1 h
              · intro a ha b hb hab hda
                rw [Finset.mem_coe, hraw_eq, Finset.mem_insert] at ha hb
                have hno_hit : ∀ u ∈ (out false).raw, u ≠ z.val → det w z.val u ≠ 0 := by
                  intro u hu huz hdu
                  have huw : u ≠ w := fun h => ho0.1 (h ▸ hu)
                  apply hva; right; right
                  rcases Finset.mem_union.mp hu with hu_st | hu_dr
                  · exact Or.inl ⟨u, hu_st, huw, huz, hdu⟩
                  · right
                    obtain ⟨huC, huB⟩ := Finset.mem_filter.mp hu_dr
                    have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
                    rw [liftBits, dite_eq_left huG] at huB
                    have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
                    rw [Function.update_of_ne hne] at huB
                    exact ⟨⟨u, huG⟩, huB, huC, huw, hne, hdu⟩
                rcases ha with rfl | ha0 <;> rcases hb with rfl | hb0
                · exact absurd rfl hab
                · exact absurd hda (hno_hit b hb0 hab.symm)
                · exact absurd (det_cyclic_zero hda).2.2.1 (hno_hit a ha0 hab)
                · exact ho0.2 a ha0 b hb0 hab hda
              · unfold vertexHarmonic phiProduct
                rw [dlongJump_plan_cutoff n]
                refine Finset.prod_congr rfl fun d' hd' => ?_
                have hls : lineSupport (out true).raw w d' = lineSupport (out false).raw w d' := by
                  ext u
                  simp only [lineSupport, lineVertices, Finset.mem_filter, Finset.mem_erase,
                    hraw_eq, Finset.mem_insert]
                  constructor
                  · rintro ⟨⟨huw, hu1⟩, hud'⟩
                    rcases hu1 with rfl | hu0
                    · exact absurd (Or.inr (Or.inl ⟨d', hd', hud'⟩)) hva
                    · exact ⟨⟨huw, hu0⟩, hud'⟩
                  · rintro ⟨⟨huw, hu0⟩, hud'⟩; exact ⟨⟨huw, Or.inr hu0⟩, hud'⟩
                dsimp only; rw [hls]
            have ht1 : test true w := by
              obtain ⟨h0m, hwv, hst, hc⟩ := Finset.mem_filter.mp ht0
              obtain ⟨hg, hr', _⟩ := (mem_openInRectangle _ _ _ _).mp h0m
              exact Finset.mem_filter.mpr ⟨(mem_openInRectangle _ _ _ _).mpr ⟨hg, hr', hpres.1⟩,
                hwv, hst, hwit_eq.symm ▸ hc⟩
            rw [ite_eq_left ht1, ite_eq_left ht0]
            have hweq : weight true w = weight false w := by
              unfold weight; rw [hpres.2, hsurv]
            rw [hweq, sub_self, abs_zero]
            exact mul_nonneg hcoeff_nn (by rw [mul_assoc]; exact mul_nonneg hinv_nn hprod_nn)
        · have hnt1 : ¬ test true w := by
            intro ht1
            apply ht0
            obtain ⟨h0m, hwv, hst, hc⟩ := Finset.mem_filter.mp ht1
            obtain ⟨hg, hr', ho1⟩ := (mem_openInRectangle _ _ _ _).mp h0m
            have ho0 := OpenFlipWitness.isOpen_of_subset
              (show ((out false).raw : Set Point) ⊆ (out true).raw from
                fun u hu => hraw_eq ▸ Finset.mem_insert_of_mem hu) ho1
            exact Finset.mem_filter.mpr ⟨(mem_openInRectangle _ _ _ _).mpr ⟨hg, hr', ho0⟩,
              hwv, hst, hwit_eq ▸ hc⟩
          rw [ite_eq_right hnt1, ite_eq_right ht0, sub_self, abs_zero]
          exact mul_nonneg hcoeff_nn (by rw [mul_assoc]; exact mul_nonneg hinv_nn hprod_nn)
  refine hsum_abs.trans ((Finset.sum_le_sum hterm_le).trans_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_add_distrib]
  congr 1; congr 1
  by_cases hzT : z.val ∈ T
  · rw [ite_eq_left hzT, Finset.sum_eq_single z.val]
    · rw [ite_eq_left rfl]
    · intro w _ hwz; exact ite_eq_right hwz
    · intro hnot; exact absurd hzT hnot
  · rw [ite_eq_right hzT]
    exact Finset.sum_eq_zero fun w hw => ite_eq_right (fun heq : w = z.val => hzT (heq ▸ hw))

/-- Helper 2.1: Deterministic `b_w * d_wz` bound. -/
private theorem dlong_gap_S_bd_le {n r m : ℕ} {st : State} {v : Point} {z : (sc₀ n).grid}
    (hn1 : 1 ≤ n) (hrm : r ≤ m) (hvG : v ∈ RawNibbleTarget.grid n) (hzG : z.val ∈ RawNibbleTarget.grid n)
    (hz_ne_v : z.val ≠ v) (hraw_sub : st.raw ⊆ (sc₀ n).grid)
    (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w) (hlong : ∀ w, 0 ≤ st.longSurvival w)
    (hP0 : (r = 0 ∧ st = initial) ∨ P n r st)
    (hinv_le : ∀ w ∈ openInRectangle (sc₀ n) st ((sc₀ n).rectangle m),
      dlongInvW n r st w ≤ (n : ℝ) ^ (-(9 * eta0 / 10))) :
    (∑ w ∈ dlongPartnerSet n r m st v,
      if w ≠ z.val ∧ det v w z.val ≠ 0 then
        dlongInvW n r st w * dlongB st v w * dlongD st w z.val else 0) ≤
      (1 + ((shortDirections cutoff0).card : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hPwr_nn : 0 ≤ (n : ℝ) ^ (-(eta0 / 8)) := Real.rpow_nonneg hn_pos.le _
  have hgrid := sc₀_grid_eq n
  rcases hP0 with ⟨rfl, rfl⟩ | hP
  · have hzero : (∑ w ∈ dlongPartnerSet n 0 m initial v,
        if w ≠ z.val ∧ det v w z.val ≠ 0 then
          dlongInvW n 0 initial w * dlongB initial v w * dlongD initial w z.val else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      split_ifs
      · have hb0 : dlongB initial v w = 0 := by unfold dlongB witnesses initial; simp
        rw [hb0, mul_zero, zero_mul]
      · rfl
    rw [hzero]
    exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (shortDirections cutoff0).card]) hPwr_nn
  · let T := dlongPartnerSet n r m st v
    have hsplit : (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
          dlongInvW n r st w * dlongB st v w * dlongD st w z.val else 0) ≤
        (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ (witnesses st v w).card = 1 ∧
            ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then
          dlongInvW n r st w else 0) +
        (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ (witnesses st v w).card = 1 ∧
            (¬ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0) ∧
            ∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then
          dlongInvW n r st w else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      have hinv_nn := dlongInvW_nonneg n r st hshort hlong w
      by_cases h1 : w ≠ z.val ∧ det v w z.val ≠ 0
      · rw [ite_eq_left h1]
        by_cases hb : (witnesses st v w).card = 1
        · have hB1 : dlongB st v w = 1 := ite_eq_left hb
          rw [hB1, mul_one]
          unfold dlongD
          by_cases hs : ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
          · rw [ite_eq_left (Or.inl hs), mul_one, ite_eq_left ⟨h1.1, h1.2, hb, hs⟩,
              ite_eq_right (fun h => h.2.2.2.1 hs), add_zero]
          · by_cases ho : ∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
            · rw [ite_eq_left (Or.inr ho), mul_one, ite_eq_right (fun h => hs h.2.2.2),
                ite_eq_left ⟨h1.1, h1.2, hb, hs, ho⟩, zero_add]
            · rw [ite_eq_right (not_or.mpr ⟨hs, ho⟩), mul_zero,
                ite_eq_right (fun h => hs h.2.2.2), ite_eq_right (fun h => ho h.2.2.2.2), add_zero]
        · have hB0 : dlongB st v w = 0 := ite_eq_right hb
          rw [hB0, mul_zero, zero_mul, ite_eq_right (fun h => hb h.2.2.1),
            ite_eq_right (fun h => hb h.2.2.1), add_zero]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩),
          ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), add_zero]
    -- Short-direction part: for each d', at most n^(eta0/10) active vertices by Cq
    have hshort_part : (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ (witnesses st v w).card = 1 ∧
          ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then
        dlongInvW n r st w else 0) ≤
        ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (-(eta0 / 8)) := by
      have hpt : ∀ w ∈ T,
          (if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ (witnesses st v w).card = 1 ∧
              ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then
            dlongInvW n r st w else 0) ≤
          ∑ d' ∈ shortDirections cutoff0,
            if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ (witnesses st v w).card = 1 ∧
                detFromLine w d' z.val = 0 then dlongInvW n r st w else 0 := by
        intro w _
        have hinv_nn := dlongInvW_nonneg n r st hshort hlong w
        by_cases h : w ≠ z.val ∧ det v w z.val ≠ 0 ∧ (witnesses st v w).card = 1 ∧
            ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
        · rw [ite_eq_left h]
          obtain ⟨h1, h2, h3, d', hd', h4⟩ := h
          exact (ite_eq_left ⟨h1, h2, h3, h4⟩).symm.le.trans
            (Finset.single_le_sum
              (f := fun d' => if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ (witnesses st v w).card = 1 ∧
                detFromLine w d' z.val = 0 then dlongInvW n r st w else 0)
              (fun _ _ => by split_ifs; exact hinv_nn; exact le_rfl) hd')
        · rw [ite_eq_right h]
          exact Finset.sum_nonneg fun _ _ => by split_ifs; exact hinv_nn; exact le_rfl
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_comm]
      have hper_d : ∀ d' ∈ shortDirections cutoff0,
          (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ (witnesses st v w).card = 1 ∧
              detFromLine w d' z.val = 0 then dlongInvW n r st w else 0) ≤
            (n : ℝ) ^ (-(eta0 / 8)) := by
        intro d' hd'
        let S := T.filter (fun w => w ≠ z.val ∧ det v w z.val ≠ 0 ∧
          (witnesses st v w).card = 1 ∧ detFromLine w d' z.val = 0)
        rw [← Finset.sum_filter]
        change (∑ w ∈ S, dlongInvW n r st w) ≤ _
        rcases S.eq_empty_or_nonempty with hemp | ⟨w0, hw0⟩
        · rw [hemp, Finset.sum_empty]; exact hPwr_nn
        · obtain ⟨hw0T, hw0z, hw0det, _, hw0d⟩ := Finset.mem_filter.mp hw0
          have hw0G : w0 ∈ (sc₀ n).grid := ((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw0T).1).1
          have hvu : det z.val w0 v ≠ 0 := fun h => hw0det (det_cyclic_zero h).2.2.2.2
          have hd_ne := (shortDirection_data hd').2.2.2
          have hS_sub : S ⊆ (activeLongNeighborhood (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m)).filter
              (fun w => det z.val w0 w = 0) := by
            intro w hw
            obtain ⟨hwT, _, _, hcard, hwd⟩ := Finset.mem_filter.mp hw
            obtain ⟨hwO, hwv, hstep⟩ := Finset.mem_filter.mp hwT
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwO, hwv, hstep, hcard⟩, ?_⟩
            exact (det_eq_zero_iff_detFromLine_eq_zero hd_ne hw0z
              (detFromLine_symm_zero.mp hw0d) w).mpr (detFromLine_symm_zero.mp hwd)
          have hcard_S : (S.card : ℝ) ≤ (n : ℝ) ^ (eta0 / 10) :=
            (show (S.card : ℝ) ≤ _ by exact_mod_cast Finset.card_le_card hS_sub).trans
              (dlong_old_line_card_le_of_Cq n r m st v z.val w0 (hgrid.symm ▸ hvG) z.2 hw0G
                hvu hraw_sub (P_cq hP))
          calc
            _ ≤ ∑ _w ∈ S, (n : ℝ) ^ (-(9 * eta0 / 10)) := Finset.sum_le_sum fun w hw =>
                hinv_le w (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
            _ = (S.card : ℝ) * (n : ℝ) ^ (-(9 * eta0 / 10)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) ^ (eta0 / 10) * (n : ℝ) ^ (-(9 * eta0 / 10)) :=
                mul_le_mul_of_nonneg_right hcard_S (Real.rpow_nonneg hn_pos.le _)
            _ ≤ (n : ℝ) ^ (-(eta0 / 8)) := by
                rw [← Real.rpow_add hn_pos]
                exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
      calc
        _ ≤ ∑ _d' ∈ shortDirections cutoff0, (n : ℝ) ^ (-(eta0 / 8)) := Finset.sum_le_sum hper_d
        _ = ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (-(eta0 / 8)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    -- Old off-axis active part: `dlong_old_offAxis_weight_le`
    have hold_part : (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ (witnesses st v w).card = 1 ∧
          (¬ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0) ∧
          ∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then
        dlongInvW n r st w else 0) ≤ (n : ℝ) ^ (-(eta0 / 8)) := by
      let S := T.filter (fun w => w ≠ z.val ∧ det v w z.val ≠ 0 ∧ (witnesses st v w).card = 1 ∧
        (¬ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0) ∧
        ∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0)
      rw [← Finset.sum_filter]
      change (∑ w ∈ S, dlongInvW n r st w) ≤ _
      have hS_sub : S ⊆ ((activeLongNeighborhood (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m)) ∩
          activeLongNeighborhood (sc₀ n) r st cutoff0 z.val ((sc₀ n).rectangle m)).filter
            (fun w => det v z.val w ≠ 0) := by
        intro w hw
        obtain ⟨hwT, hwz, hdet, hcardv, hns, u, huR, huw, huz, hdu⟩ := Finset.mem_filter.mp hw
        obtain ⟨hwO, hwv, hstepv⟩ := Finset.mem_filter.mp hwT
        have hstepz : cutoff0 < stepSize z.val w := by
          by_contra hle; push Not at hle
          exact hns (exists_shortDir_of_stepSize_le_cutoff0 hwz hle)
        have ho_w := ((mem_openInRectangle _ _ _ _).mp hwO).2.2
        have hcardz : (witnesses st z.val w).card = 1 := by
          have hu_mem : u ∈ witnesses st z.val w :=
            Finset.mem_filter.mpr ⟨huR, huz, (det_cyclic_zero hdu).2.2.2.1⟩
          have hge1 : 1 ≤ (witnesses st z.val w).card := Finset.one_le_card.mpr ⟨u, hu_mem⟩
          have hle1 : (witnesses st z.val w).card ≤ 1 := by
            by_contra! hgt
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
            obtain ⟨haR, _, had⟩ := Finset.mem_filter.mp ha
            obtain ⟨hbR, _, hbd⟩ := Finset.mem_filter.mp hb
            have h1 := (det_cyclic_zero had).2.2.2.1
            have h2 := (det_cyclic_zero hbd).2.2.2.1
            have hdet_ab : det w a b = 0 :=
              (det_collinear_trans hwz (by intro h; exact ho_w.1 (h ▸ haR))
                (det_self_left w z.val) h1).2 h2
            exact ho_w.2 a haR b hbR hab hdet_ab
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨hwO, hwv, hstepv, hcardv⟩,
           Finset.mem_filter.mpr ⟨hwO, hwz, hstepz, hcardz⟩⟩,
          fun h => hdet (det_cyclic_zero h).2.2.1⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hS_sub
        (fun w _ _ => dlongInvW_nonneg n r st hshort hlong w)
      exact (h1.trans (dlong_old_offAxis_weight_le n r m st v z.val hn1 hrm hvG hzG hz_ne_v.symm hP)).trans
        (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0]))
    linarith [hsplit, hshort_part, hold_part]

/-- Helper 2.2: `U_w * d_wz^short` bound using Event 1 on `rev` + `G1a` on unrevealed bits. -/
private theorem dlong_gap_S_Ud_short_le {n r m : ℕ} {st : State} {v : Point} {z : (sc₀ n).grid}
    {rev : Finset (sc₀ n).grid} {bits : (sc₀ n).grid → Bool}
    (hn1 : 1 ≤ n) (hvG : v ∈ RawNibbleTarget.grid n)
    (hinc : 0 ≤ (sc₀ n).increment r) (hinc_le : (sc₀ n).increment r ≤ (n : ℝ) ^ (-(eta0 / 5)))
    (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w) (hlong : ∀ w, 0 ≤ st.longSurvival w)
    (hinv_le : ∀ w ∈ openInRectangle (sc₀ n) st ((sc₀ n).rectangle m),
      dlongInvW n r st w ≤ (n : ℝ) ^ (-(9 * eta0 / 10)))
    (hG1_hit : ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
      hittingWeight (sc₀ n) r st
        (hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)) ≤
        (n : ℝ) ^ (eta0 / 20))
    (hrev_e1 : ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
      ((rev.filter (fun u => bits u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
          u.val ∈ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2))).card : ℝ) ≤
        (n : ℝ) ^ (eta0 / 10) - 1) :
    BernoulliDoobExposure.expectation (roundProbs (sc₀ n) r st) rev bits
      (fun x => ∑ w ∈ dlongPartnerSet n r m st v,
        if w ≠ z.val ∧ det v w z.val ≠ 0 ∧
            ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then
          dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u))
        else 0) ≤
      2 * ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (-(eta0 / 8)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hPwr_nn : 0 ≤ (n : ℝ) ^ (-(eta0 / 8)) := Real.rpow_nonneg hn_pos.le _
  have hgrid := sc₀_grid_eq n
  set p := roundProbs (sc₀ n) r st
  have hp0 : ∀ u, 0 ≤ p u := roundProbs_nonneg (sc₀ n) r st hinc hshort hlong
  have hp1 : ∀ u, p u ≤ 1 := roundProbs_le_one (sc₀ n) r st
  let P_rev : Finset (sc₀ n).grid := rev.filter (fun u => bits u = true)
  let T := dlongPartnerSet n r m st v
  -- Split by `d' ∈ shortDirections cutoff0`
  have hpt : ∀ x : (sc₀ n).grid → Bool,
      (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧
          ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then
        dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) else 0) ≤
      ∑ d' ∈ shortDirections cutoff0,
        ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ detFromLine w d' z.val = 0 then
          dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) else 0 := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    have hnn : 0 ≤ dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) :=
      mul_nonneg (dlongInvW_nonneg n r st hshort hlong w)
        (dlongU_nonneg n r st v w z (fun u => by cases x u <;> simp [PrefixBernoulli.bit]))
    by_cases h : w ≠ z.val ∧ det v w z.val ≠ 0 ∧
        ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
    · rw [ite_eq_left h]
      obtain ⟨h1, h2, d', hd', h3⟩ := h
      exact (ite_eq_left ⟨h1, h2, h3⟩).symm.le.trans
        (Finset.single_le_sum
          (f := fun d' => if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ detFromLine w d' z.val = 0 then
            dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) else 0)
          (fun _ _ => by split_ifs; exact hnn; exact le_rfl) hd')
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun _ _ => by split_ifs; exact hnn; exact le_rfl
  have hexp_le : BernoulliDoobExposure.expectation p rev bits
        (fun x => ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧
            ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then
          dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) else 0) ≤
      ∑ d' ∈ shortDirections cutoff0,
        BernoulliDoobExposure.expectation p rev bits
          (fun x => ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ detFromLine w d' z.val = 0 then
            dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) else 0) := by
    have h1 : BernoulliDoobExposure.expectation p rev bits
          (fun x => ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧
              ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then
            dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) else 0) ≤
        BernoulliDoobExposure.expectation p rev bits
          (fun x => ∑ d' ∈ shortDirections cutoff0,
            ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ detFromLine w d' z.val = 0 then
              dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) else 0) := by
      unfold BernoulliDoobExposure.expectation
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hpt x) (PrefixBernoulli.kernel_nonneg p rev bits x hp0 hp1)
    refine h1.trans_eq ?_
    unfold BernoulliDoobExposure.expectation
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine hexp_le.trans ?_
  have hper_d : ∀ d' ∈ shortDirections cutoff0,
      BernoulliDoobExposure.expectation p rev bits
        (fun x => ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ detFromLine w d' z.val = 0 then
          dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) else 0) ≤
      2 * (n : ℝ) ^ (-(eta0 / 8)) := by
    intro d' hd'
    let S := T.filter (fun w => w ≠ z.val ∧ det v w z.val ≠ 0 ∧ detFromLine w d' z.val = 0)
    rcases S.eq_empty_or_nonempty with hemp | ⟨w0, hw0⟩
    · have hzero : (fun x : (sc₀ n).grid → Bool => ∑ w ∈ T,
          if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ detFromLine w d' z.val = 0 then
            dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) else 0) =
          fun _ => 0 := by
        funext x
        rw [← Finset.sum_filter]; change ∑ w ∈ S, _ = 0; rw [hemp, Finset.sum_empty]
      rw [hzero, dlong_expectation_const p rev bits 0]
      exact mul_nonneg zero_le_two hPwr_nn
    · obtain ⟨hw0T, hw0z, hw0det, hw0d⟩ := Finset.mem_filter.mp hw0
      have hw0G : w0 ∈ (sc₀ n).grid := ((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw0T).1).1
      have hvu : det z.val w0 v ≠ 0 := fun h => hw0det (det_cyclic_zero h).2.2.2.2
      have hd_ne := (shortDirection_data hd').2.2.2
      let j : Point × Point × Point := (v, z.val, w0)
      have hj_mem : j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_inter.mpr ⟨hgrid.symm ▸ hvG, hgrid.symm ▸ hvG⟩,
           Finset.mem_product.mpr ⟨z.2, hw0G⟩⟩, ?_⟩
        unfold codedTrace
        rw [ite_eq_right hw0z.symm]
        exact fun h => hvu (Finset.mem_filter.mp h).2
      let H := hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)
      let c : (sc₀ n).grid → ℝ := fun u =>
        if u.val ∈ candidates (sc₀ n) r st ∧ u.val ∈ H then (n : ℝ) ^ (-(9 * eta0 / 10)) else 0
      have hc_nn : ∀ u, 0 ≤ c u := fun u => by
        dsimp only [c]; split_ifs; exact Real.rpow_nonneg hn_pos.le _; exact le_rfl
      -- Each `u` matches at most one `w ∈ S`!
      have hpt_u : ∀ x : (sc₀ n).grid → Bool,
          (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ detFromLine w d' z.val = 0 then
            dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) else 0) ≤
          ∑ u : (sc₀ n).grid, c u * PrefixBernoulli.bit (x u) := by
        intro x
        rw [← Finset.sum_filter]
        change (∑ w ∈ S, dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u))) ≤ _
        have hswap : (∑ w ∈ S, dlongInvW n r st w * dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u))) =
            ∑ u : (sc₀ n).grid,
              (∑ w ∈ S, if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧
                  det v w u.val = 0 then dlongInvW n r st w else 0) * PrefixBernoulli.bit (x u) := by
          trans ∑ w ∈ S, ∑ u : (sc₀ n).grid,
              (if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧
                  det v w u.val = 0 then dlongInvW n r st w else 0) * PrefixBernoulli.bit (x u)
          · refine Finset.sum_congr rfl fun w _ => ?_
            unfold dlongU; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            split_ifs <;> ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
        rw [hswap]
        refine Finset.sum_le_sum fun u _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (by cases x u <;> simp [PrefixBernoulli.bit])
        by_cases hex : ∃ w ∈ S, u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧
            u ≠ z ∧ det v w u.val = 0
        · obtain ⟨w1, hw1S, huC, huv, huw1, huz, hdet1⟩ := hex
          have hw1_trace : w1 ∈ codedTrace (sc₀ n).grid z.val w0 := by
            unfold codedTrace; rw [ite_eq_right hw0z.symm]
            obtain ⟨hw1T, _, _, hw1d⟩ := Finset.mem_filter.mp hw1S
            refine Finset.mem_filter.mpr ⟨((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw1T).1).1, ?_⟩
            exact (det_eq_zero_iff_detFromLine_eq_zero hd_ne hw0z
              (detFromLine_symm_zero.mp hw0d) w1).mpr (detFromLine_symm_zero.mp hw1d)
          have huH : u.val ∈ H := Finset.mem_filter.mpr
            ⟨u.2, huv, w1, hw1_trace, (det_cyclic_zero hdet1).2.2.1⟩
          rw [show c u = (n : ℝ) ^ (-(9 * eta0 / 10)) from ite_eq_left ⟨huC, huH⟩]
          rw [Finset.sum_eq_single w1]
          · rw [ite_eq_left ⟨huC, huv, huw1, huz, hdet1⟩]
            exact hinv_le w1 (Finset.mem_filter.mp (Finset.mem_filter.mp hw1S).1).1
          · intro w2 hw2S hw21
            rw [ite_eq_right]
            rintro ⟨_, _, _, _, hdet2⟩
            apply hw21
            have h1z : det z.val w0 w1 = 0 := by
              obtain ⟨_, _, _, hw1d⟩ := Finset.mem_filter.mp hw1S
              exact (det_eq_zero_iff_detFromLine_eq_zero hd_ne hw0z
                (detFromLine_symm_zero.mp hw0d) w1).mpr (detFromLine_symm_zero.mp hw1d)
            have h2z : det z.val w0 w2 = 0 := by
              obtain ⟨_, _, _, hw2d⟩ := Finset.mem_filter.mp hw2S
              exact (det_eq_zero_iff_detFromLine_eq_zero hd_ne hw0z
                (detFromLine_symm_zero.mp hw0d) w2).mpr (detFromLine_symm_zero.mp hw2d)
            have h1v : det v u.val w1 = 0 := (det_cyclic_zero hdet1).2.2.1
            have h2v : det v u.val w2 = 0 := (det_cyclic_zero hdet2).2.2.1
            by_contra hne
            have hc1 := (det_collinear_trans huv.symm (fun h => hne h.symm) h1v h2v).2 (det_self_left _ _)
            have hc2 := (det_collinear_trans hw0z.symm (fun h => hne h.symm) h1z h2z).1 hc1
            exact hvu hc2
          · intro hnot; exact absurd hw1S hnot
        · push Not at hex
          have h0 : (∑ w ∈ S, if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧
              det v w u.val = 0 then dlongInvW n r st w else 0) = 0 :=
            Finset.sum_eq_zero fun w hw => ite_eq_right fun h => hex w hw h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
          rw [h0]; exact hc_nn u
      have hlin := (show BernoulliDoobExposure.expectation p rev bits _ ≤
          BernoulliDoobExposure.expectation p rev bits (fun x => ∑ u, c u * PrefixBernoulli.bit (x u)) by
        unfold BernoulliDoobExposure.expectation
        exact Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hpt_u x) (PrefixBernoulli.kernel_nonneg p rev bits x hp0 hp1)).trans
        (expectation_linear_le_of_selected p rev P_rev bits c hc_nn hp0
          (fun u hu hb => Finset.mem_filter.mpr ⟨hu, hb⟩))
      have hP_part : (∑ u ∈ P_rev, c u) ≤ (n : ℝ) ^ (eta0 / 10) * (n : ℝ) ^ (-(9 * eta0 / 10)) := by
        dsimp only [c]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard_eq : (P_rev.filter (fun u => u.val ∈ candidates (sc₀ n) r st ∧ u.val ∈ H)).card =
            (rev.filter (fun u => bits u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧ u.val ∈ H)).card := by
          congr 1; ext u; simp only [P_rev, Finset.mem_filter, and_assoc]
        rw [hcard_eq]
        have hle1 : ((rev.filter (fun u => bits u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧ u.val ∈ H)).card : ℝ) ≤
            (n : ℝ) ^ (eta0 / 10) := by linarith [hrev_e1 j hj_mem]
        exact mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hn_pos.le _)
      have hp_part : (∑ u : (sc₀ n).grid, c u * p u) ≤ (n : ℝ) ^ (eta0 / 20) * (n : ℝ) ^ (-(9 * eta0 / 10)) := by
        have h1 : (∑ u : (sc₀ n).grid, c u * p u) =
            (n : ℝ) ^ (-(9 * eta0 / 10)) *
              ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st ∧ u.val ∈ H then p u else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [c]; split_ifs <;> ring
        rw [h1, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
        have h2 : (∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st ∧ u.val ∈ H then p u else 0) ≤
            (sc₀ n).increment r * hittingWeight (sc₀ n) r st H := by
          unfold hittingWeight; rw [Finset.mul_sum]
          dsimp only [p, roundProbs]
          rw [Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
          rw [Finset.sum_attach ((sc₀ n).grid) (fun u =>
            if u ∈ candidates (sc₀ n) r st ∧ u ∈ H then sampling (sc₀ n) r st u else 0)]
          rw [← Finset.sum_filter]
          have hsub_e : (sc₀ n).grid.filter (fun u => u ∈ candidates (sc₀ n) r st ∧ u ∈ H) ⊆
              eligible (sc₀ n) r st H := fun u hu => by
            obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hu; exact Finset.mem_inter.mpr ⟨h1, h2⟩
          refine (Finset.sum_le_sum fun u _ =>
            sampling_le_increment_mul_inverse (sc₀ n) r st u hinc (hshort u) (hlong u)).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun u _ _ =>
            mul_nonneg hinc (dlongInvW_nonneg n r st hshort hlong u)
        have hinc1 : (sc₀ n).increment r ≤ 1 :=
          hinc_le.trans (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
        exact h2.trans ((mul_le_mul_of_nonneg_left (hG1_hit j hj_mem) hinc).trans
          (mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) hinc1))
      have hpow1 : (n : ℝ) ^ (eta0 / 10) * (n : ℝ) ^ (-(9 * eta0 / 10)) ≤ (n : ℝ) ^ (-(eta0 / 8)) := by
        rw [← Real.rpow_add hn_pos]; exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
      have hpow2 : (n : ℝ) ^ (eta0 / 20) * (n : ℝ) ^ (-(9 * eta0 / 10)) ≤ (n : ℝ) ^ (-(eta0 / 8)) := by
        rw [← Real.rpow_add hn_pos]; exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
      linarith [hlin, hP_part, hp_part, hpow1, hpow2]
  calc
    _ ≤ ∑ _d' ∈ shortDirections cutoff0, 2 * (n : ℝ) ^ (-(eta0 / 8)) := Finset.sum_le_sum hper_d
    _ = ((shortDirections cutoff0).card : ℝ) * (2 * (n : ℝ) ^ (-(eta0 / 8))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by ring

/-- Helper 2.3: `U_w * V_wz` bound for `stepSize z w ≤ aStar0 n` (using Event 5b + Event 1). -/
private theorem dlong_gap_S_UV_med_le {n r m : ℕ} {st : State} {v : Point} {z : (sc₀ n).grid}
    {rev : Finset (sc₀ n).grid} {bits : (sc₀ n).grid → Bool}
    (hn1 : 1 ≤ n) (hvG : v ∈ RawNibbleTarget.grid n)
    (hinc : 0 ≤ (sc₀ n).increment r) (hinc_le : (sc₀ n).increment r ≤ (n : ℝ) ^ (-(eta0 / 5)))
    (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w) (hlong : ∀ w, 0 ≤ st.longSurvival w)
    (hinv_le : ∀ w ∈ openInRectangle (sc₀ n) st ((sc₀ n).rectangle m),
      dlongInvW n r st w ≤ (n : ℝ) ^ (-(9 * eta0 / 10)))
    (hG1_hit : ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
      hittingWeight (sc₀ n) r st
        (hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)) ≤
        (n : ℝ) ^ (eta0 / 20))
    (hrev_e1 : ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
      ((rev.filter (fun u => bits u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
          u.val ∈ hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2))).card : ℝ) ≤
        (n : ℝ) ^ (eta0 / 10) - 1)
    (hrev_e5b : (∑ u ∈ rev, if bits u = true then
        event5bWeight (sc₀ n) r st (aStar0 n) z.val u else 0) ≤ event5bThresh n)
    (he5b_mean : (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r st u *
        event5bWeight (sc₀ n) r st (aStar0 n) z.val u) ≤
        event5bMeanConst * (sc₀ n).increment r * (n : ℝ) ^ (eta0 / 4))
    (hsm_e5b : (2 * (1 + event5bMeanConst)) * (n : ℝ) ^ (-((23 : ℝ) / 40 * eta0)) ≤ 1) :
    BernoulliDoobExposure.expectation (roundProbs (sc₀ n) r st) rev bits
      (fun x => ∑ w ∈ dlongPartnerSet n r m st v,
        if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ stepSize z.val w ≤ aStar0 n then
          dlongInvW n r st w *
            dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) *
            dlongV n r st v w z (fun u => PrefixBernoulli.bit (x u))
        else 0) ≤ (n : ℝ) ^ (-(eta0 / 8)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hgrid := sc₀_grid_eq n
  set p := roundProbs (sc₀ n) r st
  have hp0 : ∀ u, 0 ≤ p u := roundProbs_nonneg (sc₀ n) r st hinc hshort hlong
  have hp1 : ∀ u, p u ≤ 1 := roundProbs_le_one (sc₀ n) r st
  let P_rev : Finset (sc₀ n).grid := rev.filter (fun u => bits u = true)
  let T := dlongPartnerSet n r m st v
  let E2 : ℝ := (n : ℝ) ^ (-(9 * eta0 / 10))
  have hE2_nn : 0 ≤ E2 := Real.rpow_nonneg hn_pos.le _
  let A : (sc₀ n).grid → (sc₀ n).grid → ℝ := fun u z' =>
    if u ≠ z' ∧ z'.val ∈ candidates (sc₀ n) r st ∧ z'.val ≠ z.val ∧ stepSize z.val z'.val ≤ aStar0 n ∧
        det v z.val z'.val ≠ 0 ∧ u.val ∈ candidates (sc₀ n) r st ∧
        u.val ∈ hittingVertices (sc₀ n).grid v (codedTrace (sc₀ n).grid z.val z'.val)
    then E2 else 0
  have hA_diag : ∀ u, A u u = 0 := fun u => by simp [A]
  have hA_nn : ∀ u z', 0 ≤ A u z' := fun u z' => by dsimp only [A]; split_ifs; exact hE2_nn; exact le_rfl
  have hpt : ∀ x : (sc₀ n).grid → Bool,
      (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ stepSize z.val w ≤ aStar0 n then
        dlongInvW n r st w *
          dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) *
          dlongV n r st v w z (fun u => PrefixBernoulli.bit (x u)) else 0) ≤
      quadratic A (fun u => PrefixBernoulli.bit (x u)) := by
    intro x
    let S := T.filter (fun w => w ≠ z.val ∧ det v w z.val ≠ 0 ∧ stepSize z.val w ≤ aStar0 n)
    rw [← Finset.sum_filter]
    change (∑ w ∈ S, dlongInvW n r st w *
      dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) *
      dlongV n r st v w z (fun u => PrefixBernoulli.bit (x u))) ≤ _
    have hswap : (∑ w ∈ S, dlongInvW n r st w *
          dlongU n r st v w z (fun u => PrefixBernoulli.bit (x u)) *
          dlongV n r st v w z (fun u => PrefixBernoulli.bit (x u))) =
        ∑ u : (sc₀ n).grid, ∑ z' : (sc₀ n).grid,
          (∑ w ∈ S,
            if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0 ∧
                z'.val ∈ candidates (sc₀ n) r st ∧ z'.val ≠ v ∧ z'.val ≠ w ∧ z' ≠ z ∧ det w z.val z'.val = 0
            then dlongInvW n r st w else 0) * (PrefixBernoulli.bit (x u) * PrefixBernoulli.bit (x z')) := by
      trans ∑ w ∈ S, ∑ u : (sc₀ n).grid, ∑ z' : (sc₀ n).grid,
          (if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0 ∧
              z'.val ∈ candidates (sc₀ n) r st ∧ z'.val ≠ v ∧ z'.val ≠ w ∧ z' ≠ z ∧ det w z.val z'.val = 0
          then dlongInvW n r st w else 0) * (PrefixBernoulli.bit (x u) * PrefixBernoulli.bit (x z'))
      · refine Finset.sum_congr rfl fun w _ => ?_
        unfold dlongU dlongV
        rw [mul_assoc]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z' _ => ?_
        by_cases h1 : u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0 <;>
        by_cases h2 : z'.val ∈ candidates (sc₀ n) r st ∧ z'.val ≠ v ∧ z'.val ≠ w ∧ z' ≠ z ∧ det w z.val z'.val = 0 <;>
          simp [h1, h2] <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z' _ => (Finset.sum_mul _ _ _).symm
    rw [hswap]; unfold quadratic
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun z' _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by cases x u <;> simp [PrefixBernoulli.bit])
      (by cases x z' <;> simp [PrefixBernoulli.bit]))
    by_cases hex : ∃ w ∈ S, u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0 ∧
        z'.val ∈ candidates (sc₀ n) r st ∧ z'.val ≠ v ∧ z'.val ≠ w ∧ z' ≠ z ∧ det w z.val z'.val = 0
    · obtain ⟨w1, hw1S, huC, huv, huw1, huz, hdu1, hz'C, hz'v, hz'w1, hz'z, hdz'1⟩ := hex
      obtain ⟨hw1T, hw1z, hw1det, hw1step⟩ := Finset.mem_filter.mp hw1S
      obtain ⟨hw1O, hw1v, _⟩ := Finset.mem_filter.mp hw1T
      have hnc := not_collinear_of_lines_distinct hw1v.symm hw1det hdu1 huv huw1 hdz'1
        (fun h => hz'z (Subtype.ext h)) hz'w1
      have hstep_z' : stepSize z.val z'.val ≤ aStar0 n := by
        have heq : stepSize z.val z'.val = stepSize z.val w1 :=
          (NibbleGammaSystem.stepSize_eq_of_det_zero hw1z.symm (fun h => hz'z (Subtype.ext h.symm))
            (det_cyclic_zero hdz'1).2.2.2.1).symm
        rw [heq]; exact hw1step
      have hw1_tr : w1 ∈ codedTrace (sc₀ n).grid z.val z'.val := by
        unfold codedTrace
        rw [ite_eq_right (fun h => hz'z (Subtype.ext h.symm))]
        exact Finset.mem_filter.mpr ⟨((mem_openInRectangle _ _ _ _).mp hw1O).1,
          (det_cyclic_zero hdz'1).1⟩
      have huH : u.val ∈ hittingVertices (sc₀ n).grid v (codedTrace (sc₀ n).grid z.val z'.val) :=
        Finset.mem_filter.mpr ⟨u.2, huv, w1, hw1_tr, (det_cyclic_zero hdu1).2.2.1⟩
      have hA_eq : A u z' = E2 := ite_eq_left
        ⟨fun h => hnc.1 (congrArg Subtype.val h), hz'C, fun h => hz'z (Subtype.ext h),
         hstep_z', hnc.2.1, huC, huH⟩
      rw [hA_eq, Finset.sum_eq_single w1]
      · rw [ite_eq_left ⟨huC, huv, huw1, huz, hdu1, hz'C, hz'v, hz'w1, hz'z, hdz'1⟩]
        exact hinv_le w1 hw1O
      · intro w2 hw2S hw21
        rw [ite_eq_right]
        rintro ⟨_, _, _, _, hdu2, _, _, _, _, hdz'2⟩
        apply hw21
        by_contra hne
        have hc1 := (det_collinear_trans huv.symm (fun h => hne h.symm)
          (det_cyclic_zero hdu1).2.2.1 (det_cyclic_zero hdu2).2.2.1).2 (det_self_left _ _)
        have hc2 := (det_collinear_trans (fun h => hz'z (Subtype.ext h.symm)) (fun h => hne h.symm)
          (det_cyclic_zero hdz'1).1 (det_cyclic_zero hdz'2).1).1 hc1
        exact hnc.2.1 (det_cyclic_zero hc2).2.1
      · intro hnot; exact absurd hw1S hnot
    · push Not at hex
      have h0 : (∑ w ∈ S,
          if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0 ∧
              z'.val ∈ candidates (sc₀ n) r st ∧ z'.val ≠ v ∧ z'.val ≠ w ∧ z' ≠ z ∧ det w z.val z'.val = 0
          then dlongInvW n r st w else 0) = 0 :=
        Finset.sum_eq_zero fun w hw => ite_eq_right fun h =>
          hex w hw h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
            h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2
      rw [h0]; exact hA_nn u z'
  have hquad := (show BernoulliDoobExposure.expectation p rev bits _ ≤
      BernoulliDoobExposure.expectation p rev bits (fun x => quadratic A (fun u => PrefixBernoulli.bit (x u))) by
    unfold BernoulliDoobExposure.expectation
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hpt x) (PrefixBernoulli.kernel_nonneg p rev bits x hp0 hp1)).trans
    (expectation_quadratic_le_of_selected p rev P_rev bits A hA_diag hA_nn hp0
      (fun u hu hb => Finset.mem_filter.mpr ⟨hu, hb⟩))
  let nu : (sc₀ n).grid → ℝ := fun u => (if u ∈ P_rev then (1 : ℝ) else 0) + p u
  have hnu_nn : ∀ u, 0 ≤ nu u := fun u => add_nonneg (by split_ifs <;> norm_num) (hp0 u)
  -- Swap sums in `quadratic A nu` so `z'` is outer
  have hq_le : quadratic A nu ≤
      E2 * (2 * (n : ℝ) ^ (eta0 / 10)) *
        ((1 + event5bMeanConst) * (n : ℝ) ^ (eta0 / 10)) := by
    unfold quadratic
    rw [Finset.sum_comm]
    have hper_z' : ∀ z' : (sc₀ n).grid,
        (∑ u : (sc₀ n).grid, A u z' * (nu u * nu z')) ≤
          E2 * (2 * (n : ℝ) ^ (eta0 / 10)) *
            (event5bWeight (sc₀ n) r st (aStar0 n) z.val z' * nu z') := by
      intro z'
      by_cases hz' : z'.val ∈ candidates (sc₀ n) r st ∧ z'.val ≠ z.val ∧
          stepSize z.val z'.val ≤ aStar0 n ∧ det v z.val z'.val ≠ 0
      · have he5b_1 : event5bWeight (sc₀ n) r st (aStar0 n) z.val z' = 1 :=
          ite_eq_left ⟨hz'.1, hz'.2.1, hz'.2.2.1⟩
        rw [he5b_1, one_mul]
        let j : Point × Point × Point := (v, z.val, z'.val)
        have hj_mem : j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_inter.mpr ⟨hgrid.symm ▸ hvG, hgrid.symm ▸ hvG⟩,
             Finset.mem_product.mpr ⟨z.2, z'.2⟩⟩, ?_⟩
          unfold codedTrace
          rw [ite_eq_right hz'.2.1.symm]
          exact fun h => hz'.2.2.2 (det_cyclic_zero (Finset.mem_filter.mp h).2).2.1
        let H := hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)
        have hu_sum : (∑ u : (sc₀ n).grid, A u z' * nu u) ≤ E2 * (2 * (n : ℝ) ^ (eta0 / 10)) := by
          have h1 : (∑ u : (sc₀ n).grid, A u z' * nu u) ≤
              E2 * ((∑ u ∈ P_rev, if u.val ∈ candidates (sc₀ n) r st ∧ u.val ∈ H then (1 : ℝ) else 0) +
                ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st ∧ u.val ∈ H then p u else 0) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            have h2 : (∑ u : (sc₀ n).grid, A u z' * nu u) =
                (∑ u : (sc₀ n).grid, A u z' * (if u ∈ P_rev then 1 else 0)) +
                (∑ u : (sc₀ n).grid, A u z' * p u) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun u _ => by dsimp only [nu]; ring
            rw [h2]
            refine add_le_add ?_ ?_
            · have hsub_p : (∑ u : (sc₀ n).grid, A u z' * (if u ∈ P_rev then 1 else 0)) =
                  ∑ u ∈ P_rev, A u z' := by
                simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
                  Finset.filter_mem_eq_inter, Finset.univ_inter]
              rw [hsub_p]
              exact Finset.sum_le_sum fun u _ => by
                dsimp only [A]; split_ifs with h1' h2'
                · rw [mul_one]
                · exfalso; exact h2' ⟨h1'.2.2.2.2.2.1, h1'.2.2.2.2.2.2⟩
                · rw [mul_one]; exact hE2_nn
                · rw [mul_zero]
            · exact Finset.sum_le_sum fun u _ => by
                dsimp only [A]; split_ifs with h1' h2'
                · exact le_rfl
                · exfalso; exact h2' ⟨h1'.2.2.2.2.2.1, h1'.2.2.2.2.2.2⟩
                · rw [zero_mul]; exact mul_nonneg hE2_nn (hp0 u)
                · rw [zero_mul, mul_zero]
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ hE2_nn)
          have hP_c : (∑ u ∈ P_rev, if u.val ∈ candidates (sc₀ n) r st ∧ u.val ∈ H then (1 : ℝ) else 0) ≤
              (n : ℝ) ^ (eta0 / 10) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hce : (P_rev.filter (fun u => u.val ∈ candidates (sc₀ n) r st ∧ u.val ∈ H)).card =
                (rev.filter (fun u => bits u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧ u.val ∈ H)).card := by
              congr 1; ext u; simp only [P_rev, Finset.mem_filter, and_assoc]
            rw [hce]; linarith [hrev_e1 j hj_mem]
          have hp_c : (∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st ∧ u.val ∈ H then p u else 0) ≤
              (n : ℝ) ^ (eta0 / 10) := by
            have h2 : (∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st ∧ u.val ∈ H then p u else 0) ≤
                (sc₀ n).increment r * hittingWeight (sc₀ n) r st H := by
              unfold hittingWeight; rw [Finset.mul_sum]
              dsimp only [p, roundProbs]
              rw [Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
              rw [Finset.sum_attach ((sc₀ n).grid) (fun u =>
                if u ∈ candidates (sc₀ n) r st ∧ u ∈ H then sampling (sc₀ n) r st u else 0)]
              rw [← Finset.sum_filter]
              have hsub_e : (sc₀ n).grid.filter (fun u => u ∈ candidates (sc₀ n) r st ∧ u ∈ H) ⊆
                  eligible (sc₀ n) r st H := fun u hu => by
                obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hu; exact Finset.mem_inter.mpr ⟨h1, h2⟩
              refine (Finset.sum_le_sum fun u _ =>
                sampling_le_increment_mul_inverse (sc₀ n) r st u hinc (hshort u) (hlong u)).trans ?_
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun u _ _ =>
                mul_nonneg hinc (dlongInvW_nonneg n r st hshort hlong u)
            have hinc1 : (sc₀ n).increment r ≤ 1 :=
              hinc_le.trans (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
            exact (h2.trans ((mul_le_mul_of_nonneg_left (hG1_hit j hj_mem) hinc).trans
              (mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) hinc1))).trans
              (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0]))
          linarith
        have hrew : (∑ u : (sc₀ n).grid, A u z' * (nu u * nu z')) =
            (∑ u : (sc₀ n).grid, A u z' * nu u) * nu z' := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hu_sum (hnu_nn z')
      · have h0 : (∑ u : (sc₀ n).grid, A u z' * (nu u * nu z')) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            have hA0 : A u z' = 0 := ite_eq_right fun h => hz' ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
            rw [hA0, zero_mul]
        rw [h0]
        exact mul_nonneg (mul_nonneg hE2_nn (mul_nonneg zero_le_two (Real.rpow_nonneg hn_pos.le _)))
          (mul_nonneg (event5bWeight_nonneg (sc₀ n) r st (aStar0 n) z.val z') (hnu_nn z'))
    refine (Finset.sum_le_sum fun z' _ => hper_z' z').trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hE2_nn (mul_nonneg zero_le_two (Real.rpow_nonneg hn_pos.le _)))
    have hsplit_5b : (∑ z' : (sc₀ n).grid, event5bWeight (sc₀ n) r st (aStar0 n) z.val z' * nu z') =
        (∑ z' ∈ rev, if bits z' = true then event5bWeight (sc₀ n) r st (aStar0 n) z.val z' else 0) +
        (∑ z' : (sc₀ n).grid, p z' * event5bWeight (sc₀ n) r st (aStar0 n) z.val z') := by
      have h1 : (∑ z' : (sc₀ n).grid, event5bWeight (sc₀ n) r st (aStar0 n) z.val z' * nu z') =
          (∑ z' : (sc₀ n).grid, event5bWeight (sc₀ n) r st (aStar0 n) z.val z' * (if z' ∈ P_rev then 1 else 0)) +
          (∑ z' : (sc₀ n).grid, p z' * event5bWeight (sc₀ n) r st (aStar0 n) z.val z') := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z' _ => by dsimp only [nu]; ring
      rw [h1]; congr 1
      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_filter]
    rw [hsplit_5b]
    have hmean_le : (∑ z' : (sc₀ n).grid, p z' * event5bWeight (sc₀ n) r st (aStar0 n) z.val z') ≤
        event5bMeanConst * (n : ℝ) ^ (eta0 / 10) := by
      calc
        _ ≤ event5bMeanConst * (sc₀ n).increment r * (n : ℝ) ^ (eta0 / 4) := he5b_mean
        _ ≤ event5bMeanConst * (n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (eta0 / 4) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinc_le event5bMeanConst_pos.le)
              (Real.rpow_nonneg hn_pos.le _)
        _ = event5bMeanConst * (n : ℝ) ^ (eta0 / 20) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
        _ ≤ event5bMeanConst * (n : ℝ) ^ (eta0 / 10) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0]))
              event5bMeanConst_pos.le
    unfold event5bThresh at hrev_e5b
    linarith [hrev_e5b, hmean_le]
  refine (hquad.trans hq_le).trans ?_
  have hpow_eq : E2 * (2 * (n : ℝ) ^ (eta0 / 10)) * ((1 + event5bMeanConst) * (n : ℝ) ^ (eta0 / 10)) =
      ((2 * (1 + event5bMeanConst)) * (n : ℝ) ^ (-((23 : ℝ) / 40 * eta0))) * (n : ℝ) ^ (-(eta0 / 8)) := by
    dsimp only [E2]
    have hp1 : (n : ℝ) ^ (-(9 * eta0 / 10)) * (n : ℝ) ^ (eta0 / 10) * (n : ℝ) ^ (eta0 / 10) =
        (n : ℝ) ^ (-((23 : ℝ) / 40 * eta0)) * (n : ℝ) ^ (-(eta0 / 8)) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1; ring
    linear_combination 2 * (1 + event5bMeanConst) * hp1
  rw [hpow_eq]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsm_e5b (Real.rpow_nonneg hn_pos.le _)

/-- Sharp active one-bit Doob gap bound `≤ CM_dlong * (1 + log n)^2 * n^(-(eta0 / 8))`. -/
theorem dlong_active_gap_sharp_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ m, t + 1 ≤ m → m < R₀ n →
      ∀ v ∈ RawNibbleTarget.grid n,
        ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k),
        ∀ r (st : ExposureState (sc₀ n)) jstep, jstep < k →
          dlongActive n t m v order hk (k * r + jstep) st = true →
          |BernoulliDoobExposure.gap (roundProbs (sc₀ n) r st.state)
            (revealed order (k * r + jstep)) st.bits (coordinate order hk (k * r + jstep))
            (dlongScore n m v r st.state)| ≤
            CM_dlong * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
  have hlim_e4 : Tendsto (fun n : ℕ =>
      wMaxConst * (n : ℝ) ^ (-((29 : ℝ) / 400 * eta0))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_natCast_rpow_neg_atTop (c := (29 : ℝ) / 400 * eta0) (by norm_num [eta0])).const_mul wMaxConst
  have hlim_e3 : Tendsto (fun n : ℕ =>
      (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 5))) atTop (𝓝 0) := by
    have h0 := tendsto_natCast_rpow_neg_atTop (c := eta0 / 5) (by norm_num [eta0])
    have h1 := tendsto_log_pow_mul_rpow_neg_atTop 1 (by norm_num [eta0] : 0 < eta0 / 5)
    have h2 := tendsto_log_pow_mul_rpow_neg_atTop 2 (by norm_num [eta0] : 0 < eta0 / 5)
    have h := (h0.add (h1.const_mul 2)).add h2
    rw [mul_zero, add_zero, add_zero] at h
    exact h.congr fun n => by rw [pow_one]; ring
  have hlim_e6p : Tendsto (fun n : ℕ =>
      17 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(2 * eta0 / 5))) atTop (𝓝 0) := by
    have h0 := tendsto_natCast_rpow_neg_atTop (c := 2 * eta0 / 5) (by norm_num [eta0])
    have h1 := tendsto_log_pow_mul_rpow_neg_atTop 1 (by norm_num [eta0] : 0 < 2 * eta0 / 5)
    have h := (h0.add h1).const_mul 17
    rw [add_zero, mul_zero] at h
    exact h.congr fun n => by rw [pow_one]; ring
  have hlim_e5b : Tendsto (fun n : ℕ =>
      (2 * (1 + event5bMeanConst)) * (n : ℝ) ^ (-((23 : ℝ) / 40 * eta0))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_natCast_rpow_neg_atTop (c := (23 : ℝ) / 40 * eta0) (by norm_num [eta0])).const_mul
        (2 * (1 + event5bMeanConst))
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active, dlong_event4_mean_le, dlong_event5a_mean_le,
    dlong_event5b_mean_le, dlong_event6_Qv_le, dlong_current_long_line_sample_le,
    eventually_codedChecks_initial_hittingWeight_le,
    hlim_e4.eventually_le_const zero_lt_one, hlim_e3.eventually_le_const zero_lt_one,
    hlim_e6p.eventually_le_const zero_lt_one, hlim_e5b.eventually_le_const zero_lt_one] with
    n hn3 hcut hsetup hlong_pos hlongR he4_m he5a_m he5b_m he6_Qv hlong_line hinit_hit
    hsm_e4 hsm_e3 hsm_e6p hsm_e5b
  obtain ⟨_, hgrid, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hcut_n : cutoff0 ≤ n := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have h1log2 : 1 ≤ (1 + Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hPwr_nn : 0 ≤ (n : ℝ) ^ (-(eta0 / 8)) := Real.rpow_nonneg hn_pos.le _
  intro t ht m htm hmR v hvG k order hk r st jstep hjk hact
  have hdiv : (k * r + jstep) / k = r := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hjk, Nat.add_zero]
  unfold dlongActive at hact
  dsimp only at hact
  rw [hdiv, decide_eq_true_eq] at hact
  obtain ⟨hgood, hrev_e1, hrev_e3v, hrev_z⟩ := hact
  obtain ⟨hrt, hreach, hgp, hP0, hfg, hv_act, hv_raw, _, _⟩ := hgood
  have hrR : r < R₀ n := lt_of_le_of_lt hrt ht
  have hrm : r ≤ m := by omega
  have hlong_p : ∀ u, 0 < st.state.longSurvival u := hlong_pos r st.state hreach hgp
  have hlong_nn : ∀ u, 0 ≤ st.state.longSurvival u := fun u => (hlong_p u).le
  have hraw_sub : st.state.raw ⊆ (sc₀ n).grid :=
    reachable_raw_subset_grid (sc₀ n) r 0 initial st.state (by simp [initial]) hreach
  set z := coordinate order hk (k * r + jstep)
  set rev := revealed order (k * r + jstep)
  set p := roundProbs (sc₀ n) r st.state
  have hp0 : ∀ u, 0 ≤ p u := roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) hlong_nn
  have hp1 : ∀ u, p u ≤ 1 := roundProbs_le_one (sc₀ n) r st.state
  have hfresh : z ∉ rev := coordinate_fresh order hk (k * r + jstep)
  rw [BernoulliDoobExposure.gap_eq_expected_difference p rev st.bits hfresh]
  let vg : (sc₀ n).grid := ⟨v, hgrid.symm ▸ hvG⟩
  have hcm_nn : 0 ≤ CM_dlong * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) :=
    mul_nonneg (mul_nonneg CM_dlong_pos.le (sq_nonneg _)) hPwr_nn
  by_cases hzv : z = vg
  · have hzero : (fun x => dlongScore n m v r st.state (Function.update x z true) -
        dlongScore n m v r st.state (Function.update x z false)) = fun _ => 0 := by
      funext x
      have hvz : v = z.val := (congrArg Subtype.val hzv).symm
      rw [hvz]
      unfold dlongScore
      rw [dlongObservable_flip_center n m r st.state x z, sub_self]
    rw [hzero, dlong_expectation_const p rev st.bits 0, abs_zero]
    exact hcm_nn
  · by_cases hzC : z.val ∈ candidates (sc₀ n) r st.state
    · have hz_ne_v : z.val ≠ v := fun h => hzv (Subtype.ext h)
      obtain ⟨hrev_e3z, hrev_e4, hrev_e5a, hrev_e5b, hrev_e6⟩ := hrev_z hzC hz_ne_v
      have hzG : z.val ∈ RawNibbleTarget.grid n := hgrid ▸ z.2
      have hR_open : ∀ w ∈ openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle m),
          1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st.state w := by
        intro w hw
        obtain ⟨_, hwm, ho⟩ := (mem_openInRectangle _ _ _ _).mp hw
        exact hlongR r hrR st.state hreach hP0 w
          (activeVertices_anti hrm (rectangle_subset_activeVertices n m hwm)) ho
      have hinv_le : ∀ w ∈ openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle m),
          dlongInvW n r st.state w ≤ (n : ℝ) ^ (-(9 * eta0 / 10)) :=
        dlong_inv_compensator_le_of_P0 hn1 hrm hP0
      have hG1_hit : ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
          hittingWeight (sc₀ n) r st.state
            (hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)) ≤
            (n : ℝ) ^ (eta0 / 20) := by
        rcases hP0 with ⟨rfl, hst⟩ | hP
        · rw [hst]; exact hinit_hit
        · exact P_g1a hP
      have hinc_le : (sc₀ n).increment r ≤ (n : ℝ) ^ (-(eta0 / 5)) := by
        simpa only [neg_div] using certifiedSchedule_increment_le cutoff0 eta0 n r hn1
      have habs : |BernoulliDoobExposure.expectation p rev st.bits
            (fun x => dlongScore n m v r st.state (Function.update x z true) -
              dlongScore n m v r st.state (Function.update x z false))| ≤
          BernoulliDoobExposure.expectation p rev st.bits
            (fun x => |dlongScore n m v r st.state (Function.update x z true) -
              dlongScore n m v r st.state (Function.update x z false)|) := by
        unfold BernoulliDoobExposure.expectation
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)]
      let P_rev : Finset (sc₀ n).grid := rev.filter (fun u => st.bits u = true)
      have hPsel : ∀ u ∈ rev, st.bits u = true → u ∈ P_rev :=
        fun u hu hb => Finset.mem_filter.mpr ⟨hu, hb⟩
      let T := dlongPartnerSet n r m st.state v
      let coeff := certifiedVertexCap * compStepRatio⁻¹
      have hcoeff_nn : 0 ≤ coeff :=
        mul_nonneg certifiedVertexCap_nonneg (inv_nonneg.mpr compStepRatio_pos.le)
      have hpt : ∀ x : (sc₀ n).grid → Bool,
          |dlongScore n m v r st.state (Function.update x z true) -
            dlongScore n m v r st.state (Function.update x z false)| ≤
          coeff *
            ((∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) +
             (if z.val ∈ T then dlongInvW n r st.state z.val else 0) +
             (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
                dlongInvW n r st.state w *
                  (dlongB st.state v w + dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u))) *
                  (dlongD st.state w z.val + dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (x u)))
              else 0)) := by
        intro x
        refine (dlongScore_flip_le_B hcut_n (by omega) st.state vg z x hv_raw hzv hzC
          (hshort r) hlong_p hR_open).trans ?_
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) le_rfl) hcoeff_nn
        split_ifs with hzT
        · exact mul_le_of_le_one_right (dlongInvW_nonneg n r st.state (hshort r) hlong_nn z.val)
            (min_le_left _ _)
        · exact le_rfl
      have hexp_pt : BernoulliDoobExposure.expectation p rev st.bits
            (fun x => |dlongScore n m v r st.state (Function.update x z true) -
              dlongScore n m v r st.state (Function.update x z false)|) ≤
          coeff *
            ((∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) +
             (if z.val ∈ T then dlongInvW n r st.state z.val else 0) +
             BernoulliDoobExposure.expectation p rev st.bits
               (fun x => ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
                  dlongInvW n r st.state w *
                    (dlongB st.state v w + dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u))) *
                    (dlongD st.state w z.val + dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (x u)))
                else 0)) := by
        have hmono : BernoulliDoobExposure.expectation p rev st.bits
              (fun x => |dlongScore n m v r st.state (Function.update x z true) -
                dlongScore n m v r st.state (Function.update x z false)|) ≤
            BernoulliDoobExposure.expectation p rev st.bits
              (fun x => coeff *
                ((∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) +
                 (if z.val ∈ T then dlongInvW n r st.state z.val else 0) +
                 (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
                    dlongInvW n r st.state w *
                      (dlongB st.state v w + dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u))) *
                      (dlongD st.state w z.val + dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (x u)))
                  else 0))) := by
          unfold BernoulliDoobExposure.expectation
          exact Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hpt x)
              (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)
        refine hmono.trans_eq ?_
        rw [dlong_expectation_const_mul, dlong_expectation_add,
          dlong_expectation_const p rev st.bits _]
      -- Bound Term 1 (direct activation line)
      have hB1 : (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) ≤
          (n : ℝ) ^ (-(eta0 / 8)) := by
        have h1 := dlong_activation_line_weight_le n r m st.state v z.val hvG hzG hz_ne_v.symm
          (hshort r) hlong_nn hfg
        refine le_trans ?_ h1
        unfold T dlongPartnerSet dlongInvW
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs <;> first
          | exact le_rfl
          | exact dlongInvW_nonneg n r st.state (hshort r) hlong_nn w
          | (rename_i h0' h1' h2'; exact absurd ⟨h0'.2, h1'.2⟩ h2')
      -- Bound Term 2 (self term `w = z`)
      have hB2 : (if z.val ∈ T then dlongInvW n r st.state z.val else 0) ≤
          (n : ℝ) ^ (-(eta0 / 8)) := by
        split_ifs with hzT
        · exact (hinv_le z.val (Finset.mem_filter.mp hzT).1).trans
            (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0]))
        · exact hPwr_nn
      -- Split Term 3 into its 4 expanded products: `b*d`, `b*V`, `U*d`, `U*V`
      let S_bd : ℝ := ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
        dlongInvW n r st.state w * dlongB st.state v w * dlongD st.state w z.val else 0
      let S_bV : ((sc₀ n).grid → Bool) → ℝ := fun x =>
        ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
          dlongInvW n r st.state w * dlongB st.state v w *
            dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (x u)) else 0
      let S_Ud : ((sc₀ n).grid → Bool) → ℝ := fun x =>
        ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
          dlongInvW n r st.state w *
            dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u)) *
            dlongD st.state w z.val else 0
      let S_UV : ((sc₀ n).grid → Bool) → ℝ := fun x =>
        ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
          dlongInvW n r st.state w *
            dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u)) *
            dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (x u)) else 0
      have hB3_split : BernoulliDoobExposure.expectation p rev st.bits
            (fun x => ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
              dlongInvW n r st.state w *
                (dlongB st.state v w + dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u))) *
                (dlongD st.state w z.val + dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (x u)))
            else 0) =
          S_bd + BernoulliDoobExposure.expectation p rev st.bits S_bV +
            BernoulliDoobExposure.expectation p rev st.bits S_Ud +
            BernoulliDoobExposure.expectation p rev st.bits S_UV := by
        have hfun : (fun x : (sc₀ n).grid → Bool => ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
              dlongInvW n r st.state w *
                (dlongB st.state v w + dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u))) *
                (dlongD st.state w z.val + dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (x u)))
            else 0) = fun x => S_bd + S_bV x + S_Ud x + S_UV x := by
          funext x
          dsimp only [S_bd, S_bV, S_Ud, S_UV]
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs <;> ring
        rw [hfun, dlong_expectation_add, dlong_expectation_add,
          dlong_expectation_add,
          dlong_expectation_const p rev st.bits S_bd]
      -- 3.1: `S_bd`
      have hS_bd : S_bd ≤ (1 + ((shortDirections cutoff0).card : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) :=
        dlong_gap_S_bd_le hn1 hrm hvG hzG hz_ne_v hraw_sub (hshort r) hlong_nn hP0 hinv_le
      -- 3.2: `E[S_bV] ≤ 2 * (1 + log n)^2 * n^(-eta0/8)` via Event 4
      have hS_bV : BernoulliDoobExposure.expectation p rev st.bits S_bV ≤
          2 * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
        let w4 := event4Weight (sc₀ n) r st.state (aStar0 n) v ((sc₀ n).rectangle m) z.val
        have hpt4 : ∀ x : (sc₀ n).grid → Bool,
            S_bV x ≤ ∑ z' : (sc₀ n).grid, w4 z' * PrefixBernoulli.bit (x z') := by
          intro x
          dsimp only [S_bV, dlongV]
          have hswap : (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
                dlongInvW n r st.state w * dlongB st.state v w *
                  ∑ z' : (sc₀ n).grid, if z'.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ≠ v ∧
                      z'.val ≠ w ∧ z' ≠ z ∧ det w z.val z'.val = 0 then PrefixBernoulli.bit (x z') else 0
              else 0) =
              ∑ z' : (sc₀ n).grid,
                (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ (witnesses st.state v w).card = 1 ∧
                    z'.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ≠ v ∧
                    z'.val ≠ w ∧ z' ≠ z ∧ det w z.val z'.val = 0 then
                  dlongInvW n r st.state w else 0) * PrefixBernoulli.bit (x z') := by
            trans ∑ w ∈ T, ∑ z' : (sc₀ n).grid,
                (if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ (witnesses st.state v w).card = 1 ∧
                    z'.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ≠ v ∧
                    z'.val ≠ w ∧ z' ≠ z ∧ det w z.val z'.val = 0 then
                  dlongInvW n r st.state w else 0) * PrefixBernoulli.bit (x z')
            · refine Finset.sum_congr rfl fun w _ => ?_
              by_cases h1 : w ≠ z.val ∧ det v w z.val ≠ 0
              · rw [ite_eq_left h1, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z' _ => ?_
                by_cases hb : (witnesses st.state v w).card = 1
                · have hB1 : dlongB st.state v w = 1 := ite_eq_left hb
                  rw [hB1, mul_one]
                  by_cases h2 : z'.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ≠ v ∧
                      z'.val ≠ w ∧ z' ≠ z ∧ det w z.val z'.val = 0
                  · rw [ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, hb, h2⟩]
                  · rw [ite_eq_right h2, mul_zero, ite_eq_right (fun h => h2 h.2.2.2), zero_mul]
                · have hB0 : dlongB st.state v w = 0 := ite_eq_right hb
                  rw [hB0, mul_zero, zero_mul, ite_eq_right (fun h => hb h.2.2.1), zero_mul]
              · rw [ite_eq_right h1]
                exact (Finset.sum_eq_zero fun z' _ => by
                  rw [ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), zero_mul]).symm
            · rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun z' _ => (Finset.sum_mul _ _ _).symm
          rw [hswap]
          refine Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_right ?_
            (by cases x z' <;> simp [PrefixBernoulli.bit])
          dsimp only [w4]; unfold event4Weight
          by_cases hz' : z'.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ≠ z.val
          · rw [ite_eq_left hz', ← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun w _ _ => dlongInvW_nonneg n r st.state (hshort r) hlong_nn w)
            intro w hw
            obtain ⟨hwT, hwz, _, hcard, _, _, hz'w, _, hdet⟩ := Finset.mem_filter.mp hw
            obtain ⟨hwO, hwv, hstep⟩ := Finset.mem_filter.mp hwT
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwO, hwv, hstep, hcard⟩,
              hwz, hz'w.symm, (det_cyclic_zero hdet).1⟩
          · rw [ite_eq_right hz']
            exact (Finset.sum_eq_zero fun w _ => ite_eq_right fun h =>
              hz' ⟨h.2.2.2.1, fun heq => h.2.2.2.2.2.2.1 (Subtype.ext heq)⟩).le
        have hlin4 := (show BernoulliDoobExposure.expectation p rev st.bits S_bV ≤
            BernoulliDoobExposure.expectation p rev st.bits (fun x => ∑ z', w4 z' * PrefixBernoulli.bit (x z')) by
          unfold BernoulliDoobExposure.expectation
          exact Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hpt4 x) (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)).trans
          (expectation_linear_le_of_selected p rev P_rev st.bits w4
            (event4Weight_nonneg (sc₀ n) r st.state (aStar0 n) v ((sc₀ n).rectangle m) z.val (hshort r) hlong_nn)
            hp0 hPsel)
        have hP4 : (∑ z' ∈ P_rev, w4 z') ≤ (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
          have heq : (∑ z' ∈ P_rev, w4 z') =
              ∑ z' ∈ rev, if st.bits z' = true then w4 z' else 0 := by
            rw [← Finset.sum_filter]
          rw [heq]; exact hrev_e4
        have hp4 : (∑ z' : (sc₀ n).grid, w4 z' * p z') ≤
            (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
          have hcm : (∑ z' : (sc₀ n).grid, w4 z' * p z') =
              ∑ z' : (sc₀ n).grid, p z' * w4 z' := Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [hcm]
          have hm4 := he4_m r hrR st.state hreach hP0 m hrm hmR hfg v hvG z.val hzG
          calc
            _ ≤ wMaxConst * (sc₀ n).increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := hm4
            _ ≤ wMaxConst * (n : ℝ) ^ (-(eta0 / 5)) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hinc_le wMaxConst_pos.le) (by linarith))
                  (Real.rpow_nonneg hn_pos.le _)
            _ = (wMaxConst * (n : ℝ) ^ (-((29 : ℝ) / 400 * eta0))) *
                  ((1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) := by
                have hpe : (n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (eta0 / 400) =
                    (n : ℝ) ^ (-((29 : ℝ) / 400 * eta0)) * (n : ℝ) ^ (-(eta0 / 8)) := by
                  rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
                linear_combination wMaxConst * (1 + Real.log (n : ℝ)) * hpe
            _ ≤ 1 * ((1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) :=
                mul_le_mul_of_nonneg_right hsm_e4 (mul_nonneg (by linarith) hPwr_nn)
            _ ≤ (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right (by nlinarith) hPwr_nn
        linarith [hlin4, hP4, hp4]
      -- 3.3: `E[S_Ud] ≤ (2 + 2 * #shortDirections) * (1 + log n)^2 * n^(-eta0/8)`
      have hS_Ud : BernoulliDoobExposure.expectation p rev st.bits S_Ud ≤
          (2 + 2 * ((shortDirections cutoff0).card : ℝ)) *
            (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
        let S_Ud_short : ((sc₀ n).grid → Bool) → ℝ := fun x =>
          ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧
              ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then
            dlongInvW n r st.state w * dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u))
          else 0
        let S_Ud_old : ((sc₀ n).grid → Bool) → ℝ := fun x =>
          ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧
              ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then
            dlongInvW n r st.state w * dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u))
          else 0
        have hsplit_Ud : BernoulliDoobExposure.expectation p rev st.bits S_Ud ≤
            BernoulliDoobExposure.expectation p rev st.bits S_Ud_short +
            BernoulliDoobExposure.expectation p rev st.bits S_Ud_old := by
          rw [← dlong_expectation_add]
          unfold BernoulliDoobExposure.expectation
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left ?_ (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)
          dsimp only [S_Ud, S_Ud_short, S_Ud_old]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun w _ => ?_
          have hnn := mul_nonneg (dlongInvW_nonneg n r st.state (hshort r) hlong_nn w)
            (dlongU_nonneg n r st.state v w z (fun u => NibbleRoundDriftProbability.bit_nonneg (x u)))
          by_cases h1 : w ≠ z.val ∧ det v w z.val ≠ 0
          · rw [ite_eq_left h1]; unfold dlongD
            by_cases hs : ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
            · rw [ite_eq_left (Or.inl hs), mul_one, ite_eq_left ⟨h1.1, h1.2, hs⟩]
              exact le_add_of_nonneg_right (by split_ifs; exact hnn; exact le_rfl)
            · by_cases ho : ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
              · rw [ite_eq_left (Or.inr ho), mul_one, ite_eq_right (fun h => hs h.2.2),
                  ite_eq_left ⟨h1.1, h1.2, ho⟩, zero_add]
              · rw [ite_eq_right (not_or.mpr ⟨hs, ho⟩), mul_zero,
                  ite_eq_right (fun h => hs h.2.2), ite_eq_right (fun h => ho h.2.2), add_zero]
          · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩),
              ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), add_zero]
        have hshort_Ud := dlong_gap_S_Ud_short_le (z := z) hn1 hvG (hinc r) hinc_le (hshort r) hlong_nn
          hinv_le hG1_hit hrev_e1
        -- Old part via Event 5a
        have hold_Ud : BernoulliDoobExposure.expectation p rev st.bits S_Ud_old ≤
            2 * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
          let w5a := event5aWeight (sc₀ n) r st.state (aStar0 n) v z.val ((sc₀ n).rectangle m)
          have hpt5a : ∀ x : (sc₀ n).grid → Bool,
              S_Ud_old x ≤ ∑ u : (sc₀ n).grid, w5a u * PrefixBernoulli.bit (x u) := by
            intro x
            dsimp only [S_Ud_old, dlongU]
            have hswap : (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧
                  ∃ u' ∈ st.state.raw, u' ≠ w ∧ u' ≠ z.val ∧ det w z.val u' = 0 then
                dlongInvW n r st.state w *
                  ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧
                      u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0 then PrefixBernoulli.bit (x u) else 0
                else 0) =
                ∑ u : (sc₀ n).grid,
                  (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧
                      (∃ u' ∈ st.state.raw, u' ≠ w ∧ u' ≠ z.val ∧ det w z.val u' = 0) ∧
                      u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧
                      u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0 then
                    dlongInvW n r st.state w else 0) * PrefixBernoulli.bit (x u) := by
              trans ∑ w ∈ T, ∑ u : (sc₀ n).grid,
                  (if w ≠ z.val ∧ det v w z.val ≠ 0 ∧
                      (∃ u' ∈ st.state.raw, u' ≠ w ∧ u' ≠ z.val ∧ det w z.val u' = 0) ∧
                      u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧
                      u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0 then
                    dlongInvW n r st.state w else 0) * PrefixBernoulli.bit (x u)
              · refine Finset.sum_congr rfl fun w _ => ?_
                by_cases h1 : w ≠ z.val ∧ det v w z.val ≠ 0 ∧
                    ∃ u' ∈ st.state.raw, u' ≠ w ∧ u' ≠ z.val ∧ det w z.val u' = 0
                · rw [ite_eq_left h1, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  by_cases h2 : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧
                      u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0
                  · rw [ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2.1, h1.2.2, h2⟩]
                  · rw [ite_eq_right h2, mul_zero, ite_eq_right (fun h => h2 h.2.2.2), zero_mul]
                · rw [ite_eq_right h1]
                  exact (Finset.sum_eq_zero fun u _ => by
                    rw [ite_eq_right (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩), zero_mul]).symm
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
            rw [hswap]
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_
              (by cases x u <;> simp [PrefixBernoulli.bit])
            dsimp only [w5a]; unfold event5aWeight
            by_cases hu : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ u.val ≠ z.val ∧
                aStar0 n < stepSize v u.val
            · rw [ite_eq_left hu, ← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                (fun w _ _ => dlongInvW_nonneg n r st.state (hshort r) hlong_nn w)
              intro w hw
              obtain ⟨hwT, hwz, _, ⟨u', hu'R, hu'w, hu'z, hdu'⟩, _, _, huw, _, hdet⟩ := Finset.mem_filter.mp hw
              obtain ⟨hwO, hwv, _⟩ := Finset.mem_filter.mp hwT
              have ho_w := ((mem_openInRectangle _ _ _ _).mp hwO).2.2
              have hcardz : (witnesses st.state z.val w).card = 1 := by
                have hmem : u' ∈ witnesses st.state z.val w :=
                  Finset.mem_filter.mpr ⟨hu'R, hu'z, (det_cyclic_zero hdu').2.2.2.1⟩
                have hge1 : 1 ≤ (witnesses st.state z.val w).card := Finset.one_le_card.mpr ⟨u', hmem⟩
                have hle1 : (witnesses st.state z.val w).card ≤ 1 := by
                  by_contra! hgt
                  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
                  obtain ⟨haR, _, had⟩ := Finset.mem_filter.mp ha
                  obtain ⟨hbR, _, hbd⟩ := Finset.mem_filter.mp hb
                  have hdet_ab : det w a b = 0 :=
                    (det_collinear_trans hwz (by intro h; exact ho_w.1 (h ▸ haR))
                      (det_self_left w z.val) (det_cyclic_zero had).2.2.2.1).2
                      (det_cyclic_zero hbd).2.2.2.1
                  exact ho_w.2 a haR b hbR hab hdet_ab
                omega
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwO, hwz, hcardz⟩,
                hwv, huw.symm, (det_cyclic_zero hdet).2.2.1⟩
            · rw [ite_eq_right hu]
              refine (Finset.sum_eq_zero fun w hw => ite_eq_right fun h => hu ?_).le
              obtain ⟨_, hwv, hstep⟩ := Finset.mem_filter.mp hw
              have hst : stepSize v u.val = stepSize v w :=
                (NibbleGammaSystem.stepSize_eq_of_det_zero hwv.symm h.2.2.2.2.1.symm h.2.2.2.2.2.2.2).symm
              exact ⟨h.2.2.2.1, h.2.2.2.2.1, fun heq => h.2.2.2.2.2.2.1 (Subtype.ext heq), hst ▸ hstep⟩
          have hlin5a := (show BernoulliDoobExposure.expectation p rev st.bits S_Ud_old ≤
              BernoulliDoobExposure.expectation p rev st.bits (fun x => ∑ u, w5a u * PrefixBernoulli.bit (x u)) by
            unfold BernoulliDoobExposure.expectation
            exact Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hpt5a x) (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)).trans
            (expectation_linear_le_of_selected p rev P_rev st.bits w5a
              (event5aWeight_nonneg (sc₀ n) r st.state (aStar0 n) v z.val ((sc₀ n).rectangle m) (hshort r) hlong_nn)
              hp0 hPsel)
          have hP5a : (∑ u ∈ P_rev, w5a u) ≤ (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
            have heq : (∑ u ∈ P_rev, w5a u) = ∑ u ∈ rev, if st.bits u = true then w5a u else 0 := by
              rw [← Finset.sum_filter]
            rw [heq]; exact hrev_e5a
          have hp5a : (∑ u : (sc₀ n).grid, w5a u * p u) ≤
              (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
            have hcm : (∑ u : (sc₀ n).grid, w5a u * p u) =
                ∑ u : (sc₀ n).grid, p u * w5a u := Finset.sum_congr rfl fun _ _ => mul_comm _ _
            rw [hcm]
            have hm5a := he5a_m r hrR st.state hreach hP0 m hrm hmR hfg v hvG z.val hzG
            calc
              _ ≤ (sc₀ n).increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) := hm5a
              _ ≤ (n : ℝ) ^ (-(eta0 / 5)) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hinc_le (by linarith))
                    (Real.rpow_nonneg hn_pos.le _)
              _ = (1 + Real.log (n : ℝ)) * ((n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0))) := by ring
              _ ≤ (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
                  rw [← Real.rpow_add hn_pos]
                  exact mul_le_mul (by nlinarith) (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0]))
                    (Real.rpow_nonneg hn_pos.le _) (sq_nonneg _)
          linarith [hlin5a, hP5a, hp5a]
        have hsh_mul : 2 * ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (-(eta0 / 8)) ≤
            2 * ((shortDirections cutoff0).card : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
          have h1 : 2 * ((shortDirections cutoff0).card : ℝ) * 1 ≤
              2 * ((shortDirections cutoff0).card : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left h1log2 (mul_nonneg zero_le_two (Nat.cast_nonneg _))
          linarith [mul_le_mul_of_nonneg_right h1 hPwr_nn]
        linarith [hsplit_Ud, hshort_Ud, hold_Ud, hsh_mul]
      -- 3.4: `E[S_UV] ≤ 5 * n^(-eta0/8)` (4 from Event 6 via `conditional_event6_le_selected` + 1 from Event 5b+1)
      have hS_UV : BernoulliDoobExposure.expectation p rev st.bits S_UV ≤
          (4 + 1) * (n : ℝ) ^ (-(eta0 / 8)) := by
        let S_UV_long : ((sc₀ n).grid → Bool) → ℝ := fun x =>
          ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ aStar0 n < stepSize z.val w then
            dlongInvW n r st.state w *
              dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u)) *
              dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (x u))
          else 0
        let S_UV_med : ((sc₀ n).grid → Bool) → ℝ := fun x =>
          ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 ∧ stepSize z.val w ≤ aStar0 n then
            dlongInvW n r st.state w *
              dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u)) *
              dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (x u))
          else 0
        have hsplit_UV : BernoulliDoobExposure.expectation p rev st.bits S_UV =
            BernoulliDoobExposure.expectation p rev st.bits S_UV_long +
            BernoulliDoobExposure.expectation p rev st.bits S_UV_med := by
          rw [← dlong_expectation_add]
          congr 1; funext x
          dsimp only [S_UV, S_UV_long, S_UV_med]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases h1 : w ≠ z.val ∧ det v w z.val ≠ 0
          · by_cases hl : aStar0 n < stepSize z.val w
            · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2, hl⟩,
                ite_eq_right (fun h => not_le.mpr hl h.2.2), add_zero]
            · rw [ite_eq_left h1, ite_eq_right (fun h => hl h.2.2),
                ite_eq_left ⟨h1.1, h1.2, not_lt.mp hl⟩, zero_add]
          · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩),
              ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), add_zero]
        have hmed_UV := dlong_gap_S_UV_med_le hn1 hvG (hinc r) hinc_le (hshort r) hlong_nn
          hinv_le hG1_hit hrev_e1 hrev_e5b (he5b_m r hrR st.state hreach hP0 z.val hzG) hsm_e5b
        -- Long part via `conditional_event6_le_selected`
        have hlong_UV : BernoulliDoobExposure.expectation p rev st.bits S_UV_long ≤
            4 * (n : ℝ) ^ (-(eta0 / 8)) := by
          let mat := event6Matrix (sc₀ n) r st.state (aStar0 n) v z.val ((sc₀ n).rectangle m)
          have hpt6 : ∀ x : (sc₀ n).grid → Bool,
              S_UV_long x ≤ GammaMinusOneTail.quadScore mat x := by
            intro x
            let S := T.filter (fun w => w ≠ z.val ∧ det v w z.val ≠ 0 ∧ aStar0 n < stepSize z.val w)
            dsimp only [S_UV_long]
            rw [← Finset.sum_filter]
            change (∑ w ∈ S, dlongInvW n r st.state w *
              dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u)) *
              dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (x u))) ≤ _
            have hswap : (∑ w ∈ S, dlongInvW n r st.state w *
                  dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u)) *
                  dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (x u))) =
                ∑ u : (sc₀ n).grid, ∑ z' : (sc₀ n).grid,
                  (∑ w ∈ S,
                    if u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0 ∧
                        z'.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ≠ v ∧ z'.val ≠ w ∧ z' ≠ z ∧ det w z.val z'.val = 0
                    then dlongInvW n r st.state w else 0) * (PrefixBernoulli.bit (x u) * PrefixBernoulli.bit (x z')) := by
              trans ∑ w ∈ S, ∑ u : (sc₀ n).grid, ∑ z' : (sc₀ n).grid,
                  (if u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0 ∧
                      z'.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ≠ v ∧ z'.val ≠ w ∧ z' ≠ z ∧ det w z.val z'.val = 0
                  then dlongInvW n r st.state w else 0) * (PrefixBernoulli.bit (x u) * PrefixBernoulli.bit (x z'))
              · refine Finset.sum_congr rfl fun w _ => ?_
                unfold dlongU dlongV
                rw [mul_assoc]
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z' _ => ?_
                by_cases h1 : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0 <;>
                by_cases h2 : z'.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ≠ v ∧ z'.val ≠ w ∧ z' ≠ z ∧ det w z.val z'.val = 0 <;>
                  simp [h1, h2] <;> ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun z' _ => (Finset.sum_mul _ _ _).symm
            rw [hswap]; unfold GammaMinusOneTail.quadScore
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun z' _ => ?_
            rw [mul_assoc (mat u z')]
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg
              (NibbleRoundDriftProbability.bit_nonneg (x u))
              (NibbleRoundDriftProbability.bit_nonneg (x z')))
            dsimp only [mat]; unfold event6Matrix
            by_cases hcond : u.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ z'.val ∧ u.val ≠ v ∧ u.val ≠ z.val ∧ z'.val ≠ v ∧ z'.val ≠ z.val ∧
                aStar0 n < stepSize v u.val ∧ aStar0 n < stepSize z.val z'.val ∧ det v u.val z'.val ≠ 0
            · rw [ite_eq_left hcond, ← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                (fun w _ _ => dlongInvW_nonneg n r st.state (hshort r) hlong_nn w)
              intro w hw
              obtain ⟨hwS, _, _, huw, _, hdu, _, _, hz'w, _, hdz'⟩ := Finset.mem_filter.mp hw
              obtain ⟨hwT, hwz, _, _⟩ := Finset.mem_filter.mp hwS
              obtain ⟨hwO, hwv, _⟩ := Finset.mem_filter.mp hwT
              exact Finset.mem_filter.mpr ⟨hwO, hwv, huw.symm, hwz, hz'w.symm,
                (det_cyclic_zero hdu).2.2.1, (det_cyclic_zero hdz').1⟩
            · rw [ite_eq_right hcond]
              refine (Finset.sum_eq_zero fun w hwS => ite_eq_right fun h => hcond ?_).le
              obtain ⟨hwT, hwz, hwdet, hwstepz⟩ := Finset.mem_filter.mp hwS
              obtain ⟨_, hwv, hwstepv⟩ := Finset.mem_filter.mp hwT
              obtain ⟨huC, huv, huw, huz, hdu, hz'C, hz'v, hz'w, hz'z, hdz'⟩ := h
              have hnc := not_collinear_of_lines_distinct hwv.symm hwdet hdu huv huw hdz'
                (fun heq => hz'z (Subtype.ext heq)) hz'w
              have hstv : stepSize v u.val = stepSize v w :=
                (NibbleGammaSystem.stepSize_eq_of_det_zero hwv.symm huv.symm hdu).symm
              have hstz : stepSize z.val z'.val = stepSize z.val w :=
                (NibbleGammaSystem.stepSize_eq_of_det_zero hwz.symm (fun heq => hz'z (Subtype.ext heq.symm))
                  (det_cyclic_zero hdz').2.2.2.1).symm
              exact ⟨huC, hz'C, hnc.1, huv, fun heq => huz (Subtype.ext heq), hz'v,
                fun heq => hz'z (Subtype.ext heq), hstv ▸ hwstepv, hstz ▸ hwstepz, hnc.2.2⟩
          have hcond6 := (show BernoulliDoobExposure.expectation p rev st.bits S_UV_long ≤
              BernoulliDoobExposure.expectation p rev st.bits
                (fun y => if True then GammaMinusOneTail.quadScore mat y else 0) by
            unfold BernoulliDoobExposure.expectation
            exact Finset.sum_le_sum fun x _ => by
              dsimp only; rw [ite_eq_left trivial]
              exact mul_le_mul_of_nonneg_left (hpt6 x) (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)).trans
            (conditional_event6_le_selected (sc₀ n) r st.state (aStar0 n) v z.val ((sc₀ n).rectangle m)
              rev P_rev st.bits (fun _ => True) (hinc r) (hshort r) hlong_nn hPsel)
          let picked : (sc₀ n).grid → ℝ := fun u => if u ∈ P_rev then 1 else 0
          -- 1) `quadratic mat picked ≤ n^(-eta0/8)` from `hrev_e6`
          have h6_PP : quadratic mat picked ≤ (n : ℝ) ^ (-(eta0 / 8)) := by
            have heq : quadratic mat picked =
                GammaMinusOneTail.quadScore mat (fun u => decide (u ∈ rev ∧ st.bits u = true)) := by
              unfold quadratic GammaMinusOneTail.quadScore
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z' _ => ?_
              have hp_eq (a : (sc₀ n).grid) : picked a =
                  PrefixBernoulli.bit (decide (a ∈ rev ∧ st.bits a = true)) := by
                by_cases ha : a ∈ rev ∧ st.bits a = true
                · have haP : a ∈ P_rev := Finset.mem_filter.mpr ha
                  simp [picked, haP, ha, PrefixBernoulli.bit]
                · have haP : a ∉ P_rev := fun h => ha (Finset.mem_filter.mp h)
                  simp [picked, haP, ha, PrefixBernoulli.bit]
              rw [hp_eq u, hp_eq z', mul_assoc]
            rw [heq]; exact hrev_e6
          -- 2) Mixed term 1: `∑ u ∈ P_rev, ∑ z', mat u z' * p z' ≤ n^(-eta0/8)` via `hrev_e3v` + `hlong_line`
          have h6_row : ∀ u : (sc₀ n).grid,
              (∑ z' : (sc₀ n).grid, mat u z' * p z') ≤
                ((sc₀ n).increment r * (n : ℝ) ^ (-(eta0 / 8))) *
                  dlongEvent3LongWeight n r m st.state v u := by
            intro u
            dsimp only [mat]; unfold event6Matrix dlongEvent3LongWeight
            by_cases hu : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ aStar0 n < stepSize v u.val
            · rw [ite_eq_left hu, Finset.mul_sum]
              let O_vu := (openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle m)).filter
                (fun w => w ≠ v ∧ w ≠ u.val ∧ det v u.val w = 0)
              have hle_sw : (∑ z' : (sc₀ n).grid,
                    (if u.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ∈ candidates (sc₀ n) r st.state ∧
                        u.val ≠ z'.val ∧ u.val ≠ v ∧ u.val ≠ z.val ∧ z'.val ≠ v ∧ z'.val ≠ z.val ∧
                        aStar0 n < stepSize v u.val ∧ aStar0 n < stepSize z.val z'.val ∧
                        det v u.val z'.val ≠ 0 then
                      ∑ w ∈ (openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle m)).filter (fun w =>
                          w ≠ v ∧ w ≠ u.val ∧ w ≠ z.val ∧ w ≠ z'.val ∧
                          det v u.val w = 0 ∧ det z.val z'.val w = 0), dlongInvW n r st.state w
                    else 0) * p z') ≤
                  ∑ w ∈ O_vu, dlongInvW n r st.state w *
                    ∑ z' ∈ (candidates (sc₀ n) r st.state).filter
                        (fun z' => z' ≠ z.val ∧ z' ≠ w ∧ aStar0 n < stepSize z.val w ∧ det z.val w z' = 0),
                      sampling (sc₀ n) r st.state z' := by
                have h1 : (∑ z' : (sc₀ n).grid,
                      (if u.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ∈ candidates (sc₀ n) r st.state ∧
                          u.val ≠ z'.val ∧ u.val ≠ v ∧ u.val ≠ z.val ∧ z'.val ≠ v ∧ z'.val ≠ z.val ∧
                          aStar0 n < stepSize v u.val ∧ aStar0 n < stepSize z.val z'.val ∧
                          det v u.val z'.val ≠ 0 then
                        ∑ w ∈ (openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle m)).filter (fun w =>
                            w ≠ v ∧ w ≠ u.val ∧ w ≠ z.val ∧ w ≠ z'.val ∧
                            det v u.val w = 0 ∧ det z.val z'.val w = 0), dlongInvW n r st.state w
                      else 0) * p z') ≤
                    ∑ z' : (sc₀ n).grid, ∑ w ∈ O_vu,
                      if z'.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ≠ z.val ∧ z'.val ≠ w ∧
                          aStar0 n < stepSize z.val w ∧ det z.val w z'.val = 0 then
                        dlongInvW n r st.state w * sampling (sc₀ n) r st.state z'.val else 0 := by
                  refine Finset.sum_le_sum fun z' _ => ?_
                  split_ifs with hc
                  · rw [Finset.sum_mul, ← Finset.sum_filter]
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                      (fun w _ _ => mul_nonneg (dlongInvW_nonneg n r st.state (hshort r) hlong_nn w) (hp0 z'))
                    intro w hw
                    obtain ⟨hwO, hwv, hwu, hwz, hwz', hdv, hdz⟩ := Finset.mem_filter.mp hw
                    have hst : stepSize z.val w = stepSize z.val z'.val :=
                      (NibbleGammaSystem.stepSize_eq_of_det_zero hc.2.2.2.2.2.2.1.symm hwz.symm hdz).symm
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwO, hwv, hwu, hdv⟩,
                      hc.2.1, hc.2.2.2.2.2.2.1, hwz'.symm, hst ▸ hc.2.2.2.2.2.2.2.2.1,
                      (det_cyclic_zero hdz).2.2.1⟩
                  · rw [zero_mul]
                    exact Finset.sum_nonneg fun w _ => by
                      split_ifs; exact mul_nonneg (dlongInvW_nonneg n r st.state (hshort r) hlong_nn w) (hp0 z'); exact le_rfl
                refine h1.trans_eq ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.mul_sum, Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
                rw [Finset.sum_attach ((sc₀ n).grid) (fun z' =>
                  if z' ∈ candidates (sc₀ n) r st.state ∧ z' ≠ z.val ∧ z' ≠ w ∧
                      aStar0 n < stepSize z.val w ∧ det z.val w z' = 0 then
                    dlongInvW n r st.state w * sampling (sc₀ n) r st.state z' else 0)]
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext z'; simp only [Finset.mem_filter]
                constructor
                · rintro ⟨_, h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
                · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨((mem_candidates_iff _ _ _ _).mp h1).1, h1, h2, h3, h4, h5⟩
              refine hle_sw.trans (Finset.sum_le_sum fun w hw => ?_)
              rw [mul_comm (dlongInvW n r st.state w)]
              refine mul_le_mul_of_nonneg_right ?_ (dlongInvW_nonneg n r st.state (hshort r) hlong_nn w)
              by_cases hst : aStar0 n < stepSize z.val w
              · have hwG : w ∈ RawNibbleTarget.grid n :=
                  hgrid ▸ ((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw).1).1
                have hsub_z : (candidates (sc₀ n) r st.state).filter
                    (fun z' => z' ≠ z.val ∧ z' ≠ w ∧ aStar0 n < stepSize z.val w ∧ det z.val w z' = 0) ⊆
                    (candidates (sc₀ n) r st.state).filter (fun z' => z' ≠ z.val ∧ z' ≠ w ∧ det z.val w z' = 0) :=
                  fun z' hz' => by
                    obtain ⟨h1, h2, h3, _, h5⟩ := Finset.mem_filter.mp hz'
                    exact Finset.mem_filter.mpr ⟨h1, h2, h3, h5⟩
                exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_z fun z' _ _ =>
                  sampling_nonneg (sc₀ n) r st.state z' (hinc r) (hshort r z') (hlong_nn z')).trans
                  (hlong_line r st.state hP0 hlong_nn z.val w hzG hwG hst)
              · have hemp : (candidates (sc₀ n) r st.state).filter
                    (fun z' => z' ≠ z.val ∧ z' ≠ w ∧ aStar0 n < stepSize z.val w ∧ det z.val w z' = 0) = ∅ :=
                  Finset.eq_empty_iff_forall_notMem.mpr fun z' hz' => hst (Finset.mem_filter.mp hz').2.2.2.1
                rw [hemp, Finset.sum_empty]
                exact mul_nonneg (hinc r) hPwr_nn
            · rw [ite_eq_right hu, mul_zero]
              refine (Finset.sum_eq_zero fun z' _ => ?_).le
              rw [ite_eq_right (fun h => hu ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1⟩), zero_mul]
          -- 3) Mixed term 2 (column): symmetric, using `dlongEvent3LongWeight ... z.val`
          have h6_col : ∀ z' : (sc₀ n).grid,
              (∑ u : (sc₀ n).grid, p u * mat u z') ≤
                ((sc₀ n).increment r * (n : ℝ) ^ (-(eta0 / 8))) *
                  dlongEvent3LongWeight n r m st.state z.val z' := by
            intro z'
            dsimp only [mat]; unfold event6Matrix dlongEvent3LongWeight
            by_cases hz' : z'.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ≠ z.val ∧ aStar0 n < stepSize z.val z'.val
            · rw [ite_eq_left hz', Finset.mul_sum]
              let O_zz' := (openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle m)).filter
                (fun w => w ≠ z.val ∧ w ≠ z'.val ∧ det z.val z'.val w = 0)
              have hle_sw : (∑ u : (sc₀ n).grid, p u *
                    (if u.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ∈ candidates (sc₀ n) r st.state ∧
                        u.val ≠ z'.val ∧ u.val ≠ v ∧ u.val ≠ z.val ∧ z'.val ≠ v ∧ z'.val ≠ z.val ∧
                        aStar0 n < stepSize v u.val ∧ aStar0 n < stepSize z.val z'.val ∧
                        det v u.val z'.val ≠ 0 then
                      ∑ w ∈ (openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle m)).filter (fun w =>
                          w ≠ v ∧ w ≠ u.val ∧ w ≠ z.val ∧ w ≠ z'.val ∧
                          det v u.val w = 0 ∧ det z.val z'.val w = 0), dlongInvW n r st.state w
                    else 0)) ≤
                  ∑ w ∈ O_zz', dlongInvW n r st.state w *
                    ∑ u ∈ (candidates (sc₀ n) r st.state).filter
                        (fun u => u ≠ v ∧ u ≠ w ∧ aStar0 n < stepSize v w ∧ det v w u = 0),
                      sampling (sc₀ n) r st.state u := by
                have h1 : (∑ u : (sc₀ n).grid, p u *
                      (if u.val ∈ candidates (sc₀ n) r st.state ∧ z'.val ∈ candidates (sc₀ n) r st.state ∧
                          u.val ≠ z'.val ∧ u.val ≠ v ∧ u.val ≠ z.val ∧ z'.val ≠ v ∧ z'.val ≠ z.val ∧
                          aStar0 n < stepSize v u.val ∧ aStar0 n < stepSize z.val z'.val ∧
                          det v u.val z'.val ≠ 0 then
                        ∑ w ∈ (openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle m)).filter (fun w =>
                            w ≠ v ∧ w ≠ u.val ∧ w ≠ z.val ∧ w ≠ z'.val ∧
                            det v u.val w = 0 ∧ det z.val z'.val w = 0), dlongInvW n r st.state w
                      else 0)) ≤
                    ∑ u : (sc₀ n).grid, ∑ w ∈ O_zz',
                      if u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ u.val ≠ w ∧
                          aStar0 n < stepSize v w ∧ det v w u.val = 0 then
                        dlongInvW n r st.state w * sampling (sc₀ n) r st.state u.val else 0 := by
                  refine Finset.sum_le_sum fun u _ => ?_
                  split_ifs with hc
                  · rw [Finset.mul_sum, ← Finset.sum_filter]
                    refine (Finset.sum_congr rfl fun w _ => mul_comm _ _).le.trans
                      (Finset.sum_le_sum_of_subset_of_nonneg ?_
                        (fun w _ _ => mul_nonneg (dlongInvW_nonneg n r st.state (hshort r) hlong_nn w) (hp0 u)))
                    intro w hw
                    obtain ⟨hwO, hwv, hwu, hwz, hwz', hdv, hdz⟩ := Finset.mem_filter.mp hw
                    have hst : stepSize v w = stepSize v u.val :=
                      (NibbleGammaSystem.stepSize_eq_of_det_zero hc.2.2.2.1.symm hwv.symm hdv).symm
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwO, hwz, hwz', hdz⟩,
                      hc.1, hc.2.2.2.1, hwu.symm, hst ▸ hc.2.2.2.2.2.2.2.1,
                      (det_cyclic_zero hdv).2.2.1⟩
                  · rw [mul_zero]
                    exact Finset.sum_nonneg fun w _ => by
                      split_ifs; exact mul_nonneg (dlongInvW_nonneg n r st.state (hshort r) hlong_nn w) (hp0 u); exact le_rfl
                refine h1.trans_eq ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.mul_sum, Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
                rw [Finset.sum_attach ((sc₀ n).grid) (fun u =>
                  if u ∈ candidates (sc₀ n) r st.state ∧ u ≠ v ∧ u ≠ w ∧
                      aStar0 n < stepSize v w ∧ det v w u = 0 then
                    dlongInvW n r st.state w * sampling (sc₀ n) r st.state u else 0)]
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext u; simp only [Finset.mem_filter]
                constructor
                · rintro ⟨_, h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
                · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨((mem_candidates_iff _ _ _ _).mp h1).1, h1, h2, h3, h4, h5⟩
              refine hle_sw.trans (Finset.sum_le_sum fun w hw => ?_)
              rw [mul_comm (dlongInvW n r st.state w)]
              refine mul_le_mul_of_nonneg_right ?_ (dlongInvW_nonneg n r st.state (hshort r) hlong_nn w)
              by_cases hst : aStar0 n < stepSize v w
              · have hwG : w ∈ RawNibbleTarget.grid n :=
                  hgrid ▸ ((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw).1).1
                have hsub_u : (candidates (sc₀ n) r st.state).filter
                    (fun u => u ≠ v ∧ u ≠ w ∧ aStar0 n < stepSize v w ∧ det v w u = 0) ⊆
                    (candidates (sc₀ n) r st.state).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0) :=
                  fun u hu => by
                    obtain ⟨h1, h2, h3, _, h5⟩ := Finset.mem_filter.mp hu
                    exact Finset.mem_filter.mpr ⟨h1, h2, h3, h5⟩
                exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun u _ _ =>
                  sampling_nonneg (sc₀ n) r st.state u (hinc r) (hshort r u) (hlong_nn u)).trans
                  (hlong_line r st.state hP0 hlong_nn v w hvG hwG hst)
              · have hemp : (candidates (sc₀ n) r st.state).filter
                    (fun u => u ≠ v ∧ u ≠ w ∧ aStar0 n < stepSize v w ∧ det v w u = 0) = ∅ :=
                  Finset.eq_empty_iff_forall_notMem.mpr fun u hu => hst (Finset.mem_filter.mp hu).2.2.2.1
                rw [hemp, Finset.sum_empty]
                exact mul_nonneg (hinc r) hPwr_nn
            · rw [ite_eq_right hz', mul_zero]
              refine (Finset.sum_eq_zero fun u _ => ?_).le
              rw [ite_eq_right (fun h => hz' ⟨h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩), mul_zero]
          have h6_mix : (∑ i : (sc₀ n).grid, ∑ j : (sc₀ n).grid,
                mat i j * (picked i * p j + p i * picked j)) ≤ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
            have hrew : (∑ i : (sc₀ n).grid, ∑ j : (sc₀ n).grid,
                  mat i j * (picked i * p j + p i * picked j)) =
                (∑ i ∈ P_rev, ∑ j : (sc₀ n).grid, mat i j * p j) +
                (∑ j ∈ P_rev, ∑ i : (sc₀ n).grid, p i * mat i j) := by
              simp only [mul_add, Finset.sum_add_distrib]
              congr 1
              · simp_rw [show ∀ i j, mat i j * (picked i * p j) = picked i * (mat i j * p j) from
                  fun _ _ => by ring, ← Finset.mul_sum]
                simp only [picked, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
                  Finset.filter_mem_eq_inter, Finset.univ_inter]
              · rw [Finset.sum_comm]
                simp_rw [show ∀ i j, mat i j * (p i * picked j) = picked j * (p i * mat i j) from
                  fun _ _ => by ring, ← Finset.mul_sum]
                simp only [picked, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
                  Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [hrew]
            have hpart1 : (∑ i ∈ P_rev, ∑ j : (sc₀ n).grid, mat i j * p j) ≤ (n : ℝ) ^ (-(eta0 / 8)) := by
              refine (Finset.sum_le_sum fun i _ => h6_row i).trans ?_
              rw [← Finset.mul_sum]
              have heq : (∑ i ∈ P_rev, dlongEvent3LongWeight n r m st.state v i) =
                  ∑ i ∈ rev, if st.bits i = true then dlongEvent3LongWeight n r m st.state v i else 0 := by
                rw [← Finset.sum_filter]
              rw [heq]
              calc
                _ ≤ ((sc₀ n).increment r * (n : ℝ) ^ (-(eta0 / 8))) * dlongEvent3Thresh n :=
                    mul_le_mul_of_nonneg_left hrev_e3v (mul_nonneg (hinc r) hPwr_nn)
                _ ≤ ((n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (-(eta0 / 8))) * (1 + Real.log (n : ℝ)) ^ 2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinc_le hPwr_nn) (sq_nonneg _)
                _ = ((1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 5))) * (n : ℝ) ^ (-(eta0 / 8)) := by ring
                _ ≤ 1 * (n : ℝ) ^ (-(eta0 / 8)) := mul_le_mul_of_nonneg_right hsm_e3 hPwr_nn
                _ = _ := one_mul _
            have hpart2 : (∑ j ∈ P_rev, ∑ i : (sc₀ n).grid, p i * mat i j) ≤ (n : ℝ) ^ (-(eta0 / 8)) := by
              refine (Finset.sum_le_sum fun j _ => h6_col j).trans ?_
              rw [← Finset.mul_sum]
              have heq : (∑ j ∈ P_rev, dlongEvent3LongWeight n r m st.state z.val j) =
                  ∑ j ∈ rev, if st.bits j = true then dlongEvent3LongWeight n r m st.state z.val j else 0 := by
                rw [← Finset.sum_filter]
              rw [heq]
              calc
                _ ≤ ((sc₀ n).increment r * (n : ℝ) ^ (-(eta0 / 8))) * dlongEvent3Thresh n :=
                    mul_le_mul_of_nonneg_left hrev_e3z (mul_nonneg (hinc r) hPwr_nn)
                _ ≤ ((n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (-(eta0 / 8))) * (1 + Real.log (n : ℝ)) ^ 2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinc_le hPwr_nn) (sq_nonneg _)
                _ = ((1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 5))) * (n : ℝ) ^ (-(eta0 / 8)) := by ring
                _ ≤ 1 * (n : ℝ) ^ (-(eta0 / 8)) := mul_le_mul_of_nonneg_right hsm_e3 hPwr_nn
                _ = _ := one_mul _
            linarith
          -- 4) `quadratic mat p ≤ n^(-eta0/8)` via `h6_row` + `dlong_event3Long_mean_le`
          have h6_pp : quadratic mat p ≤ (n : ℝ) ^ (-(eta0 / 8)) := by
            unfold quadratic
            have hrew : (∑ i : (sc₀ n).grid, ∑ j : (sc₀ n).grid, mat i j * (p i * p j)) =
                ∑ i : (sc₀ n).grid, p i * ∑ j : (sc₀ n).grid, mat i j * p j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            rw [hrew]
            have hle1 : (∑ i : (sc₀ n).grid, p i * ∑ j : (sc₀ n).grid, mat i j * p j) ≤
                ((sc₀ n).increment r * (n : ℝ) ^ (-(eta0 / 8))) *
                  ∑ i : (sc₀ n).grid, p i * dlongEvent3LongWeight n r m st.state v i := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ => ?_
              have h := mul_le_mul_of_nonneg_left (h6_row i) (hp0 i)
              linarith
            have hmean3 : (∑ i : (sc₀ n).grid, p i * dlongEvent3LongWeight n r m st.state v i) ≤
                17 * (sc₀ n).increment r * (1 + Real.log (n : ℝ)) := by
              -- Direct swap to `he6_Qv`
              have hswap : (∑ u : (sc₀ n).grid, p u * dlongEvent3LongWeight n r m st.state v u) ≤
                  ∑ w ∈ (openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle m)).filter
                      (fun w => w ≠ v ∧ aStar0 n < stepSize v w),
                    (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state w)) *
                      ∑ u ∈ (candidates (sc₀ n) r st.state).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0),
                        sampling (sc₀ n) r st.state u := by
                let O := openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle m)
                have h1 : (∑ u : (sc₀ n).grid, p u * dlongEvent3LongWeight n r m st.state v u) =
                    ∑ u : (sc₀ n).grid, ∑ w ∈ O,
                      if u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ aStar0 n < stepSize v u.val ∧
                          w ≠ v ∧ w ≠ u.val ∧ det v u.val w = 0 then
                        sampling (sc₀ n) r st.state u.val * dlongInvW n r st.state w
                      else 0 := by
                  refine Finset.sum_congr rfl fun u _ => ?_
                  unfold dlongEvent3LongWeight
                  by_cases hu : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ aStar0 n < stepSize v u.val
                  · rw [ite_eq_left hu, Finset.mul_sum, Finset.sum_filter]
                    refine Finset.sum_congr rfl fun w _ => ?_
                    by_cases hw : w ≠ v ∧ w ≠ u.val ∧ det v u.val w = 0
                    · rw [ite_eq_left hw, ite_eq_left ⟨hu.1, hu.2.1, hu.2.2, hw⟩]; rfl
                    · rw [ite_eq_right hw, ite_eq_right (fun h => hw h.2.2.2)]
                  · rw [ite_eq_right hu, mul_zero]
                    exact (Finset.sum_eq_zero fun w _ => ite_eq_right fun h => hu ⟨h.1, h.2.1, h.2.2.1⟩).symm
                rw [h1, Finset.sum_comm, Finset.sum_filter]
                refine Finset.sum_le_sum fun w _ => ?_
                by_cases hw : w ≠ v ∧ aStar0 n < stepSize v w
                · rw [ite_eq_left hw, Finset.mul_sum]
                  have hterm : (∑ u : (sc₀ n).grid,
                        if u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ aStar0 n < stepSize v u.val ∧
                            w ≠ v ∧ w ≠ u.val ∧ det v u.val w = 0 then
                          sampling (sc₀ n) r st.state u.val * dlongInvW n r st.state w
                        else 0) =
                      ∑ u : (sc₀ n).grid,
                        if u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ u.val ≠ w ∧ det v w u.val = 0 then
                          dlongInvW n r st.state w * sampling (sc₀ n) r st.state u.val
                        else 0 := by
                    refine Finset.sum_congr rfl fun u _ => ?_
                    have hiff : (u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ aStar0 n < stepSize v u.val ∧
                        w ≠ v ∧ w ≠ u.val ∧ det v u.val w = 0) ↔
                        (u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ u.val ≠ w ∧ det v w u.val = 0) := by
                      constructor
                      · rintro ⟨h1, h2, _, _, h5, h6⟩
                        exact ⟨h1, h2, h5.symm, (det_cyclic_zero h6).2.2.1⟩
                      · rintro ⟨h1, h2, h3, h4⟩
                        have hst : stepSize v u.val = stepSize v w :=
                          (NibbleGammaSystem.stepSize_eq_of_det_zero hw.1.symm h2.symm h4).symm
                        exact ⟨h1, h2, hst ▸ hw.2, hw.1, h3.symm, (det_cyclic_zero h4).2.2.1⟩
                    exact if_congr hiff (mul_comm _ _) rfl
                  rw [hterm, Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
                  rw [Finset.sum_attach ((sc₀ n).grid) (fun u =>
                    if u ∈ candidates (sc₀ n) r st.state ∧ u ≠ v ∧ u ≠ w ∧ det v w u = 0 then
                      dlongInvW n r st.state w * sampling (sc₀ n) r st.state u else 0)]
                  rw [← Finset.sum_filter]
                  refine (Finset.sum_congr ?_ fun _ _ => rfl).le
                  ext u; simp only [Finset.mem_filter]
                  constructor
                  · rintro ⟨_, h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
                  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨((mem_candidates_iff _ _ _ _).mp h1).1, h1, h2, h3, h4⟩
                · rw [ite_eq_right hw]
                  refine (Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hw ?_).le
                  have hst : stepSize v w = stepSize v u.val :=
                    (NibbleGammaSystem.stepSize_eq_of_det_zero h.2.1.symm h.2.2.2.1.symm h.2.2.2.2.2).symm
                  exact ⟨h.2.2.2.1, hst ▸ h.2.2.1⟩
              exact hswap.trans (he6_Qv r hrR st.state hreach hP0 m hrm hmR v hv_act)
            refine hle1.trans ?_
            calc
              _ ≤ ((sc₀ n).increment r * (n : ℝ) ^ (-(eta0 / 8))) *
                    (17 * (sc₀ n).increment r * (1 + Real.log (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left hmean3 (mul_nonneg (hinc r) hPwr_nn)
              _ ≤ ((n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (-(eta0 / 8))) *
                    (17 * (n : ℝ) ^ (-(eta0 / 5)) * (1 + Real.log (n : ℝ))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hinc_le hPwr_nn)
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinc_le (by norm_num)) (by linarith))
                    (mul_nonneg (mul_nonneg (by norm_num) (hinc r)) (by linarith))
                    (mul_nonneg (Real.rpow_nonneg hn_pos.le _) hPwr_nn)
              _ = (17 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(2 * eta0 / 5))) * (n : ℝ) ^ (-(eta0 / 8)) := by
                  have hp2 : (n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (-(eta0 / 5)) = (n : ℝ) ^ (-(2 * eta0 / 5)) := by
                    rw [← Real.rpow_add hn_pos]; congr 1; ring
                  linear_combination 17 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) * hp2
              _ ≤ 1 * (n : ℝ) ^ (-(eta0 / 8)) := mul_le_mul_of_nonneg_right hsm_e6p hPwr_nn
              _ = _ := one_mul _
          linarith [hcond6, h6_PP, h6_mix, h6_pp]
        linarith [hsplit_UV, hlong_UV, hmed_UV]
      -- Combine all bounds into `CM_dlong * (1 + log n)^2 * n^(-eta0/8)`
      have htot : (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) +
          (if z.val ∈ T then dlongInvW n r st.state z.val else 0) +
          BernoulliDoobExposure.expectation p rev st.bits
            (fun x => ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
              dlongInvW n r st.state w *
                (dlongB st.state v w + dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (x u))) *
                (dlongD st.state w z.val + dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (x u)))
            else 0) ≤
          (1 + 1 + (1 + ((shortDirections cutoff0).card : ℝ)) + 2 + 2 +
            2 * ((shortDirections cutoff0).card : ℝ) + 4 + 1) *
            (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
        have hlift (c : ℝ) (hc : 0 ≤ c) :
            c * (n : ℝ) ^ (-(eta0 / 8)) ≤ c * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1log2 hc) hPwr_nn
          linarith
        have h1' := hB1.trans (by simpa only [one_mul] using hlift 1 zero_le_one)
        have h2' := hB2.trans (by simpa only [one_mul] using hlift 1 zero_le_one)
        have h3' := hS_bd.trans (hlift _ (by linarith [Nat.cast_nonneg (α := ℝ) (shortDirections cutoff0).card]))
        have h6' := hS_UV.trans (hlift _ (by norm_num))
        rw [hB3_split]
        linarith [h1', h2', h3', hS_bV, hS_Ud, h6']
      have hfinal := habs.trans (hexp_pt.trans (mul_le_mul_of_nonneg_left htot hcoeff_nn))
      have hC_le : coeff * (1 + 1 + (1 + ((shortDirections cutoff0).card : ℝ)) + 2 + 2 +
            2 * ((shortDirections cutoff0).card : ℝ) + 4 + 1) ≤ CM_dlong := by
        unfold CM_dlong; dsimp only [coeff]; linarith
      refine hfinal.trans ?_
      have hrew : coeff * ((1 + 1 + (1 + ((shortDirections cutoff0).card : ℝ)) + 2 + 2 +
            2 * ((shortDirections cutoff0).card : ℝ) + 4 + 1) *
            (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8))) =
          (coeff * (1 + 1 + (1 + ((shortDirections cutoff0).card : ℝ)) + 2 + 2 +
            2 * ((shortDirections cutoff0).card : ℝ) + 4 + 1)) *
            ((1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8))) := by ring
      rw [hrew, mul_assoc CM_dlong]
      exact mul_le_mul_of_nonneg_right hC_le (mul_nonneg (sq_nonneg _) hPwr_nn)
    · have hzero : (fun x => dlongScore n m v r st.state (Function.update x z true) -
          dlongScore n m v r st.state (Function.update x z false)) = fun _ => 0 := by
        funext x; unfold dlongScore
        rw [dlongObservable_flip_noncandidate n m r st.state v x z hzC, sub_self]
      rw [hzero, dlong_expectation_const p rev st.bits 0, abs_zero]
      exact hcm_nn

/-- Active one-bit Doob gap bound `≤ M_dlong CM_dlong n`. -/
theorem dlong_active_gap_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ m, t + 1 ≤ m → m < R₀ n →
      ∀ v ∈ RawNibbleTarget.grid n,
        ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k),
        ∀ r (st : ExposureState (sc₀ n)) jstep, jstep < k →
          dlongActive n t m v order hk (k * r + jstep) st = true →
          |BernoulliDoobExposure.gap (roundProbs (sc₀ n) r st.state)
            (revealed order (k * r + jstep)) st.bits (coordinate order hk (k * r + jstep))
            (dlongScore n m v r st.state)| ≤ M_dlong CM_dlong n := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), dlong_active_gap_sharp_le] with n hn1 hsharp
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  intro t ht m htm hmR v hvG k order hk r st jstep hjk hact
  refine (hsharp t ht m htm hmR v hvG k order hk r st jstep hjk hact).trans ?_
  unfold M_dlong M_qlong
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0]))
    (mul_nonneg CM_dlong_pos.le (sq_nonneg _))

end DlongFlipAndGapBounds

end NibbleDlongJumpBounds
