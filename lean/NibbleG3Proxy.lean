import NibbleG3LineFactor

/-! One-sided upper proxy for `medLineObservable` and its deterministic one-step
conditional drift upper bound. Because `medActualVertex ≤ medVertexProxy` holds
pointwise for every `bits`, fresh witnesses and self-draws only reduce the observable
and drop out of the one-sided drift completely. -/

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
open NibbleG3UpperBridge NibbleG3Observable NibbleG3LineFactor
open NibbleOverlapFactors NibbleDirectionIndependence
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine PrefixBernoulli Filter
open scoped BigOperators Classical Topology

namespace NibbleG3Proxy

private theorem schedule_grid_eq (p : Plan) : (schedule p).grid = p.grid := rfl
private theorem schedule_longDirection_eq (p : Plan) (w z : Point) :
    (schedule p).longDirection w z = (p.cutoff < stepSize w z) := rfl

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst

/-! ### Actual per-vertex contribution and upper proxy -/

/-- The actual post-transition per-vertex contribution to `medLineObservable`,
scaled by `compensator sc r st w / medLineGamma(r)`. -/
noncomputable def medActualVertex (plan : Plan) (r horizon : ℕ) (st : State)
    (v d w : Point) (bits : (schedule plan).grid → Bool) : ℝ := by
  classical
  let sc := schedule plan
  let L := lineVertices plan.grid v d
  let out := transition sc r st bits
  exact if IsOpenExceptLine v d (out.raw : Set Point) w then
    vertexHarmonicExcept plan out.raw (r + 1) horizon w d *
      (medLineFactor sc L r st * (compensator sc r st w / compensator sc (r + 1) out w))
  else 0

/-- One-sided upper proxy using only off-line long blockers and all short directions. -/
noncomputable def medVertexProxy (plan : Plan) (r horizon : ℕ) (st : State)
    (v d w : Point) (bits : (schedule plan).grid → Bool) : ℝ :=
  let L := lineVertices plan.grid v d
  (avoidLongOffLine plan r st L w bits / longRatioOffLine plan r st L w) *
    ∏ d' ∈ shortDirections plan.cutoff,
      compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)

/-- `medLineObservable` after one transition equals the weighted sum of `medActualVertex`. -/
theorem medLineObservable_transition_eq_sum_actual (plan : Plan) (r horizon : ℕ)
    (st : State) (v d : Point) (hreach : Reachable (schedule plan) r 0 initial st)
    (hlong : ∀ w, 0 < st.longSurvival w)
    (bits : (schedule plan).grid → Bool) :
    medLineObservable plan (r + 1) horizon (transition (schedule plan) r st bits) v d =
      (medLineGamma (schedule plan) (lineVertices plan.grid v d) (decode st) r / (plan.side : ℝ)) *
        ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle horizon) v d,
          if IsOpenExceptLine v d (st.raw : Set Point) w then
            medActualVertex plan r horizon st v d w bits / compensator (schedule plan) r st w
          else 0 := by
  classical
  let sc := schedule plan
  let L := lineVertices plan.grid v d
  let out := transition sc r st bits
  unfold medLineObservable medActualVertex
  rw [medLineGamma_transition_succ sc L r st bits hreach]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hcomp_ne : compensator sc r st w ≠ 0 := by
    unfold compensator
    rw [schedule_shortSurvival_eq]
    exact (mul_pos (shortWeight_pos plan r w) (hlong w)).ne'
  by_cases ho1 : IsOpenExceptLine v d (out.raw : Set Point) w
  · have ho0 : IsOpenExceptLine v d (st.raw : Set Point) w :=
      isOpenExceptLine_of_subset (fun x hx => Finset.mem_union_left _ hx) ho1
    rw [ite_eq_left ho1, ite_eq_left ho0, ite_eq_left ho1]
    field_simp [hcomp_ne]
    rw [mul_div_mul_right _ _ hcomp_ne]
    ring
  · by_cases ho0 : IsOpenExceptLine v d (st.raw : Set Point) w
    · rw [ite_eq_right ho1, ite_eq_left ho0, ite_eq_right ho1]
      simp
    · rw [ite_eq_right ho1, ite_eq_right ho0]
      simp

/-- Helper: `nextLongSurvival sc r st w = st.longSurvival w * longRatio plan r st w`. -/
private theorem nextLongSurvival_eq_mul_longRatio (plan : Plan) (r : ℕ) (st : State) (w : Point) :
    nextLongSurvival (schedule plan) r st w = st.longSurvival w * longRatio plan r st w := by
  classical
  let sc := schedule plan
  unfold nextLongSurvival longRatio survivalProduct
  congr 1
  symm
  refine Finset.prod_bij (fun (z : sc.grid) _ => z.val) ?_ ?_ ?_ ?_
  · intro z hz; exact (mem_liftGrid sc.grid (longBlockers sc r st w) z).mp hz
  · intro a _ b _ h; exact Subtype.ext h
  · intro z hz
    have hzG : z ∈ sc.grid := ((mem_candidates_iff sc r st z).mp (Finset.mem_filter.mp hz).1).1
    exact ⟨⟨z, hzG⟩, (mem_liftGrid sc.grid (longBlockers sc r st w) ⟨z, hzG⟩).mpr hz, rfl⟩
  · intro _ _; rfl

/-- **Pointwise domination**: for every `bits`, `medActualVertex ≤ medVertexProxy`. -/
theorem medActualVertex_le_medVertexProxy {n r horizon : ℕ} (hn : cutoff0 ≤ n)
    (ht : r + 1 ≤ horizon) (st : State) {v d w : Point}
    (hprim : Int.gcd d.1 d.2 = 1) (hd_gt : cutoff0 < directionSize d)
    (hvw : detFromLine v d w = 0)
    (hsub : st.raw ⊆ (certifiedPlan cutoff0 eta0 n).grid)
    (hopen0 : IsOpenExceptLine v d (st.raw : Set Point) w)
    (hlong : ∀ z, 0 < st.longSurvival z)
    (hRpos : 0 < longRatio (certifiedPlan cutoff0 eta0 n) r st w)
    (bits : (schedule (certifiedPlan cutoff0 eta0 n)).grid → Bool) :
    medActualVertex (certifiedPlan cutoff0 eta0 n) r horizon st v d w bits ≤
      medVertexProxy (certifiedPlan cutoff0 eta0 n) r horizon st v d w bits := by
  classical
  let plan := certifiedPlan cutoff0 eta0 n
  let sc := schedule plan
  let L := lineVertices plan.grid v d
  let out := transition sc r st bits
  have hcut : plan.cutoff = cutoff0 := certifiedPlan_cutoff n
  have hd_gt' : plan.cutoff < directionSize d := hcut ▸ hd_gt
  have hshortProd_nn : 0 ≤ ∏ d' ∈ shortDirections plan.cutoff,
      compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits) := by
    rw [hcut]
    refine Finset.prod_nonneg fun d' hd' => ?_
    obtain ⟨hsize, hprim', horient⟩ := mem_shortDirections_iff.mp hd'
    exact (certified_compensatedShortFactor_range hn ht st w d' hsize hprim' horient
      (shortLineHits plan r st w d' bits)).1
  change (if IsOpenExceptLine v d (out.raw : Set Point) w then
      vertexHarmonicExcept plan out.raw (r + 1) horizon w d *
        (medLineFactor sc L r st * (compensator sc r st w / compensator sc (r + 1) out w))
    else 0) ≤
    (avoidLongOffLine plan r st L w bits / longRatioOffLine plan r st L w) *
      ∏ d' ∈ shortDirections plan.cutoff,
        compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)
  by_cases ho1 : IsOpenExceptLine v d (out.raw : Set Point) w
  · rw [ite_eq_left ho1]
    have havoid : avoidLongOffLine plan r st L w bits = 1 :=
      avoidLongOffLine_eq_one_of_isOpenExceptLine plan r st bits ho1
    rw [havoid]
    have hcomp_ratio : compensator sc r st w / compensator sc (r + 1) out w =
        (shortWeight plan r w / shortWeight plan (r + 1) w) * (1 / longRatio plan r st w) := by
      have hout_long : out.longSurvival w = st.longSurvival w * longRatio plan r st w :=
        nextLongSurvival_eq_mul_longRatio plan r st w
      unfold compensator
      rw [schedule_shortSurvival_eq, schedule_shortSurvival_eq, hout_long]
      have hsw1 : shortWeight plan (r + 1) w ≠ 0 := (shortWeight_pos plan (r + 1) w).ne'
      have hlw : st.longSurvival w ≠ 0 := (hlong w).ne'
      have hRne : longRatio plan r st w ≠ 0 := hRpos.ne'
      field_simp [hsw1, hlw, hRne]
    have hharm : vertexHarmonicExcept plan out.raw (r + 1) horizon w d *
        (shortWeight plan r w / shortWeight plan (r + 1) w) =
        ∏ d' ∈ shortDirections plan.cutoff,
          compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits) := by
      rw [vertexHarmonicExcept_eq_vertexHarmonic plan out.raw (r + 1) horizon w d hd_gt']
      exact (compensatedShortProduct_eq plan r horizon st w bits).symm
    have hlhs : vertexHarmonicExcept plan out.raw (r + 1) horizon w d *
        (medLineFactor sc L r st * (compensator sc r st w / compensator sc (r + 1) out w)) =
        (medLineFactor sc L r st / longRatio plan r st w) *
          ∏ d' ∈ shortDirections plan.cutoff,
            compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits) := by
      rw [hcomp_ratio, ← hharm]
      ring
    rw [hlhs]
    have hincSc : 0 ≤ sc.increment r := by
      dsimp only [sc, plan]
      rw [NibbleMedLineGamma.schedule_certifiedPlan_eq n]
      exact certifiedSchedule_increment_nonneg_all n r
    have hshortSc : ∀ z, 0 ≤ sc.shortSurvival r z := fun z => schedule_shortSurvival_nonneg plan r z
    have hfac_le : medLineFactor sc L r st / longRatio plan r st w ≤
        1 / longRatioOffLine plan r st L w :=
      medLineFactor_div_longRatio_le plan r st hprim hd_gt' hvw hsub hopen0.1
        hincSc hshortSc (fun z => (hlong z).le) hRpos
    exact mul_le_mul_of_nonneg_right hfac_le hshortProd_nn
  · rw [ite_eq_right ho1]
    have havoid_nn : 0 ≤ avoidLongOffLine plan r st L w bits := by
      unfold avoidLongOffLine; split_ifs <;> norm_num
    exact mul_nonneg (div_nonneg havoid_nn (longRatioOffLine_nonneg plan r st L w)) hshortProd_nn

/-! ### Expectation factorization of `medVertexProxy` -/

private theorem short_support_disjoint_longOffLine (plan : Plan) (r : ℕ) (st : State)
    (L : Finset Point) (w d' : Point) (hd' : d' ∈ shortDirections plan.cutoff) :
    Disjoint (candidateLineSupport plan r st w d')
      (liftGrid (schedule plan).grid (longBlockersOffLine (schedule plan) r st L w)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz hl
  have hline := (Finset.mem_filter.mp hz).2
  have hdet := (Finset.mem_filter.mp hline).2
  have hzw := (Finset.mem_erase.mp (Finset.mem_filter.mp hline).1).1
  have hl_lb := (Finset.mem_filter.mp ((mem_liftGrid _ _ _).mp hl)).1
  have hlong := (Finset.mem_filter.mp hl_lb).2.2.1
  obtain ⟨hsize, hprim, _⟩ := mem_shortDirections_iff.mp hd'
  have hdir : w ≠ pointAt w d' 1 := by
    intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp [pointAt] at h₁ h₂
    rw [show d' = (0, 0) from Prod.ext (by omega) (by omega)] at hprim
    simp at hprim
  have hdet' : det w (pointAt w d' 1) z = 0 := by
    simpa [det, detFromLine, pointAt] using hdet
  have hsize' : stepSize w (pointAt w d' 1) = directionSize d' := by
    simp [stepSize, displacementGCD, pointAt, hprim]
  have he := NibbleGammaSystem.stepSize_eq_of_det_zero hdir hzw.symm hdet'
  rw [schedule_longDirection_eq] at hlong
  exact (not_lt_of_ge hsize) (by simpa [← he, hsize'] using hlong)

/-- Exact expectation factorization of `medVertexProxy`: off-line long avoidance has mean `1`,
leaving the product of short-direction expectations. -/
theorem medVertexProxy_expect (plan : Plan) (r horizon : ℕ) (st : State) (v d w : Point)
    (hRatioOff : longRatioOffLine plan r st (lineVertices plan.grid v d) w ≠ 0) :
    expect (roundProbs (schedule plan) r st) (medVertexProxy plan r horizon st v d w) =
      ∏ d' ∈ shortDirections plan.cutoff,
        ∑ bits, roundLaw (schedule plan) r st bits *
          compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits) := by
  classical
  let sc := schedule plan
  let L := lineVertices plan.grid v d
  let D := shortDirections plan.cutoff
  let B := liftGrid sc.grid (longBlockersOffLine sc r st L w)
  let S := D.biUnion (candidateLineSupport plan r st w)
  let short (bits : sc.grid → Bool) := ∏ d' ∈ D,
    compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)
  let long (bits : sc.grid → Bool) :=
    avoidLongOffLine plan r st L w bits / longRatioOffLine plan r st L w
  have hdisj : Disjoint B S := by
    apply Finset.disjoint_left.mpr
    intro z hz hzs
    obtain ⟨d', hd', hzd⟩ := Finset.mem_biUnion.mp hzs
    exact Finset.disjoint_left.mp (short_support_disjoint_longOffLine plan r st L w d' hd') hzd hz
  have hlocalB : IsLocal B long := by
    intro bits other he
    have ha : (∀ z ∈ B, bits z = false) ↔ (∀ z ∈ B, other z = false) := by
      constructor <;> intro h z hz
      · rw [← he z hz, h z hz]
      · rw [he z hz, h z hz]
    change (if ∀ z ∈ B, bits z = false then (1 : ℝ) else 0) / longRatioOffLine plan r st L w =
      (if ∀ z ∈ B, other z = false then (1 : ℝ) else 0) / longRatioOffLine plan r st L w
    simp only [ha]
  have hlocalS : IsLocal S short := by
    intro bits other he
    apply Finset.prod_congr rfl
    intro d' hd'
    unfold shortLineHits
    congr 2
    exact Finset.filter_congr fun z hz => by rw [he z (Finset.mem_biUnion.mpr ⟨d', hd', hz⟩)]
  have hsplit : expect (roundProbs sc r st) (medVertexProxy plan r horizon st v d w) =
      expect (roundProbs sc r st) long * expect (roundProbs sc r st) short := by
    unfold expect medVertexProxy
    simpa only [roundLaw_eq_law] using
      law_expect_mul_of_disjoint (roundProbs sc r st) B S long short hdisj hlocalB hlocalS
  rw [hsplit, expect_avoidLongOffLine_div_longRatioOffLine plan r st L w hRatioOff, one_mul]
  let f (d' : Point) (bits : sc.grid → Bool) :=
    compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)
  have hlocal : ∀ d' ∈ D, IsLocal (candidateLineSupport plan r st w d') (f d') := by
    intro d' _ bits other he
    dsimp [f, shortLineHits]
    congr 2
    exact Finset.filter_congr fun z hz => by rw [he z hz]
  have hpair : (↑D : Set Point).PairwiseDisjoint (candidateLineSupport plan r st w) :=
    candidateLineSupport_pairwiseDisjoint plan r st w
  unfold expect
  simpa only [roundLaw_eq_law] using
    law_expect_prod_of_pairwiseDisjoint (roundProbs sc r st) D
      (candidateLineSupport plan r st w) f hpair hlocal

/-! ### Per-vertex short-product drift and observable one-step upper drift -/

/-- Short-product drift error for a medium direction `d` (summing over all `shortDirections cutoff0`). -/
noncomputable def certifiedMedShortProductError (n r : ℕ) (st : State) (w : Point)
    (δ : Point → ℝ) : ℝ :=
  let plan := certifiedPlan cutoff0 eta0 n
  shortFactorCap ^ (shortDirections cutoff0).card *
    ∑ d' ∈ shortDirections cutoff0, shortFactorError plan r st w d' (δ d')

private theorem lineSupport_card_lt_two_of_isOpen_dir {drawn : Finset Point} {w d' : Point}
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

/-- Short-product drift bound for `medVertexProxy` at an open vertex `w` on a medium line `L`. -/
theorem certified_medShortProduct_drift_le {n r horizon : ℕ} (hn : cutoff0 ≤ n)
    (ht : r + 1 ≤ horizon) (st : State) (v d w : Point)
    (hd_gt : cutoff0 < directionSize d)
    (ho : OpenFlipWitness.IsOpen (st.raw : Set Point) w)
    (hlong : ∀ z, 0 ≤ st.longSurvival z)
    (δ : Point → ℝ)
    (hδ : ∀ d' ∈ shortDirections cutoff0,
      let plan := certifiedPlan cutoff0 eta0 n
      |shortSampleMass plan r st w d' - shortLoadStep plan r w d' /
        Bench.Tier1ODE.psi (clock (load plan w d' r))| ≤ δ d') :
    let plan := certifiedPlan cutoff0 eta0 n
    |(∏ d' ∈ shortDirections cutoff0, ∑ bits, roundLaw (schedule plan) r st bits *
        compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)) -
      vertexHarmonicExcept plan st.raw r horizon w d| ≤
      certifiedMedShortProductError n r st w δ := by
  intro plan
  let sc := schedule plan
  let p := roundProbs sc r st
  have hincSc : 0 ≤ sc.increment r := by
    dsimp only [sc, plan]
    rw [NibbleMedLineGamma.schedule_certifiedPlan_eq n]
    exact certifiedSchedule_increment_nonneg_all n r
  have hshortSc : ∀ z, 0 ≤ sc.shortSurvival r z := fun z => schedule_shortSurvival_nonneg plan r z
  have hp0 := roundProbs_nonneg sc r st hincSc hshortSc hlong
  have hp1 := roundProbs_le_one sc r st
  have hcut : plan.cutoff = cutoff0 := certifiedPlan_cutoff n
  unfold vertexHarmonicExcept certifiedMedShortProductError
  rw [hcut, shortDirections_erase_of_gt hd_gt]
  apply abs_prod_sub_prod_le _ one_le_shortFactorCap
  · intro d' hd'
    let f (bits : sc.grid → Bool) :=
      compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)
    obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hd'
    have hf bits := certified_compensatedShortFactor_range hn ht st w d' hsize hprim horient
      (shortLineHits plan r st w d' bits)
    simp only [roundLaw_eq_law]
    change expect p f ∈ Set.Icc 0 shortFactorCap
    constructor
    · rw [← expect_const p 0]
      exact expect_mono p hp0 hp1 fun bits => (hf bits).1
    · rw [← expect_const p shortFactorCap]
      exact expect_mono p hp0 hp1 fun bits => (hf bits).2
  · intro d' hd'
    obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hd'
    have h := certified_shortLineHarmonic_range hn (by omega : r ≤ horizon) w d' hsize hprim horient
      (lineSupport st.raw w d').card
    exact ⟨h.1, h.2.trans one_add_UShort_le_shortFactorCap⟩
  · intro d' hd'
    obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hd'
    obtain ⟨_, _, _, hd'_ne⟩ := shortDirection_data hd'
    have hcount := lineSupport_card_lt_two_of_isOpen_dir ho hd'_ne
    exact certified_compensatedShortFactor_drift_le_of_lt_two hn ht st w d' hsize hprim horient
      hcount hlong (δ d') (hδ d' hd')

/-- **Deterministic one-step upper drift for `medLineObservable`**. -/
theorem medLineObservable_step_drift_upper {n r horizon : ℕ} (hn : cutoff0 ≤ n)
    (ht : r + 1 ≤ horizon) (st : State) (v d : Point)
    (hprim : Int.gcd d.1 d.2 = 1) (hd_gt : cutoff0 < directionSize d)
    (hreach : Reachable (schedule (certifiedPlan cutoff0 eta0 n)) r 0 initial st)
    (hcard : (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ st.raw).card ≤ 1)
    (hlong : ∀ w, 0 < st.longSurvival w)
    (hR : ∀ w ∈ lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
        (certifiedPlan cutoff0 eta0 n).rectangle horizon) v d,
      IsOpenExceptLine v d (st.raw : Set Point) w →
      0 < longRatio (certifiedPlan cutoff0 eta0 n) r st w)
    (δ : Point → Point → ℝ)
    (hδ : ∀ w ∈ lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
        (certifiedPlan cutoff0 eta0 n).rectangle horizon) v d,
      IsOpenExceptLine v d (st.raw : Set Point) w →
      ∀ d' ∈ shortDirections cutoff0,
        let plan := certifiedPlan cutoff0 eta0 n
        |shortSampleMass plan r st w d' - shortLoadStep plan r w d' /
          Bench.Tier1ODE.psi (clock (load plan w d' r))| ≤ δ w d') :
    let plan := certifiedPlan cutoff0 eta0 n
    let sc := schedule plan
    expect (roundProbs sc r st)
        (fun bits => medLineObservable plan (r + 1) horizon (transition sc r st bits) v d) -
        medLineObservable plan r horizon st v d ≤
      (medLineGamma sc (lineVertices plan.grid v d) (decode st) r / (plan.side : ℝ)) *
        ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle horizon) v d,
          if IsOpenExceptLine v d (st.raw : Set Point) w then
            certifiedMedShortProductError n r st w (δ w) / compensator sc r st w
          else 0 := by
  intro plan sc
  let p := roundProbs sc r st
  let Lfull := lineVertices plan.grid v d
  let L := lineVertices (plan.grid ∩ plan.rectangle horizon) v d
  have hincSc : 0 ≤ sc.increment r := by
    dsimp only [sc, plan]
    rw [NibbleMedLineGamma.schedule_certifiedPlan_eq n]
    exact certifiedSchedule_increment_nonneg_all n r
  have hshortSc : ∀ z, 0 ≤ sc.shortSurvival r z := fun z => schedule_shortSurvival_nonneg plan r z
  have hp0 := roundProbs_nonneg sc r st hincSc hshortSc (fun z => (hlong z).le)
  have hp1 := roundProbs_le_one sc r st
  have hsub : st.raw ⊆ plan.grid := by
    rw [← schedule_grid_eq plan]
    exact reachable_raw_subset_grid sc r 0 initial st (by simp [initial]) hreach
  have hExp_eq : expect p
      (fun bits => medLineObservable plan (r + 1) horizon (transition sc r st bits) v d) =
      (medLineGamma sc Lfull (decode st) r / (plan.side : ℝ)) *
        ∑ w ∈ L, if IsOpenExceptLine v d (st.raw : Set Point) w then
          expect p (medActualVertex plan r horizon st v d w) / compensator sc r st w else 0 := by
    have hpt : (fun bits => medLineObservable plan (r + 1) horizon (transition sc r st bits) v d) =
        fun bits => (medLineGamma sc Lfull (decode st) r / (plan.side : ℝ)) *
          ∑ w ∈ L, if IsOpenExceptLine v d (st.raw : Set Point) w then
            medActualVertex plan r horizon st v d w bits / compensator sc r st w else 0 := by
      funext bits
      exact medLineObservable_transition_eq_sum_actual plan r horizon st v d hreach hlong bits
    rw [hpt, expect_const_mul, expect_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases ho : IsOpenExceptLine v d (st.raw : Set Point) w
    · simp only [ite_eq_left ho, div_eq_mul_inv]
      exact expect_mul_const p _ _
    · simp only [ite_eq_right ho]
      exact expect_const p 0
  rw [hExp_eq]
  have hObs_eq : medLineObservable plan r horizon st v d =
      (medLineGamma sc Lfull (decode st) r / (plan.side : ℝ)) *
        ∑ w ∈ L, if IsOpenExceptLine v d (st.raw : Set Point) w then
          vertexHarmonicExcept plan st.raw r horizon w d / compensator sc r st w else 0 := rfl
  rw [hObs_eq, ← mul_sub]
  have hgamma_nn : 0 ≤ medLineGamma sc Lfull (decode st) r :=
    medLineGamma_nonneg sc Lfull (decode st) r
      (fun j => by
        dsimp only [sc, plan]
        rw [NibbleMedLineGamma.schedule_certifiedPlan_eq n]
        exact certifiedSchedule_increment_nonneg_all n j)
      (fun j z => schedule_shortSurvival_nonneg plan j z)
  have hpref_nn : 0 ≤ medLineGamma sc Lfull (decode st) r / (plan.side : ℝ) :=
    div_nonneg hgamma_nn (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ hpref_nn
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun w hw => ?_
  by_cases ho : IsOpenExceptLine v d (st.raw : Set Point) w
  · simp only [ite_eq_left ho]
    have hcomp_pos : 0 < compensator sc r st w := by
      unfold compensator
      rw [schedule_shortSurvival_eq]
      exact mul_pos (shortWeight_pos plan r w) (hlong w)
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hcomp_pos.le
    have hvw : detFromLine v d w = 0 := (Finset.mem_filter.mp hw).2
    have hwL : w ∈ Lfull := by
      simp only [Lfull, L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hw ⊢
      exact ⟨hw.1.1, hw.2⟩
    have hwO : OpenFlipWitness.IsOpen (st.raw : Set Point) w :=
      (isOpen_iff_isOpenExceptLine hsub hcard hwL).mpr ho
    have hRpos := hR w hw ho
    have hRoff_pos : 0 < longRatioOffLine plan r st Lfull w :=
      hRpos.trans_le (longRatio_le_longRatioOffLine plan r st Lfull w hincSc hshortSc
        (fun z => (hlong z).le))
    have h1 : expect p (medActualVertex plan r horizon st v d w) ≤
        expect p (medVertexProxy plan r horizon st v d w) :=
      expect_mono p hp0 hp1 fun bits =>
        medActualVertex_le_medVertexProxy hn ht st hprim hd_gt hvw hsub ho hlong hRpos bits
    have h2 : expect p (medVertexProxy plan r horizon st v d w) -
        vertexHarmonicExcept plan st.raw r horizon w d ≤
        certifiedMedShortProductError n r st w (δ w) := by
      rw [medVertexProxy_expect plan r horizon st v d w hRoff_pos.ne', certifiedPlan_cutoff n]
      exact (le_abs_self _).trans (certified_medShortProduct_drift_le hn ht st v d w hd_gt
        hwO (fun z => (hlong z).le) (δ w) (hδ w hw ho))
    linarith
  · simp only [ite_eq_right ho, sub_self, le_rfl]

end NibbleG3Proxy
