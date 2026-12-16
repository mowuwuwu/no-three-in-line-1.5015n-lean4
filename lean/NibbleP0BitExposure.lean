import NibbleP0Drift
import NibbleP0Freedman
import NibbleQlongJumpBounds

/-! Bit-exposure definitions (`p0RoundGood`, `p0Score`, `p0Active`), single-bit flip bound,
    Doob conditional gap decomposition, and uniform active jump bound `|gap| ≤ M_P0 n`
    for `p0Observable`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 600000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds NibbleRectanglePlan
open NibblePlanSubdivision NibbleLongHarmonicObservables NibblePhiBounds NibbleMedDirectionBudget
open NibbleCertifiedLineLoad NibbleGammaEventOne NibbleClockHorizonClosure
open NibbleAggregateClosure NibbleAggregatePlanClosure NibbleReachableExpectation
open NibbleAsymptoticRates NibbleReplayHistory NibbleMedLineGamma
open NibbleG4RoundDrift NibbleG4PredictableStep NibbleG4CertifiedRoundDrift
open NibbleG3shortClosure NibbleG3shortFreedman NibbleCertifiedActiveCountClosure
open NibbleCertifiedG4Active NibbleG4FirstFailure NibbleFirstFailureUnion NibbleCertifiedG4MedClosure
open NibbleBitExposure NibbleBitRoundLaw NibbleBitCentering
open NibbleGammaSystem NibbleGammaPairBounds NibbleReplayBridge NibbleRoundDriftProbability
open NibbleQlongBitExposure NibbleQlongExceptions NibbleQlongJumpBounds
open NibbleP0MassBridge NibbleP0RectangleBounds NibbleP0Observable NibbleP0SamplingMass
open NibbleP0Drift NibbleP0Freedman
open NibbleShortSurvivalClosure NibbleG3shortBitExposure PrimitiveLineDivisors
open NibbleP1DirectionSplit NibbleRound0Codegree NibbleG1G2OverlapClosure
open Bench.Tier1ODE NoThreeInLine.HarmonicLine PrefixBernoulli Filter
open scoped BigOperators Classical Topology

namespace NibbleP0BitExposure

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

private theorem p0BitPlan_cutoff (n : ℕ) : (certifiedPlan cutoff0 eta0 n).cutoff = cutoff0 := rfl

private theorem p0_certifiedVertexCap_nonneg : 0 ≤ certifiedVertexCap := by
  unfold certifiedVertexCap
  exact mul_nonneg zero_le_two (pow_nonneg (zero_le_one.trans one_le_shortFactorCap) _)

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst UShort cShortGap
attribute [local irreducible] compStepRatio wMaxConst offDiagFutureConst

/-- Round-start goodness condition for the `P0` bit-exposure martingale at target round `t + 1`. -/
def p0RoundGood (n t r : ℕ) (st : State) : Prop :=
  r ≤ t ∧
  Reachable (sc₀ n) r 0 initial st ∧
  GoodPrefix (sc₀ n) (P n) r st ∧
  ((r = 0 ∧ st = initial) ∨ P n r st) ∧
  qlongFutureGood n r (t + 1) (t + 1) st ∧
  ∀ q ≤ r,
    p0Observable (certifiedPlan cutoff0 eta0 n) q (t + 1) (run (sc₀ n) (decode st) q) ≤
      2 * ((((sc₀ n).rectangle (t + 1)).card : ℝ) / (n : ℝ))

/-- Score function for the `P0` bit-exposure martingale at round `r`, target `t + 1`. -/
noncomputable def p0Score (n t r : ℕ) (st : State) (y : (sc₀ n).grid → Bool) : ℝ :=
  p0Observable (certifiedPlan cutoff0 eta0 n) (r + 1) (t + 1) (transition (sc₀ n) r st y)

/-- Predictable active indicator for the `P0` bit-exposure martingale. -/
noncomputable def p0Active (n t : ℕ) {k : ℕ}
    (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k)
    (step : ℕ) (st : ExposureState (sc₀ n)) : Bool :=
  let r := step / k
  let z := coordinate order hk step
  decide (p0RoundGood n t r st.state ∧
    (z.val ∈ candidates (sc₀ n) r st.state →
      (∑ u ∈ revealed order step,
        if st.bits u = true then
          event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) u
        else 0) ≤ event3Thresh n))

private theorem transition_raw_update_of_mem_p0 (sc : Schedule) (r : ℕ) (st : State)
    (y : sc.grid → Bool) (z : sc.grid) (hz : z.val ∈ candidates sc r st) :
    (transition sc r st (Function.update y z true)).raw =
      insert z.val (transition sc r st (Function.update y z false)).raw := by
  ext u
  simp only [transition, advance, Finset.mem_union, Finset.mem_insert, drawn, Finset.mem_filter]
  by_cases huz : u = z.val
  · subst huz
    simp only [true_or, iff_true]
    right
    refine ⟨hz, ?_⟩
    have hzG : z.val ∈ sc.grid := z.2
    rw [liftBits, dif_pos hzG]
    have hsub : (⟨z.val, hzG⟩ : sc.grid) = z := Subtype.ext rfl
    rw [hsub, Function.update_self]
  · constructor
    · rintro (h | ⟨huC, huB⟩)
      · exact Or.inr (Or.inl h)
      · right; right
        refine ⟨huC, ?_⟩
        have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
        rw [liftBits, dif_pos huG] at huB ⊢
        have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
        rwa [Function.update_of_ne hne] at huB ⊢
    · rintro (h | h | ⟨huC, huB⟩)
      · exact absurd h huz
      · exact Or.inl h
      · right
        refine ⟨huC, ?_⟩
        have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
        rw [liftBits, dif_pos huG] at huB ⊢
        have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
        rwa [Function.update_of_ne hne] at huB ⊢

private theorem transition_eq_update_of_not_mem_p0 (sc : Schedule) (r : ℕ) (st : State)
    (y : sc.grid → Bool) (z : sc.grid) (hz : z.val ∉ candidates sc r st) :
    transition sc r st (Function.update y z true) =
      transition sc r st (Function.update y z false) := by
  have hdrawn : drawn sc r st (liftBits sc.grid (Function.update y z true)) =
      drawn sc r st (liftBits sc.grid (Function.update y z false)) := by
    ext u
    simp only [drawn, Finset.mem_filter]
    constructor <;> rintro ⟨huC, huB⟩ <;> refine ⟨huC, ?_⟩
    · have huz : u ≠ z.val := fun h => hz (h ▸ huC)
      have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
      rw [liftBits, dif_pos huG] at huB ⊢
      have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
      rwa [Function.update_of_ne hne] at huB ⊢
    · have huz : u ≠ z.val := fun h => hz (h ▸ huC)
      have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
      rw [liftBits, dif_pos huG] at huB ⊢
      have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
      rwa [Function.update_of_ne hne] at huB ⊢
  dsimp only [transition, advance]
  rw [hdrawn]

/-- Flipping a non-candidate bit does not change `p0Score`. -/
theorem p0Score_flip_noncandidate (n t r : ℕ) (st : State) (y : (sc₀ n).grid → Bool)
    (z : (sc₀ n).grid) (hz : z.val ∉ candidates (sc₀ n) r st) :
    p0Score n t r st (Function.update y z true) = p0Score n t r st (Function.update y z false) := by
  unfold p0Score
  rw [transition_eq_update_of_not_mem_p0 (sc₀ n) r st y z hz]

private theorem isOpen_and_harmonic_preserved_of_not_vertexAffected_p0
    {n r h : ℕ} {st : State} {y : (sc₀ n).grid → Bool} {z : (sc₀ n).grid}
    (hzC : z.val ∈ candidates (sc₀ n) r st) {w : Point}
    (ho0 : OpenFlipWitness.IsOpen ((transition (sc₀ n) r st (Function.update y z false)).raw : Set Point) w)
    (hna : ¬ vertexAffected n r st y z w) :
    OpenFlipWitness.IsOpen ((transition (sc₀ n) r st (Function.update y z true)).raw : Set Point) w ∧
      vertexHarmonic (certifiedPlan cutoff0 eta0 n)
        (transition (sc₀ n) r st (Function.update y z true)).raw (r + 1) h w =
      vertexHarmonic (certifiedPlan cutoff0 eta0 n)
        (transition (sc₀ n) r st (Function.update y z false)).raw (r + 1) h w := by
  let s1 := transition (sc₀ n) r st (Function.update y z true)
  let s0 := transition (sc₀ n) r st (Function.update y z false)
  have hs1_raw : s1.raw = insert z.val s0.raw :=
    transition_raw_update_of_mem_p0 (sc₀ n) r st y z hzC
  have hwz : w ≠ z.val := fun h => hna (Or.inl h)
  have ho1 : OpenFlipWitness.IsOpen (s1.raw : Set Point) w := by
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_coe, hs1_raw, Finset.mem_insert]
      rintro (h | h)
      · exact hwz h
      · exact ho0.1 h
    · intro a ha b hb hab hdet
      rw [Finset.mem_coe, hs1_raw, Finset.mem_insert] at ha hb
      have hno_hit : ∀ u ∈ s0.raw, u ≠ z.val → det w z.val u ≠ 0 := by
        intro u hu huz hdet_u
        have huw : u ≠ w := fun h => ho0.1 (h ▸ hu)
        apply hna
        right; right
        simp only [s0, transition, advance, Finset.mem_union, drawn, Finset.mem_filter] at hu
        rcases hu with hu_st | ⟨huC, huB⟩
        · exact Or.inl ⟨u, hu_st, huw, huz, hdet_u⟩
        · right
          have huG : u ∈ (sc₀ n).grid := ((mem_candidates_iff _ _ _ _).mp huC).1
          rw [liftBits, dif_pos huG] at huB
          have hne : (⟨u, huG⟩ : (sc₀ n).grid) ≠ z := fun h => huz (congrArg Subtype.val h)
          rw [Function.update_of_ne hne] at huB
          exact ⟨⟨u, huG⟩, huB, huC, huw, hne, hdet_u⟩
      rcases ha with rfl | ha0 <;> rcases hb with rfl | hb0
      · exact absurd rfl hab
      · exact absurd hdet (hno_hit b hb0 hab.symm)
      · exact absurd (show det w z.val a = 0 by unfold det at hdet ⊢; linarith) (hno_hit a ha0 hab)
      · exact ho0.2 a ha0 b hb0 hab hdet
  have hvh : vertexHarmonic (certifiedPlan cutoff0 eta0 n) s1.raw (r + 1) h w =
      vertexHarmonic (certifiedPlan cutoff0 eta0 n) s0.raw (r + 1) h w := by
    unfold vertexHarmonic phiProduct
    rw [p0BitPlan_cutoff n]
    refine Finset.prod_congr rfl fun d' hd' => ?_
    have hls : lineSupport s1.raw w d' = lineSupport s0.raw w d' := by
      ext u
      simp only [lineSupport, lineVertices, Finset.mem_filter, Finset.mem_erase, hs1_raw,
        Finset.mem_insert]
      constructor
      · rintro ⟨⟨huw, hu1⟩, hud'⟩
        rcases hu1 with hu_eq | hu0
        · rw [hu_eq] at hud'
          exact absurd (Or.inr (Or.inl ⟨d', hd', hud'⟩)) hna
        · exact ⟨⟨huw, hu0⟩, hud'⟩
      · rintro ⟨⟨huw, hu0⟩, hud'⟩
        exact ⟨⟨huw, Or.inr hu0⟩, hud'⟩
    dsimp only
    rw [hls]
  exact ⟨ho1, hvh⟩

/-- Single-bit flip bound for `p0Score`: only `vertexAffected` vertices in
    `openInRectangle (sc₀ n) st ((sc₀ n).rectangle (t + 1))` can change. -/
theorem p0Score_flip_le_affected {n t r : ℕ} (hcut : cutoff0 ≤ n) (hr : r ≤ t)
    (st : State) (y : (sc₀ n).grid → Bool) (z : (sc₀ n).grid)
    (hz : z.val ∈ candidates (sc₀ n) r st)
    (hlong : ∀ x, 0 < st.longSurvival x)
    (hR : ∀ w ∈ openInRectangle (sc₀ n) st ((sc₀ n).rectangle (t + 1)),
      1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st w) :
    |p0Score n t r st (Function.update y z true) -
      p0Score n t r st (Function.update y z false)| ≤
      ∑ w ∈ openInRectangle (sc₀ n) st ((sc₀ n).rectangle (t + 1)),
        if vertexAffected n r st y z w then
          (certifiedVertexCap * compStepRatio⁻¹) / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)
        else 0 := by
  let sc := sc₀ n
  let plan := certifiedPlan cutoff0 eta0 n
  let out (b : Bool) := transition sc r st (Function.update y z b)
  let G := openInRectangle sc st (sc.rectangle (t + 1))
  have hsc : schedule plan = sc := NibbleP0Observable.schedule_certifiedPlan_eq n
  have hpg : plan.grid = sc.grid := by rw [certifiedPlan_grid_eq n, sc₀_grid_eq n]
  have hpr : plan.rectangle (t + 1) = sc.rectangle (t + 1) := certifiedPlan_rectangle_eq n (t + 1)
  have hps : plan.side = sc.side := by rw [certifiedPlan_side_eq n, sc₀_side_eq n]
  have hraw (b : Bool) : st.raw ⊆ (out b).raw := fun _ hw => Finset.mem_union_left _ hw
  have hs0_sub_s1 : (out false).raw ⊆ (out true).raw := by
    rw [transition_raw_update_of_mem_p0 sc r st y z hz]
    exact Finset.subset_insert _ _
  have hobs (b : Bool) : p0Score n t r st (Function.update y z b) =
      ∑ w ∈ G,
        if OpenFlipWitness.IsOpen ((out b).raw : Set Point) w then
          vertexHarmonic plan (out b).raw (r + 1) (t + 1) w /
            ((sc.side : ℝ) * compensator sc (r + 1) (out b) w)
        else 0 := by
    unfold p0Score p0Observable
    rw [hsc, hpg, hpr, hps, Finset.mul_sum]
    have hG_eq : G = (sc.grid ∩ sc.rectangle (t + 1)).filter
        (fun w => OpenFlipWitness.IsOpen (st.raw : Set Point) w) := rfl
    rw [hG_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases host : OpenFlipWitness.IsOpen (st.raw : Set Point) w
    · rw [ite_eq_left host]
      split_ifs
      · ring
      · ring
    · rw [ite_eq_right host]
      have hnb : ¬ OpenFlipWitness.IsOpen ((out b).raw : Set Point) w :=
        fun hb => host (OpenFlipWitness.isOpen_of_subset (fun _ hx => hraw b hx) hb)
      rw [ite_eq_right hnb, mul_zero]
  have hbnd (w : Point) (hw : w ∈ G) (b : Bool) :
      (if OpenFlipWitness.IsOpen ((out b).raw : Set Point) w then
        vertexHarmonic plan (out b).raw (r + 1) (t + 1) w /
          ((sc.side : ℝ) * compensator sc (r + 1) (out b) w)
      else 0) ∈ Set.Icc 0
        ((certifiedVertexCap * compStepRatio⁻¹) / ((sc.side : ℝ) * compensator sc r st w)) := by
    have hcomp : 0 < compensator sc r st w := by
      unfold compensator
      rw [← hsc, schedule_shortSurvival_eq]
      exact mul_pos (shortWeight_pos plan r w) (hlong w)
    have hstep := compensator_step_ge_ratio hcut st (Function.update y z b) w (hlong w).le (hR w hw)
    have hprod : 0 < compStepRatio * compensator sc r st w := mul_pos compStepRatio_pos hcomp
    have hden : 0 ≤ (sc.side : ℝ) * compensator sc (r + 1) (out b) w :=
      mul_nonneg (Nat.cast_nonneg _) (hprod.le.trans hstep)
    have hu : 0 ≤ (certifiedVertexCap * compStepRatio⁻¹) / ((sc.side : ℝ) * compensator sc r st w) :=
      div_nonneg (mul_nonneg p0_certifiedVertexCap_nonneg (inv_nonneg.mpr compStepRatio_pos.le))
        (mul_nonneg (Nat.cast_nonneg _) hcomp.le)
    by_cases ho : OpenFlipWitness.IsOpen ((out b).raw : Set Point) w
    · have hh := certified_vertexHarmonic_bounds hcut (by omega : r + 1 ≤ t + 1) (out b) w ho
      rw [ite_eq_left ho]
      refine ⟨div_nonneg (certifiedHarmonicLower_pos.le.trans hh.1) hden, ?_⟩
      have hq := one_div_le_one_div_of_le hprod hstep
      let a := (sc.side : ℝ)
      let c := compensator sc r st w
      let d := compensator sc (r + 1) (out b) w
      have ha : 0 ≤ a := Nat.cast_nonneg _
      have hid (p a d : ℝ) : p / (a * d) = p * a⁻¹ * (1 / d) := by ring
      calc
        vertexHarmonic plan (out b).raw (r + 1) (t + 1) w / (a * d)
          ≤ certifiedVertexCap / (a * d) := div_le_div_of_nonneg_right hh.2 hden
        _ ≤ (certifiedVertexCap * compStepRatio⁻¹) / (a * c) := by
          rw [hid, hid]
          exact (mul_le_mul_of_nonneg_left hq
            (mul_nonneg p0_certifiedVertexCap_nonneg (inv_nonneg.mpr ha))).trans_eq (by ring)
    · rw [ite_eq_right ho]
      exact ⟨le_rfl, hu⟩
  rw [hobs true, hobs false, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
  by_cases ha : vertexAffected n r st y z w
  · rw [ite_eq_left ha]
    have h1 := hbnd w hw true
    have h0 := hbnd w hw false
    exact abs_le.mpr ⟨by linarith only [h1.1, h0.2], by linarith only [h1.2, h0.1]⟩
  · rw [ite_eq_right ha]
    by_cases ho0 : OpenFlipWitness.IsOpen ((out false).raw : Set Point) w
    · obtain ⟨ho1, hvh⟩ := isOpen_and_harmonic_preserved_of_not_vertexAffected_p0 (h := t + 1) hz ho0 ha
      have hsurv : compensator sc (r + 1) (out true) w = compensator sc (r + 1) (out false) w := rfl
      rw [ite_eq_left ho1, ite_eq_left ho0, hvh, hsurv, sub_self, abs_zero]
    · have ho1 : ¬ OpenFlipWitness.IsOpen ((out true).raw : Set Point) w :=
        fun h1 => ho0 (OpenFlipWitness.isOpen_of_subset (fun _ hx => hs0_sub_s1 hx) h1)
      rw [ite_eq_right ho1, ite_eq_right ho0, sub_self, abs_zero]

private theorem futureLineWeight_shortDir_le {n r q : ℕ} {st : State}
    (hn1 : 1 ≤ n) (hcut_a : cutoff0 ≤ aStar0 n)
    (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival r v) (hlong : ∀ v, 0 ≤ st.longSurvival v)
    (hfg : qlongFutureGood n r q q st)
    {z : Point} (hzG : z ∈ RawNibbleTarget.grid n)
    {d' : Point} (hd' : d' ∈ shortDirections cutoff0) :
    (∑ w ∈ (openInRectangle (sc₀ n) st ((sc₀ n).rectangle q)).filter
        (fun w => w ≠ z ∧ detFromLine w d' z = 0),
      1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)) ≤ (n : ℝ) ^ (eta0 / 400) := by
  have hgrid := sc₀_grid_eq n
  set S := (openInRectangle (sc₀ n) st ((sc₀ n).rectangle q)).filter
    (fun w => w ≠ z ∧ detFromLine w d' z = 0)
  rcases S.eq_empty_or_nonempty with hemp | ⟨w0, hw0⟩
  · rw [hemp, Finset.sum_empty]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · obtain ⟨hw0O, hw0z, hw0det⟩ := Finset.mem_filter.mp hw0
    obtain ⟨hw0G_sc, _, _⟩ := (mem_openInRectangle _ _ _ _).mp hw0O
    have hw0G : w0 ∈ RawNibbleTarget.grid n := hgrid ▸ hw0G_sc
    obtain ⟨hd'_sz, hd'_prim, hd'_pos, hd'_ne⟩ := shortDirection_data hd'
    have hw0det' : detFromLine z d' w0 = 0 := by unfold detFromLine at hw0det ⊢; linarith
    have hS_sub : S ⊆ NibbleConcreteG2Closure.g2Line n (z, w0) ∩ (sc₀ n).rectangle q := by
      intro w hw
      obtain ⟨hwO, _, hwdet⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwG_sc, hwR, _⟩ := (mem_openInRectangle _ _ _ _).mp hwO
      have hwdet' : detFromLine z d' w = 0 := by unfold detFromLine at hwdet ⊢; linarith
      have hdet_w : det z w0 w = 0 :=
        (det_eq_zero_iff_detFromLine_eq_zero hd'_ne hw0z hw0det' w).mpr hwdet'
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hgrid ▸ hwG_sc, hdet_w⟩, hwR⟩
    have hle_flw : (∑ w ∈ S, 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)) ≤
        futureLineWeight n r st q (NibbleConcreteG2Closure.g2Line n (z, w0)) := by
      unfold futureLineWeight
      calc
        _ = ∑ w ∈ S, if OpenFlipWitness.IsOpen (st.raw : Set Point) w then
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0 := by
            refine Finset.sum_congr rfl fun w hw => ?_
            have ho : OpenFlipWitness.IsOpen (st.raw : Set Point) w :=
              ((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw).1).2.2
            rw [ite_eq_left ho]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun w _ _ => by
            split_ifs
            · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
            · exact le_rfl
    by_cases hbig : aStar0 n < stepSize z w0
    · have hline := hfg.1 q (Or.inl rfl) (z, w0) (Finset.mem_product.mpr ⟨hzG, hw0G⟩) hbig
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      exact (hle_flw.trans hline).trans
        (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0]))
    have hstep_le : stepSize z w0 ≤ aStar0 n := not_lt.mp hbig
    have hline := hfg.2.1 q (Or.inl rfl) (z, w0) (Finset.mem_product.mpr ⟨hzG, hw0G⟩) hw0z.symm hstep_le
    have hss_pos : 1 ≤ stepSize z w0 := by
      have hpos : 0 < stepSize z w0 := by
        rw [← directionSize_normalizedDirection_eq_stepSize]
        obtain ⟨d, hd_s, hd_nd, _⟩ := canonical_dir_of_pair z w0 hw0z
        rw [← hd_nd]
        exact (shortDirection_data hd_s).2.2.1
      omega
    have hinv_le1 : 1 / (stepSize z w0 : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hss_pos) (Nat.cast_nonneg _)
    have hbound : (1 / (stepSize z w0 : ℝ)) * (n : ℝ) ^ (eta0 / 400) ≤ (n : ℝ) ^ (eta0 / 400) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv_le1
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact (hle_flw.trans hline).trans hbound

/-- Uniform active single-bit Doob gap bound `|gap| ≤ M_P0 n = n^(1/8)` for `p0Observable`. -/
theorem p0_active_gap_le :
    ∀ᶠ n : ℕ in atTop, ∀ t, t + 1 < R₀ n →
      ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k)
        (step : ℕ) (st : ExposureState (sc₀ n)),
        p0Active n t order hk step st = true →
          |BernoulliDoobExposure.gap
              (roundProbs (sc₀ n) (step / k) st.state)
              (revealed order step)
              st.bits
              (coordinate order hk step)
              (p0Score n t (step / k) st.state)| ≤ M_P0 n := by
  let C_p0 : ℝ := (certifiedVertexCap * compStepRatio⁻¹) *
    (1 + ((shortDirections cutoff0).card : ℝ) + 1 + 30 + offDiagFutureConst)
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active, offDiagPairMass_future_le,
    eventually_polylog_rpow_le_M_P0 C_p0 1 (show eta0 / 400 < (1 : ℝ) / 8 by norm_num [eta0])] with
    n hn3 hcut_a hsetup hlong_pos hlongR hoff_fut hpoly
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hcut_n : cutoff0 ≤ n := hcut_a.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 400) :=
    Real.one_le_rpow hnR (by norm_num [eta0])
  have hgrid := sc₀_grid_eq n
  have hside := sc₀_side_eq n
  intro t ht k order hk step st hact
  set r := step / k
  set z := coordinate order hk step
  set rev := revealed order step
  set p := roundProbs (sc₀ n) r st.state
  rw [p0Active, decide_eq_true_eq] at hact
  obtain ⟨hgood, hrev_e3⟩ := hact
  obtain ⟨hrt, hreach, hgp, hP0, hfg, _⟩ := hgood
  have hrR : r < R₀ n := by omega
  have hlong_p : ∀ w, 0 < st.state.longSurvival w := hlong_pos r st.state hreach hgp
  have hp0 : ∀ u, 0 ≤ p u :=
    roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) (fun u => (hlong_p u).le)
  have hp1 : ∀ u, p u ≤ 1 := roundProbs_le_one (sc₀ n) r st.state
  have hfresh : z ∉ rev := coordinate_fresh order hk step
  rw [BernoulliDoobExposure.gap_eq_expected_difference p rev st.bits hfresh]
  by_cases hzC : z.val ∈ candidates (sc₀ n) r st.state
  · have hzG : z.val ∈ RawNibbleTarget.grid n := hgrid ▸ z.2
    obtain ⟨_, hz_rect, hz_open⟩ := (mem_candidates_iff _ _ _ _).mp hzC
    have hz_act : z.val ∈ activeVertices n r := rectangle_subset_activeVertices n r hz_rect
    have hR_all : ∀ w ∈ openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle (t + 1)),
        1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st.state w := by
      intro w hw
      obtain ⟨_, hw_rect, hw_open⟩ := (mem_openInRectangle _ _ _ _).mp hw
      have hw_act : w ∈ activeVertices n r :=
        activeVertices_anti (by omega : r ≤ t + 1) (rectangle_subset_activeVertices n (t + 1) hw_rect)
      exact hlongR r hrR st.state hreach hP0 w hw_act hw_open
    let G := openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle (t + 1))
    let f : Point → ℝ := fun w => 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state w)
    have hf_nn : ∀ w, 0 ≤ f w := fun w =>
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r w) (hlong_p w).le))
    let coeff : ℝ := certifiedVertexCap * compStepRatio⁻¹
    have hcoeff_nn : 0 ≤ coeff :=
      mul_nonneg p0_certifiedVertexCap_nonneg (inv_nonneg.mpr compStepRatio_pos.le)
    have habs : |BernoulliDoobExposure.expectation p rev st.bits
          (fun x => p0Score n t r st.state (Function.update x z true) -
            p0Score n t r st.state (Function.update x z false))| ≤
        BernoulliDoobExposure.expectation p rev st.bits
          (fun x => |p0Score n t r st.state (Function.update x z true) -
            p0Score n t r st.state (Function.update x z false)|) := by
      unfold BernoulliDoobExposure.expectation
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)]
    have hpt : ∀ x : (sc₀ n).grid → Bool,
        PrefixBernoulli.kernel p rev st.bits x ≠ 0 →
        |p0Score n t r st.state (Function.update x z true) -
          p0Score n t r st.state (Function.update x z false)| ≤
        coeff * (
          (∑ w ∈ G, if w = z.val then f w else 0) +
          (∑ w ∈ G, if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then f w else 0) +
          (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then f w else 0) +
          (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then f w else 0) +
          (∑ u : (sc₀ n).grid, if u ∉ rev then
              (if x u = true then (1 : ℝ) else 0) *
                event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) u
            else 0)) := by
      intro x hkx
      have hagree : ∀ u ∈ rev, x u = st.bits u := by
        intro u hu
        by_contra hne
        apply hkx
        unfold PrefixBernoulli.kernel
        refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
        simp [PrefixBernoulli.coordinate, hu, hne]
      have hfl := p0Score_flip_le_affected hcut_n hrt st.state x z hzC hlong_p hR_all
      refine hfl.trans ?_
      have hterm_le : ∀ w ∈ G,
          (if vertexAffected n r st.state x z w then coeff / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state w) else 0) ≤
          coeff * (
            (if w = z.val then f w else 0) +
            (if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then f w else 0) +
            (if w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then f w else 0) +
            (if w ≠ z.val ∧ ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then f w else 0) +
            (if w ≠ z.val then
              ∑ u : (sc₀ n).grid,
                if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then (if x u = true then f w else 0) else 0
            else 0)) := by
        intro w _
        have hcf : coeff / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state w) = coeff * f w := by
          dsimp only [f]; ring
        have hfw_nn : 0 ≤ f w := hf_nn w
        have h5_nn : 0 ≤ (if w ≠ z.val then
              ∑ u : (sc₀ n).grid,
                if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then (if x u = true then f w else 0) else 0
            else 0) := by
          split_ifs
          · exact Finset.sum_nonneg fun u _ => by split_ifs <;> linarith
          · exact le_rfl
        have h1_nn : 0 ≤ (if w = z.val then f w else 0) := by split_ifs <;> linarith
        have h2_nn : 0 ≤ (if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then f w else 0) := by split_ifs <;> linarith
        have h3_nn : 0 ≤ (if w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then f w else 0) := by split_ifs <;> linarith
        have h4_nn : 0 ≤ (if w ≠ z.val ∧ ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then f w else 0) := by split_ifs <;> linarith
        by_cases ha : vertexAffected n r st.state x z w
        · rw [ite_eq_left ha, hcf]
          refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
          by_cases hwz : w = z.val
          · rw [ite_eq_left hwz]; linarith
          · rcases ha with h1 | h2 | h3 | ⟨u, hxu, huC, huw, huz, hdet⟩
            · exact absurd h1 hwz
            · rw [if_pos (And.intro hwz h2)]; linarith
            · rw [if_pos (And.intro hwz h3)]; linarith
            · by_cases hurev : u ∈ rev
              · have hbu : st.bits u = true := by rw [← hagree u hurev]; exact hxu
                have hc4 : w ≠ z.val ∧ ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 :=
                  ⟨hwz, u, hurev, hbu, huC, huw, huz, hdet⟩
                rw [if_pos hc4]; linarith
              · have hge : f w ≤ ∑ u' : (sc₀ n).grid,
                    if u' ∉ rev ∧ u'.val ∈ candidates (sc₀ n) r st.state ∧ u'.val ≠ w ∧ u' ≠ z ∧ det w z.val u'.val = 0
                    then (if x u' = true then f w else 0) else 0 := by
                  calc
                    f w = if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                        then (if x u = true then f w else 0) else 0 := by
                          simp [hurev, huC, huw, huz, hdet, hxu]
                    _ ≤ _ := Finset.single_le_sum
                      (f := fun u' : (sc₀ n).grid =>
                        if u' ∉ rev ∧ u'.val ∈ candidates (sc₀ n) r st.state ∧ u'.val ≠ w ∧ u' ≠ z ∧ det w z.val u'.val = 0
                        then (if x u' = true then f w else 0) else 0)
                      (fun _ _ => by split_ifs <;> first | exact hfw_nn | exact le_rfl) (Finset.mem_univ u)
                rw [if_pos hwz]; linarith
        · rw [ite_eq_right ha]
          exact mul_nonneg hcoeff_nn (by linarith)
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
      simp only [Finset.sum_add_distrib]
      refine add_le_add le_rfl ?_
      -- Swap double sum for the unrevealed Type II term and match `event3Weight`
      have hswap : (∑ w ∈ G, if w ≠ z.val then
          ∑ u : (sc₀ n).grid,
            if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
            then (if x u = true then f w else 0) else 0
          else 0) =
          ∑ u : (sc₀ n).grid, if u ∉ rev then
            (if x u = true then (1 : ℝ) else 0) *
              event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) u
          else 0 := by
        have h1 : (∑ w ∈ G, if w ≠ z.val then
            ∑ u : (sc₀ n).grid,
              if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then (if x u = true then f w else 0) else 0
            else 0) =
            ∑ w ∈ G, ∑ u : (sc₀ n).grid,
              if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u ≠ z ∧
                 w ≠ z.val ∧ w ≠ u.val ∧ det z.val u.val w = 0 ∧ x u = true
              then f w else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hwz : w = z.val
          · simp [hwz]
          · rw [ite_eq_left hwz]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hdet_iff : det w z.val u.val = 0 ↔ det z.val u.val w = 0 := by
              unfold det; constructor <;> intro h <;> linarith
            have huw_iff : u.val ≠ w ↔ w ≠ u.val := ne_comm
            by_cases hcond : u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u ≠ z ∧
                w ≠ u.val ∧ det z.val u.val w = 0
            · obtain ⟨h1, h2, h3, h4, h5⟩ := hcond
              have hleft : u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 :=
                ⟨h1, h2, huw_iff.mpr h4, h3, hdet_iff.mpr h5⟩
              rw [if_pos hleft]
              by_cases hxu : x u = true
              · simp [h1, h2, h3, hwz, h4, h5, hxu]
              · simp [h1, h2, h3, hwz, h4, h5, hxu]
            · have hleft : ¬ (u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0) := by
                rintro ⟨h1, h2, h4, h3, h5⟩
                exact hcond ⟨h1, h2, h3, huw_iff.mp h4, hdet_iff.mp h5⟩
              have hright : ¬ (u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u ≠ z ∧
                  w ≠ z.val ∧ w ≠ u.val ∧ det z.val u.val w = 0 ∧ x u = true) := by
                rintro ⟨h1, h2, h3, _, h4, h5, _⟩
                exact hcond ⟨h1, h2, h3, h4, h5⟩
              rw [if_neg hleft, if_neg hright]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hurev : u ∉ rev
        · rw [ite_eq_left hurev]
          by_cases hxu : x u = true
          · rw [ite_eq_left hxu, one_mul]
            unfold event3Weight
            have huz_iff : u ≠ z ↔ u.val ≠ z.val := ⟨fun h heq => h (Subtype.ext heq), fun h heq => h (congrArg Subtype.val heq)⟩
            by_cases hc : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ z.val
            · rw [ite_eq_left hc, Finset.sum_filter]
              refine Finset.sum_congr rfl fun w _ => ?_
              have huz : u ≠ z := huz_iff.mpr hc.2
              simp [hurev, hc.1, huz, hxu, f]
            · rw [ite_eq_right hc]
              refine Finset.sum_eq_zero fun w _ => ?_
              rw [if_neg]
              rintro ⟨_, h2, h3, _, _, _, _⟩
              exact hc ⟨h2, huz_iff.mp h3⟩
          · rw [ite_eq_right hxu, zero_mul]
            refine Finset.sum_eq_zero fun w _ => by simp [hxu]
        · rw [ite_eq_right hurev]
          refine Finset.sum_eq_zero fun w _ => by simp [hurev]
      exact hswap.le
    -- Take conditional expectation over unrevealed bits
    have hexp_le : BernoulliDoobExposure.expectation p rev st.bits
          (fun x => |p0Score n t r st.state (Function.update x z true) -
            p0Score n t r st.state (Function.update x z false)|) ≤
        coeff * (
          (∑ w ∈ G, if w = z.val then f w else 0) +
          (∑ w ∈ G, if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then f w else 0) +
          (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then f w else 0) +
          (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then f w else 0) +
          (∑ u : (sc₀ n).grid, if u ∉ rev then
              p u * event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) u
            else 0)) := by
      have h1 : BernoulliDoobExposure.expectation p rev st.bits
            (fun x => |p0Score n t r st.state (Function.update x z true) -
              p0Score n t r st.state (Function.update x z false)|) ≤
          BernoulliDoobExposure.expectation p rev st.bits (fun x => coeff * (
            (∑ w ∈ G, if w = z.val then f w else 0) +
            (∑ w ∈ G, if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then f w else 0) +
            (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then f w else 0) +
            (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then f w else 0) +
            (∑ u : (sc₀ n).grid, if u ∉ rev then
                (if x u = true then (1 : ℝ) else 0) *
                  event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) u
              else 0))) := by
        unfold BernoulliDoobExposure.expectation
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hkx : PrefixBernoulli.kernel p rev st.bits x = 0
        · simp [hkx]
        · exact mul_le_mul_of_nonneg_left (hpt x hkx) (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)
      refine h1.trans_eq ?_
      unfold BernoulliDoobExposure.expectation
      set c14 : ℝ :=
        (∑ w ∈ G, if w = z.val then f w else 0) +
        (∑ w ∈ G, if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then f w else 0) +
        (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then f w else 0) +
        (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then f w else 0)
      have hker1 : (∑ x : (sc₀ n).grid → Bool, PrefixBernoulli.kernel p rev st.bits x) = 1 :=
        PrefixBernoulli.kernel_sum p rev st.bits
      have hsplit : ∀ x : (sc₀ n).grid → Bool,
          PrefixBernoulli.kernel p rev st.bits x * (coeff * (c14 +
            ∑ u : (sc₀ n).grid, if u ∉ rev then
              (if x u = true then (1 : ℝ) else 0) *
                event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) u
            else 0)) =
          PrefixBernoulli.kernel p rev st.bits x * (coeff * c14) +
          coeff * ∑ u : (sc₀ n).grid, if u ∉ rev then
            PrefixBernoulli.kernel p rev st.bits x * (if x u = true then (1 : ℝ) else 0) *
              event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) u
          else 0 := by
        intro x
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∉ rev <;> simp [hu]; ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hker1, one_mul, ← Finset.mul_sum,
        Finset.sum_comm, ← mul_add]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u ∉ rev
      · simp only [ite_eq_left hu]
        rw [← Finset.sum_mul]
        congr 1
        have h := BernoulliDoobExposure.expectation_split p rev st.bits hu
          (fun x => if x u = true then (1 : ℝ) else 0)
        unfold BernoulliDoobExposure.onBit BernoulliDoobExposure.expectation at h
        dsimp only at h
        have ht_eq : (∑ x : (sc₀ n).grid → Bool,
            PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u true) x *
              (if x u = true then (1 : ℝ) else 0)) = 1 := by
          calc
            _ = ∑ x : (sc₀ n).grid → Bool,
                PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u true) x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hxu : x u = true
              · simp [hxu]
              · have hk0 : PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u true) x = 0 := by
                  unfold PrefixBernoulli.kernel
                  refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
                  simp [PrefixBernoulli.coordinate, hxu]
                simp [hk0]
            _ = 1 := PrefixBernoulli.kernel_sum _ _ _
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
        rw [ht_eq, hf_eq, mul_one, mul_zero, add_zero] at h
        exact h
      · simp [hu]
    -- Bound each of the 5 terms by `C_i * (1 + log n) * n^(eta0/400)`
    have hT1 : (∑ w ∈ G, if w = z.val then f w else 0) ≤ (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
      have h1 : (∑ w ∈ G, if w = z.val then f w else 0) ≤ f z.val := by
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact hf_nn z.val
      have hcomp_ge : (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator (sc₀ n) r st.state z.val := by
        rcases hP0 with ⟨hr0, hst0⟩ | hP
        · rw [show r = 0 from hr0, hst0]
          have hc1 : compensator (sc₀ n) 0 initial z.val = 1 := by
            change compensator (certifiedSchedule cutoff0 eta0 n) 0 initial z.val = 1
            rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n]
            exact NibbleClockWeights.schedule_compensator_initial _ _
          rw [hc1]
          exact Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
        · exact (P_p0 hP).2.2 z.val hzC
      have hprod_ge1 : (1 : ℝ) ≤ ((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state z.val := by
        rw [hside]
        have hmul := mul_le_mul_of_nonneg_left hcomp_ge hn_pos.le
        have hpow_ge : (1 : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) := by
          calc
            (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) + (-((249 : ℝ) / 250) - eta0 / 10)) :=
              Real.one_le_rpow hnR (by norm_num [eta0])
            _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) :=
              Real.rpow_add hn_pos _ _
            _ = (n : ℝ) * (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) := by rw [Real.rpow_one]
        exact hpow_ge.trans hmul
      have hfz_le1 : f z.val ≤ 1 := div_le_one_of_le₀ hprod_ge1 (by linarith)
      have h1_le : (1 : ℝ) ≤ (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
        simpa only [one_mul] using mul_le_mul h1log hpow_ge1 zero_le_one (by linarith)
      exact (h1.trans hfz_le1).trans h1_le
    have hT2 : (∑ w ∈ G, if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then f w else 0) ≤
        ((shortDirections cutoff0).card : ℝ) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
      have hsub_sum : (∑ w ∈ G, if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then f w else 0) ≤
          ∑ d' ∈ shortDirections cutoff0, ∑ w ∈ G.filter (fun w => w ≠ z.val ∧ detFromLine w d' z.val = 0), f w := by
        calc
          _ = ∑ w ∈ G.filter (fun w => w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0), f w := by
              rw [Finset.sum_filter]
          _ ≤ ∑ w ∈ (shortDirections cutoff0).biUnion (fun d' => G.filter (fun w => w ≠ z.val ∧ detFromLine w d' z.val = 0)), f w := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => hf_nn w)
              intro w hw
              obtain ⟨hwG, hwz, d', hd', hdet⟩ := Finset.mem_filter.mp hw
              exact Finset.mem_biUnion.mpr ⟨d', hd', Finset.mem_filter.mpr ⟨hwG, hwz, hdet⟩⟩
          _ ≤ _ := sum_biUnion_le_of_nonneg _ _ f hf_nn
      have hper_d : ∀ d' ∈ shortDirections cutoff0,
          (∑ w ∈ G.filter (fun w => w ≠ z.val ∧ detFromLine w d' z.val = 0), f w) ≤ (n : ℝ) ^ (eta0 / 400) :=
        fun d' hd' => futureLineWeight_shortDir_le hn1 hcut_a (hshort r) (fun v => (hlong_p v).le) hfg hzG hd'
      have hsum_d : (∑ d' ∈ shortDirections cutoff0,
          ∑ w ∈ G.filter (fun w => w ≠ z.val ∧ detFromLine w d' z.val = 0), f w) ≤
          ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 400) := by
        calc
          _ ≤ ∑ _d' ∈ shortDirections cutoff0, (n : ℝ) ^ (eta0 / 400) := Finset.sum_le_sum hper_d
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      refine (hsub_sum.trans hsum_d).trans ?_
      have hnn : 0 ≤ ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 400) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)
      calc
        ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 400)
          = (((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 400)) * 1 := (mul_one _).symm
        _ ≤ (((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 400)) * (1 + Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1log hnn
        _ = ((shortDirections cutoff0).card : ℝ) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by ring
    have hT3 : (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then f w else 0) ≤
        (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
      have heq : (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then f w else 0) =
          futureActiveWeight n r st.state (t + 1) z.val := by
        unfold futureActiveWeight
        have hG_eq : G = ((sc₀ n).grid ∩ (sc₀ n).rectangle (t + 1)).filter
            (fun w => OpenFlipWitness.IsOpen (st.state.raw : Set Point) w) := rfl
        rw [hG_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases ho : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w
        · simp [ho, f]
        · simp [ho]
      rw [heq]
      exact hfg.2.2 (t + 1) (Or.inl rfl) z.val hzG
    have hT4 : (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
          u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then f w else 0) ≤
        30 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
      have hle_rev : (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then f w else 0) ≤
          ∑ u ∈ rev, if st.bits u = true then
            event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) u
          else 0 := by
        have h1 : (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then f w else 0) ≤
            ∑ w ∈ G, ∑ u ∈ rev,
              if st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u ≠ z ∧
                 w ≠ z.val ∧ w ≠ u.val ∧ det z.val u.val w = 0
              then f w else 0 := by
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases hc : w ≠ z.val ∧ ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
          · rw [ite_eq_left hc]
            obtain ⟨hwz, u, hurev, hbu, huC, huw, huz, hdet⟩ := hc
            have hdet' : det z.val u.val w = 0 := by unfold det at hdet ⊢; linarith
            calc
              f w = if st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u ≠ z ∧
                    w ≠ z.val ∧ w ≠ u.val ∧ det z.val u.val w = 0 then f w else 0 := by
                  simp [hbu, huC, huz, hwz, huw.symm, hdet']
              _ ≤ _ := Finset.single_le_sum
                (f := fun u' : (sc₀ n).grid =>
                  if st.bits u' = true ∧ u'.val ∈ candidates (sc₀ n) r st.state ∧ u' ≠ z ∧
                      w ≠ z.val ∧ w ≠ u'.val ∧ det z.val u'.val w = 0 then f w else 0)
                (fun _ _ => by split_ifs <;> first | exact hf_nn w | exact le_rfl) hurev
          · rw [ite_eq_right hc]
            exact Finset.sum_nonneg fun u _ => by split_ifs <;> linarith [hf_nn w]
        refine h1.trans_eq ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hbu : st.bits u = true
        · rw [ite_eq_left hbu]
          unfold event3Weight
          have huz_iff : u ≠ z ↔ u.val ≠ z.val := ⟨fun h heq => h (Subtype.ext heq), fun h heq => h (congrArg Subtype.val heq)⟩
          by_cases hc : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ z.val
          · rw [ite_eq_left hc, Finset.sum_filter]
            refine Finset.sum_congr rfl fun w _ => ?_
            simp [hbu, hc.1, huz_iff.mpr hc.2, f]
          · rw [ite_eq_right hc]
            refine Finset.sum_eq_zero fun w _ => ?_
            rw [if_neg]
            rintro ⟨_, h2, h3, _, _, _⟩
            exact hc ⟨h2, huz_iff.mp h3⟩
        · rw [ite_eq_right hbu]
          exact Finset.sum_eq_zero fun w _ => by simp [hbu]
      exact hle_rev.trans (hrev_e3 hzC)
    have hT5 : (∑ u : (sc₀ n).grid, if u ∉ rev then
          p u * event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) u
        else 0) ≤
        offDiagFutureConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
      have he3_nn : ∀ u : (sc₀ n).grid, 0 ≤ event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) u :=
        event3Weight_nonneg (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) (hshort r) (fun v => (hlong_p v).le)
      have hinc_le1 : (sc₀ n).increment r ≤ 1 := by
        have hle := certifiedSchedule_increment_le cutoff0 eta0 n r hn1
        have hr1 : (n : ℝ) ^ (-eta0 / 5) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
        exact hle.trans hr1
      have hle_od : (∑ u : (sc₀ n).grid, if u ∉ rev then
            p u * event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) u
          else 0) ≤
          (sc₀ n).increment r * offDiagPairMass (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) := by
        unfold offDiagPairMass
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        have hpu_le : p u ≤ (sc₀ n).increment r * f u.val := by
          dsimp only [p, f]
          unfold roundProbs sampling
          split_ifs
          · exact (min_le_right _ _).trans_eq (by ring)
          · exact mul_nonneg (hinc r) (hf_nn u.val)
        by_cases hu : u ∉ rev
        · rw [ite_eq_left hu]
          exact (mul_le_mul_of_nonneg_right hpu_le (he3_nn u)).trans_eq (by ring)
        · rw [ite_eq_right hu]
          exact mul_nonneg (hinc r) (mul_nonneg (hf_nn u.val) (he3_nn u))
      have hoff_bound := hoff_fut r hrR st.state hreach hP0 (t + 1) (t + 1) (t + 1)
        (Or.inl rfl) (by omega) ht hfg z.val hz_act hz_open
      have hoff_nn : 0 ≤ offDiagPairMass (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) := by
        unfold offDiagPairMass
        exact Finset.sum_nonneg fun u _ => mul_nonneg (hf_nn u.val) (he3_nn u)
      calc
        _ ≤ (sc₀ n).increment r * offDiagPairMass (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) := hle_od
        _ ≤ 1 * offDiagPairMass (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) :=
            mul_le_mul_of_nonneg_right hinc_le1 hoff_nn
        _ = offDiagPairMass (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) := one_mul _
        _ ≤ offDiagFutureConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := hoff_bound
    have hsum_all : coeff * (
          (∑ w ∈ G, if w = z.val then f w else 0) +
          (∑ w ∈ G, if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then f w else 0) +
          (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then f w else 0) +
          (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then f w else 0) +
          (∑ u : (sc₀ n).grid, if u ∉ rev then
              p u * event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) u
            else 0)) ≤ C_p0 * (1 + Real.log (n : ℝ)) ^ 1 * (n : ℝ) ^ (eta0 / 400) := by
      have h5 : (∑ w ∈ G, if w = z.val then f w else 0) +
          (∑ w ∈ G, if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then f w else 0) +
          (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then f w else 0) +
          (∑ w ∈ G, if w ≠ z.val ∧ ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then f w else 0) +
          (∑ u : (sc₀ n).grid, if u ∉ rev then
              p u * event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle (t + 1)) u
            else 0) ≤
          (1 + ((shortDirections cutoff0).card : ℝ) + 1 + 30 + offDiagFutureConst) *
            (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
        refine (add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5).trans_eq ?_
        simp only [add_mul, one_mul]
      exact (mul_le_mul_of_nonneg_left h5 hcoeff_nn).trans_eq (by dsimp only [C_p0, coeff]; ring)
    exact ((habs.trans hexp_le).trans hsum_all).trans hpoly
  · have hzero : BernoulliDoobExposure.expectation p rev st.bits
        (fun x => p0Score n t r st.state (Function.update x z true) -
          p0Score n t r st.state (Function.update x z false)) = 0 := by
      unfold BernoulliDoobExposure.expectation
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [p0Score_flip_noncandidate n t r st.state x z hzC, sub_self, mul_zero]
    rw [hzero, abs_zero]
    exact (M_P0_pos hn1).le

end NibbleP0BitExposure
