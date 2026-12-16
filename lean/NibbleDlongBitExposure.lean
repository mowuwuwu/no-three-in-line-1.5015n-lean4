import NibbleDlongDrift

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
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

open NibbleQlongJumpBounds

namespace NibbleDlongBitExposure

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

private theorem dlongBitPlan_cutoff (n : ℕ) : (certifiedPlan cutoff0 eta0 n).cutoff = cutoff0 := rfl

private theorem dlongBitSchedule_grid (plan : Plan) : (schedule plan).grid = plan.grid := rfl
private theorem dlongBitSchedule_side (plan : Plan) : (schedule plan).side = plan.side := rfl
private theorem dlongBitSchedule_increment (plan : Plan) (r : ℕ) :
    (schedule plan).increment r = plan.increment r := rfl
private theorem dlongBitSchedule_rectangle (plan : Plan) (r : ℕ) :
    (schedule plan).rectangle r = plan.rectangle r := rfl

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst
attribute [local irreducible] qlongAConst qlongBConst qlongStepConst
attribute [local irreducible] compStepRatio wMaxConst
attribute [local irreducible] qlongLineOrder qlongActOrder




private theorem transition_raw_update_of_mem_dlong (sc : Schedule) (r : ℕ) (st : State)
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
    rw [liftBits, dite_eq_left hzG]
    have hsub : (⟨z.val, hzG⟩ : sc.grid) = z := Subtype.ext rfl
    rw [hsub, Function.update_self]
  · constructor
    · rintro (h | ⟨huC, huB⟩)
      · exact Or.inr (Or.inl h)
      · right; right
        refine ⟨huC, ?_⟩
        have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
        rw [liftBits, dite_eq_left huG] at huB ⊢
        have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
        rw [Function.update_of_ne hne] at huB ⊢
        exact huB
    · rintro (h | h | ⟨huC, huB⟩)
      · exact absurd h huz
      · exact Or.inl h
      · right
        refine ⟨huC, ?_⟩
        have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
        rw [liftBits, dite_eq_left huG] at huB ⊢
        have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
        rw [Function.update_of_ne hne] at huB ⊢
        exact huB

private theorem transition_eq_update_of_not_mem_dlong (sc : Schedule) (r : ℕ) (st : State)
    (y : sc.grid → Bool) (z : sc.grid) (hz : z.val ∉ candidates sc r st) :
    transition sc r st (Function.update y z true) =
      transition sc r st (Function.update y z false) := by
  have hdrawn : drawn sc r st (liftBits sc.grid (Function.update y z true)) =
      drawn sc r st (liftBits sc.grid (Function.update y z false)) := by
    ext u
    simp only [drawn, Finset.mem_filter]
    constructor
    · rintro ⟨huC, huB⟩
      refine ⟨huC, ?_⟩
      have huz : u ≠ z.val := fun h => hz (h ▸ huC)
      have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
      rw [liftBits, dite_eq_left huG] at huB ⊢
      have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
      rw [Function.update_of_ne hne] at huB ⊢
      exact huB
    · rintro ⟨huC, huB⟩
      refine ⟨huC, ?_⟩
      have huz : u ≠ z.val := fun h => hz (h ▸ huC)
      have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
      rw [liftBits, dite_eq_left huG] at huB ⊢
      have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
      rw [Function.update_of_ne hne] at huB ⊢
      exact huB
  dsimp only [transition, advance]
  rw [hdrawn]

private theorem transition_longSurvival_eq_dlong (sc : Schedule) (r : ℕ) (st : State)
    (y₁ y₂ : sc.grid → Bool) :
    (transition sc r st y₁).longSurvival = (transition sc r st y₂).longSurvival := rfl

private theorem isOpen_and_harmonic_preserved_of_not_vertexAffected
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
    transition_raw_update_of_mem_dlong (sc₀ n) r st y z hzC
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
          rw [liftBits, dite_eq_left huG] at huB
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
    rw [dlongBitPlan_cutoff n]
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


open NibbleDlongDrift NibbleQlongJumpBounds

/-- The one-sided deviation threshold for the long-neighborhood count. -/
noncomputable def boundary_dlong (n : ℕ) : ℝ :=
  (1 / 4) * (n : ℝ) ^ (-(eta0 / 20))

noncomputable abbrev M_dlong := M_qlong

noncomputable abbrev V_dlong := V_qlong

theorem dlong_freedman_tail_le (CM CV : ℝ) (hCM : 0 < CM) (hCV : 0 < CV) :
    ∀ᶠ n : ℕ in atTop,
      2 * Real.exp (-(min (boundary_dlong n ^ 2 / V_dlong CV n)
          (boundary_dlong n / M_dlong CM n)) / 4) ≤ 2 * (n : ℝ) ^ (-25 : ℝ) := by
  filter_upwards [qlong_freedman_tail_le CM CV hCM hCV, eventually_ge_atTop (1 : ℕ)] with n h hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 ≤ M_dlong CM n :=
    mul_nonneg (mul_nonneg hCM.le (sq_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hv : 0 ≤ V_dlong CV n :=
    mul_nonneg (mul_nonneg hCV.le (pow_nonneg (by linarith [Real.log_nonneg hnR]) _))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hb : boundary_qlong n ≤ boundary_dlong n := by
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])) (by norm_num)
  have hb0 : 0 ≤ boundary_qlong n := mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hm' := div_le_div_of_nonneg_right hb hm
  have hv' := div_le_div_of_nonneg_right (pow_le_pow_left₀ hb0 hb 2) hv
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two).trans h
  have hmin := min_le_min hv' hm'
  linarith only [hmin]

/-- Flipping the center is invisible to the leave-one-out score. -/
theorem dlongObservable_flip_center (n m r : ℕ) (st : State) (y : (sc₀ n).grid → Bool)
    (v : (sc₀ n).grid) :
    dlongObservable n m (r + 1) (transition (sc₀ n) r st (Function.update y v true)) v.val =
      dlongObservable n m (r + 1) (transition (sc₀ n) r st (Function.update y v false)) v.val := by
  apply dlongObservable_advance_congr
  intro w h
  unfold liftBits
  split_ifs with hw
  · have hne : (⟨w, hw⟩ : (sc₀ n).grid) ≠ v := fun heq => h (congrArg Subtype.val heq)
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
  · rfl

/-- Noncandidate coordinates do not change the round state. -/
theorem dlongObservable_flip_noncandidate (n m r : ℕ) (st : State) (v : Point)
    (y : (sc₀ n).grid → Bool) (z : (sc₀ n).grid) (hz : z.val ∉ candidates (sc₀ n) r st) :
    dlongObservable n m (r + 1) (transition (sc₀ n) r st (Function.update y z true)) v =
      dlongObservable n m (r + 1) (transition (sc₀ n) r st (Function.update y z false)) v := by
  rw [transition_eq_update_of_not_mem_dlong _ _ _ _ _ hz]

/-- A pivot can change its long-neighborhood status only on its long line
through the center, or change the compensated vertex weight through one of
the four existing affected-vertex events. -/
def dlongAffected (n r : ℕ) (st : State) (y : (sc₀ n).grid → Bool)
    (v : Point) (z : (sc₀ n).grid) (w : Point) : Prop :=
  (aStar0 n < stepSize v w ∧ det v w z.val = 0) ∨
    ((witnesses (transition (sc₀ n) r st (Function.update y z false)) v w).card = 1 ∧
      vertexAffected n r st y z w)

theorem dlongObservable_flip_le_affected {n r m : ℕ} (hcut : cutoff0 ≤ n) (hr : r + 1 ≤ m)
    (st : State) (v z : (sc₀ n).grid) (y : (sc₀ n).grid → Bool)
    (hv : v.val ∉ st.raw) (hy : y v = false) (hzv : z ≠ v)
    (hz : z.val ∈ candidates (sc₀ n) r st)
    (hlong : ∀ x, 0 < st.longSurvival x)
    (hR : ∀ w ∈ openInRectangle (sc₀ n) st ((sc₀ n).rectangle m),
      1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st w) :
    |dlongObservable n m (r + 1) (transition (sc₀ n) r st (Function.update y z true)) v.val -
      dlongObservable n m (r + 1) (transition (sc₀ n) r st (Function.update y z false)) v.val| ≤
      ∑ w ∈ openInRectangle (sc₀ n) st ((sc₀ n).rectangle m),
        if dlongAffected n r st y v.val z w then
          (certifiedVertexCap * compStepRatio⁻¹) / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)
        else 0 := by
  let sc := sc₀ n
  let plan := certifiedPlan cutoff0 eta0 n
  let out (b : Bool) := transition sc r st (Function.update y z b)
  let G := openInRectangle sc st (sc.rectangle m)
  let test (b : Bool) (w : Point) :=
    w ∈ activeLongNeighborhood sc (r + 1) (out b) (aStar0 n) v.val (sc.rectangle m)
  let weight (b : Bool) (w : Point) :=
    vertexHarmonic plan (out b).raw (r + 1) m w /
      (((sc.side : ℝ) * compensator sc (r + 1) (out b) w))
  have hsc : schedule plan = sc := NibbleMedLineGamma.schedule_certifiedPlan_eq n
  have hsurv (w : Point) : compensator sc (r + 1) (out true) w =
      compensator sc (r + 1) (out false) w := rfl
  have hvout (b : Bool) : v.val ∉ (out b).raw := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hv h
    · have hbit := (Finset.mem_filter.mp h).2
      rw [liftBits_at sc.grid (Function.update y z b) v, Function.update_of_ne hzv.symm, hy] at hbit
      contradiction
  have hraw (b : Bool) : st.raw ⊆ (out b).raw := fun _ hw => Finset.mem_union_left _ hw
  have hsub (b : Bool) : ∀ w, test b w → w ∈ G := by
    intro w hw
    obtain ⟨hg, hr, ho⟩ := (mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw).1
    exact (mem_openInRectangle _ _ _ _).mpr ⟨hg, hr,
      OpenFlipWitness.isOpen_of_subset (fun _ hx => hraw b hx) ho⟩
  have hobs (b : Bool) : dlongObservable n m (r + 1) (out b) v.val =
      ∑ w ∈ G, if test b w then weight b w else 0 := by
    have hN : activeLongNeighborhood sc (r + 1) (leaveOutState (out b) v.val) (aStar0 n) v.val (sc.rectangle m) =
        activeLongNeighborhood sc (r + 1) (out b) (aStar0 n) v.val (sc.rectangle m) := by
      have he : (leaveOutState (out b) v.val).raw = (out b).raw := Finset.erase_eq_of_notMem (hvout b)
      ext w
      simp only [activeLongNeighborhood, Finset.mem_filter, mem_openInRectangle, he]
      have hw : witnesses (leaveOutState (out b) v.val) v.val w = witnesses (out b) v.val w := by
        unfold witnesses
        rw [he]
      rw [hw]
    unfold dlongObservable leaveOutLongWeight
    change (∑ w ∈ activeLongNeighborhood (schedule plan) (r + 1) (leaveOutState (out b) v.val) (aStar0 n)
      v.val (sc.rectangle m), _) = _
    rw [hsc, hN, ← Finset.sum_filter]
    have he : G.filter (test b) =
        activeLongNeighborhood sc (r + 1) (out b) (aStar0 n) v.val (sc.rectangle m) := by
      ext w
      exact ⟨fun hw => (Finset.mem_filter.mp hw).2, fun hw => Finset.mem_filter.mpr ⟨hsub b w hw, hw⟩⟩
    rw [he]
    refine Finset.sum_congr rfl fun w _ => ?_
    have he' : (leaveOutState (out b) v.val).raw = (out b).raw := Finset.erase_eq_of_notMem (hvout b)
    rw [he']
    rfl
  have ho_test (b : Bool) (w : Point) (hw : test b w) :
      OpenFlipWitness.IsOpen ((out b).raw : Set Point) w :=
    ((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw).1).2.2
  have hbnd (w : Point) (hw : w ∈ G) (b : Bool) :
      (if test b w then weight b w else 0) ∈ Set.Icc 0
        ((certifiedVertexCap * compStepRatio⁻¹) / (((sc.side : ℝ) * compensator sc r st w))) := by
    have hcomp : 0 < compensator sc r st w := by
      unfold compensator
      rw [← hsc, schedule_shortSurvival_eq]
      exact mul_pos (shortWeight_pos plan r w) (hlong w)
    have hstep := compensator_step_ge_ratio hcut st (Function.update y z b) w (hlong w).le (hR w hw)
    have hprod : 0 < compStepRatio * compensator sc r st w := mul_pos compStepRatio_pos hcomp
    have hden : 0 ≤ (sc.side : ℝ) * compensator sc (r + 1) (out b) w :=
      mul_nonneg (Nat.cast_nonneg _) (hprod.le.trans hstep)
    have hcap : 0 ≤ certifiedVertexCap := by
      unfold certifiedVertexCap
      exact mul_nonneg zero_le_two (pow_nonneg (zero_le_one.trans one_le_shortFactorCap) _)
    have hu : 0 ≤ (certifiedVertexCap * compStepRatio⁻¹) / ((sc.side : ℝ) * compensator sc r st w) :=
      div_nonneg (mul_nonneg hcap (inv_nonneg.mpr compStepRatio_pos.le)) (mul_nonneg (Nat.cast_nonneg _) hcomp.le)
    by_cases htest : test b w
    · have hh := certified_vertexHarmonic_bounds hcut hr (out b) w (ho_test b w htest)
      rw [ite_eq_left htest]
      refine ⟨div_nonneg (certifiedHarmonicLower_pos.le.trans hh.1) hden, ?_⟩
      have hq := one_div_le_one_div_of_le hprod hstep
      let a := (sc.side : ℝ)
      let c := compensator sc r st w
      let d := compensator sc (r + 1) (out b) w
      have ha : 0 ≤ a := Nat.cast_nonneg _
      have hid (p a d : ℝ) : p / (a * d) = p * a⁻¹ * (1 / d) := by ring
      calc
        weight b w ≤ certifiedVertexCap / (a * d) := div_le_div_of_nonneg_right hh.2 hden
        _ ≤ (certifiedVertexCap * compStepRatio⁻¹) / (a * c) := by
          rw [hid, hid]
          refine (mul_le_mul_of_nonneg_left hq (mul_nonneg hcap (inv_nonneg.mpr ha))).trans_eq ?_
          ring
    · rw [ite_eq_right htest]
      exact ⟨le_rfl, hu⟩
  change |dlongObservable n m (r + 1) (out true) v.val - dlongObservable n m (r + 1) (out false) v.val| ≤ _
  rw [hobs true, hobs false, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
  by_cases ha : dlongAffected n r st y v.val z w
  · rw [ite_eq_left ha]
    have h1 := hbnd w hw true
    have h0 := hbnd w hw false
    exact abs_le.mpr ⟨by linarith only [h1.1, h0.2], by linarith only [h1.2, h0.1]⟩
  · rw [ite_eq_right ha]
    have hana (hw : test false w) : ¬ vertexAffected n r st y z w :=
      fun h => ha (Or.inr ⟨(Finset.mem_filter.mp hw).2.2.2, h⟩)
    have hraw_eq : (out true).raw = insert z.val (out false).raw :=
      transition_raw_update_of_mem_dlong sc r st y z hz
    have hcount : aStar0 n < stepSize v.val w → witnesses (out true) v.val w = witnesses (out false) v.val w := by
      intro hl
      ext u
      simp only [witnesses, Finset.mem_filter, hraw_eq, Finset.mem_insert]
      constructor
      · rintro ⟨hu | hu, huv, hdet⟩
        · exact (ha (Or.inl ⟨hl, hu ▸ hdet⟩)).elim
        · exact ⟨hu, huv, hdet⟩
      · rintro ⟨hu, huv, hdet⟩
        exact ⟨Or.inr hu, huv, hdet⟩
    have hp : test false w → test true w := by
      intro hh
      obtain ⟨h0, hwv, hlong, hc⟩ := Finset.mem_filter.mp hh
      obtain ⟨hg, hr, ho⟩ := (mem_openInRectangle _ _ _ _).mp h0
      have hpres := isOpen_and_harmonic_preserved_of_not_vertexAffected (h := m) hz ho (hana hh)
      exact Finset.mem_filter.mpr ⟨(mem_openInRectangle _ _ _ _).mpr ⟨hg, hr, hpres.1⟩,
        hwv, hlong, (hcount hlong).symm ▸ hc⟩
    have hm : test true w → test false w := by
      intro hh
      obtain ⟨h0, hwv, hlong, hc⟩ := Finset.mem_filter.mp hh
      obtain ⟨hg, hr, ho⟩ := (mem_openInRectangle _ _ _ _).mp h0
      have ho' := OpenFlipWitness.isOpen_of_subset (show ((out false).raw : Set Point) ⊆ (out true).raw from
        fun u hu => by exact hraw_eq ▸ Finset.mem_insert_of_mem hu) ho
      exact Finset.mem_filter.mpr ⟨(mem_openInRectangle _ _ _ _).mpr ⟨hg, hr, ho'⟩,
        hwv, hlong, hcount hlong ▸ hc⟩
    by_cases h0 : test false w
    · rw [ite_eq_left h0, ite_eq_left (hp h0)]
      have heq := (isOpen_and_harmonic_preserved_of_not_vertexAffected (h := m) hz (ho_test false w h0) (hana h0)).2
      change |weight true w - weight false w| ≤ 0
      unfold weight
      rw [heq, hsurv, sub_self, abs_zero]
    · rw [ite_eq_right h0, ite_eq_right (fun hh => h0 (hm hh)), sub_self, abs_zero]



/-- The direct change in the long line through the center and the pivot
is covered by the existing future-rectangle G2 estimate. -/
theorem dlong_activation_line_weight_le (n r m : ℕ) (st : State) (v z : Point)
    (hv : v ∈ RawNibbleTarget.grid n) (hz : z ∈ RawNibbleTarget.grid n) (hvz : v ≠ z)
    (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w) (hlong : ∀ w, 0 ≤ st.longSurvival w)
    (hG2 : qlongFutureGood n r m m st) :
    (∑ w ∈ openInRectangle (sc₀ n) st ((sc₀ n).rectangle m),
      if aStar0 n < stepSize v w ∧ det v w z = 0 then
        1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) ≤
      (n : ℝ) ^ (-(eta0 / 8)) := by
  let G := openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)
  let F := G.filter (fun w => aStar0 n < stepSize v w ∧ det v w z = 0)
  change (∑ w ∈ G, if aStar0 n < stepSize v w ∧ det v w z = 0 then _ else 0) ≤ _
  rw [← Finset.sum_filter]
  change (∑ w ∈ F, _) ≤ _
  have hstep (w : Point) (hw : w ∈ F) : aStar0 n < stepSize v z := by
    obtain ⟨_, hw_step, hw_det⟩ := Finset.mem_filter.mp hw
    have hvw : v ≠ w := by
      intro heq
      subst w
      rw [stepSize_self_eq_zero] at hw_step
      omega
    rw [← NibbleGammaSystem.stepSize_eq_of_det_zero hvw hvz hw_det]
    exact hw_step
  by_cases hz_step : aStar0 n < stepSize v z
  · let B := g2Line n (v, z)
    have hB : F ⊆ B ∩ (sc₀ n).rectangle m := by
      intro w hw
      obtain ⟨hwG, _, hd⟩ := Finset.mem_filter.mp hw
      obtain ⟨hgrid, hrect, _⟩ := (mem_openInRectangle _ _ _ _).mp hwG
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨sc₀_grid_eq n ▸ hgrid, ?_⟩, hrect⟩
      show det v z w = 0
      rw [NibbleGammaSystem.det_swap_two, hd, neg_zero]
    have hcap := hG2.1 m (Or.inl rfl) (v, z) (Finset.mem_product.mpr ⟨hv, hz⟩) hz_step
    refine le_trans ?_ hcap
    unfold futureLineWeight
    refine (Finset.sum_congr rfl (fun w hw => ?_)).le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg hB (fun w _ _ => ?_))
    · have h := ((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw).1).2.2
      exact (ite_eq_left h).symm
    · split_ifs
      · exact div_nonneg zero_le_one
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
      · exact le_rfl
  · have he : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => hz_step (hstep w hw)
    rw [he, Finset.sum_empty]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _


/-- The off-axis overlap estimate counts future-rectangle vertices directly
in the raw witness set, so it does not depend on their current eligibility. -/
theorem dlong_old_offAxis_weight_le (n r m : ℕ) (st : State) (v z : Point)
    (hn : 1 ≤ n) (hrm : r ≤ m) (hv : v ∈ RawNibbleTarget.grid n)
    (hz : z ∈ RawNibbleTarget.grid n) (hvz : v ≠ z) (hP : P n r st) :
    (∑ w ∈ ((activeLongNeighborhood (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m)) ∩
        activeLongNeighborhood (sc₀ n) r st cutoff0 z ((sc₀ n).rectangle m)).filter (fun w => det v z w ≠ 0),
      1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)) ≤
      (n : ℝ) ^ (-(2 : ℝ) / 5 * eta0) := by
  let sc := sc₀ n
  let S := ((activeLongNeighborhood sc r st (aStar0 n) v (sc.rectangle m)) ∩
      activeLongNeighborhood sc r st cutoff0 z (sc.rectangle m)).filter (fun w => det v z w ≠ 0)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hopen (w : Point) (hw : w ∈ S) :
      w ∈ sc.grid ∧ w ∈ sc.rectangle m ∧ OpenFlipWitness.IsOpen (st.raw : Set Point) w := by
    have hwv := (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1
    exact (mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hwv).1
  let T := NibbleG4OverlapDrift.rawOverlap sc st v z
  have hcard : S.card ≤ T.card := by
    let f (w : Point) (hw : w ∈ S) : sc.grid := ⟨w, (hopen w hw).1⟩
    refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ S then f w hw
      else ⟨v, (sc₀_grid_eq n).symm ▸ hv⟩) ?_ ?_
    · intro w hw
      change w ∈ S at hw
      dsimp only
      rw [dite_eq_left hw]
      obtain ⟨hwS, hoff⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwv, hwz⟩ := Finset.mem_inter.mp hwS
      have hcv := (Finset.mem_filter.mp hwv).2.2.2
      have hcz := (Finset.mem_filter.mp hwz).2.2.2
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (witnesses st v w).card by omega)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (witnesses st z w).card by omega)
      have hab : a ≠ b := by
        intro heq
        subst b
        have hA := (Finset.mem_filter.mp ha).2.2
        have hB := (Finset.mem_filter.mp hb).2.2
        have h₁ : det w v a = 0 := by unfold det at hA ⊢; linear_combination -hA
        have h₂ : det w z a = 0 := by unfold det at hB ⊢; linear_combination -hB
        have hne : det w v z ≠ 0 := by
          intro h
          apply hoff
          unfold det at h ⊢
          linear_combination h
        have haz := eq_center_of_det_eq_zero hne h₁ h₂
        exact (hopen w hw).2.2.1 (haz ▸ (Finset.mem_filter.mp ha).1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoff, a, ha, b, hb, hab⟩
    · intro a ha b hb h
      change a ∈ S at ha
      change b ∈ S at hb
      dsimp only at h
      rw [dite_eq_left ha, dite_eq_left hb] at h
      exact congrArg Subtype.val h
  have hT := P_yov hP (v, z) (Finset.mem_product.mpr ⟨hv, hz⟩) hvz
  have hcardR : (S.card : ℝ) ≤ (n : ℝ) ^ (eta0 / 2) :=
    (show (S.card : ℝ) ≤ T.card by exact_mod_cast hcard).trans hT
  have hwt (w : Point) (hw : w ∈ S) :
      1 / (((sc.side : ℝ) * compensator sc r st w)) ≤ (n : ℝ) ^ (-(9 * eta0 / 10)) := by
    have hact := activeVertices_anti hrm (rectangle_subset_activeVertices n m (hopen w hw).2.1)
    have hside : sc.side = n := sc₀_side_eq n
    have hδ : sc.increment r ≤ ((sc.side : ℝ)) ^ (-eta0 / 5) := by
      rw [hside]
      exact certifiedSchedule_increment_le cutoff0 eta0 n r hn
    have h := NibbleReplayBridge.G4_inv_compensator_le sc r st w
      (by rw [hside]; exact hnR) eta0_pos alpha_le_one_sub_eta0 hδ
      (by rw [hside]; exact P_g2 hP w hact)
    simpa only [hside] using h
  calc
    _ ≤ ∑ _w ∈ S, (n : ℝ) ^ (-(9 * eta0 / 10)) := Finset.sum_le_sum hwt
    _ = (S.card : ℝ) * (n : ℝ) ^ (-(9 * eta0 / 10)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ (eta0 / 2) * (n : ℝ) ^ (-(9 * eta0 / 10)) :=
      mul_le_mul_of_nonneg_right hcardR (Real.rpow_nonneg hn_pos.le _)
    _ = _ := by rw [← Real.rpow_add hn_pos]; congr 1; ring


/-- Uniform current-rectangle sampling cap for a certified long line.
The initial state uses the lattice cardinality estimate. -/
theorem dlong_current_long_line_sample_le :
    ∀ᶠ n : ℕ in atTop, ∀ r st, ((r = 0 ∧ st = initial) ∨ P n r st) →
      (∀ w, 0 ≤ st.longSurvival w) →
      ∀ v w : Point, v ∈ RawNibbleTarget.grid n → w ∈ RawNibbleTarget.grid n →
      aStar0 n < stepSize v w →
      (∑ z ∈ ((candidates (sc₀ n) r st).filter (fun z => z ≠ v ∧ z ≠ w ∧ det v w z = 0)),
        sampling (sc₀ n) r st z) ≤ (sc₀ n).increment r * (n : ℝ) ^ (-(eta0 / 8)) := by
  have hlim : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ (-(eta0 / 8))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop
      (show 0 < eta0 / 8 by norm_num [eta0])).const_mul 2
  filter_upwards [eventually_ge_atTop (1 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    hlim.eventually_le_const zero_lt_one] with n hn hsetup hsmall
  obtain ⟨hside, hgrid, hinc, hshort⟩ := hsetup
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  intro r st hP0 hlong v w hv hw hstep
  let B := g2Line n (v, w)
  let T := (candidates (sc₀ n) r st).filter (fun z => z ≠ v ∧ z ≠ w ∧ det v w z = 0)
  have hsub : T ⊆ eligible (sc₀ n) r st B := by
    intro z hz
    obtain ⟨hcz, _, _, hdet⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_inter.mpr ⟨hcz, Finset.mem_filter.mpr
      ⟨hgrid ▸ ((mem_candidates_iff _ _ _ _).mp hcz).1, hdet⟩⟩
  have hbound : hittingWeight (sc₀ n) r st B ≤ (n : ℝ) ^ (-(eta0 / 8)) := by
    rcases hP0 with ⟨rfl, rfl⟩ | hP
    · unfold hittingWeight
      have hscale (z : Point) : 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial z) = 1 / (n : ℝ) := by
        have hc : compensator (sc₀ n) 0 initial z = 1 := by
          change compensator (certifiedSchedule cutoff0 eta0 n) 0 initial z = 1
          rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n]
          exact schedule_compensator_initial _ _
        rw [hc, mul_one, sc₀_side_eq]
      rw [Finset.sum_congr rfl (fun z _ => hscale z), Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hcard : ((eligible (sc₀ n) 0 initial B).card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - eta0 / 4) :=
        (show ((eligible (sc₀ n) 0 initial B).card : ℝ) ≤ B.card by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right).trans
        (g2line_card_le_of_aStar0_lt hn (pq := (v, w)) hstep)
      calc
        _ ≤ (2 * (n : ℝ) ^ (1 - eta0 / 4)) / n := div_le_div_of_nonneg_right hcard hn_pos.le
        _ = (2 * (n : ℝ) ^ (-(eta0 / 8))) * (n : ℝ) ^ (-(eta0 / 8)) := by
          have hdiv : (n : ℝ) ^ (1 - eta0 / 4) / (n : ℝ) = (n : ℝ) ^ (-(eta0 / 4)) := by
            calc
              _ = (n : ℝ) ^ (1 - eta0 / 4) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ ((1 - eta0 / 4) - 1) := (Real.rpow_sub hn_pos _ _).symm
              _ = _ := by congr 1; ring
          rw [mul_div_assoc, hdiv, mul_assoc, ← Real.rpow_add hn_pos]
          congr 2
          ring
        _ ≤ _ := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hn_pos.le (-(eta0 / 8)))
    · exact P_g2line hP (v, w) (Finset.mem_product.mpr ⟨hv, hw⟩) hstep
  have ha : 0 ≤ (sc₀ n).increment r := hinc r
  calc
    _ ≤ ∑ z ∈ T, (sc₀ n).increment r * (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st z)) :=
      Finset.sum_le_sum fun z _ => sampling_le_increment_mul_inverse _ _ _ _ ha (hshort r z) (hlong z)
    _ ≤ (sc₀ n).increment r * hittingWeight (sc₀ n) r st B := by
      unfold hittingWeight
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
        mul_nonneg ha (div_nonneg zero_le_one
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r z) (hlong z))))
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound ha


/-- Any selected subset of an open future long line inherits its certified
G2 cap. This is the common row and column input for Event 6. -/
theorem dlong_future_long_line_subset_weight_le (n r m : ℕ) (st : State)
    (v u : Point) (F : Finset Point) (hv : v ∈ RawNibbleTarget.grid n)
    (hu : u ∈ RawNibbleTarget.grid n) (hstep : aStar0 n < stepSize v u)
    (hsub : F ⊆ (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter (fun w => det v u w = 0))
    (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w) (hlong : ∀ w, 0 ≤ st.longSurvival w)
    (hG2 : qlongFutureGood n r m m st) :
    (∑ w ∈ F, 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)) ≤
      (n : ℝ) ^ (-(eta0 / 8)) := by
  let B := g2Line n (v, u)
  have hB : F ⊆ B ∩ (sc₀ n).rectangle m := by
    intro w hw
    obtain ⟨hG, hdet⟩ := Finset.mem_filter.mp (hsub hw)
    obtain ⟨hgrid, hrect, _⟩ := (mem_openInRectangle _ _ _ _).mp hG
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨sc₀_grid_eq n ▸ hgrid, hdet⟩, hrect⟩
  have hcap := hG2.1 m (Or.inl rfl) (v, u) (Finset.mem_product.mpr ⟨hv, hu⟩) hstep
  refine le_trans ?_ hcap
  unfold futureLineWeight
  refine (Finset.sum_congr rfl (fun w hw => ?_)).le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg hB (fun w _ _ => ?_))
  · have h := ((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp (hsub hw)).1).2.2
    exact (ite_eq_left h).symm
  · split_ifs
    · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
    · exact le_rfl

/-- Each possible new witness contributes at most the mass of its long line
to Event 5a, even when the future activation intersects an old active line. -/
theorem dlong_event5a_weight_le (n r m : ℕ) (st : State) (v z : Point) (u : (sc₀ n).grid)
    (hv : v ∈ RawNibbleTarget.grid n) (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w)
    (hlong : ∀ w, 0 ≤ st.longSurvival w) (hG2 : qlongFutureGood n r m m st) :
    event5aWeight (sc₀ n) r st (aStar0 n) v z ((sc₀ n).rectangle m) u ≤
      (n : ℝ) ^ (-(eta0 / 8)) := by
  unfold event5aWeight
  split_ifs with h
  · refine dlong_future_long_line_subset_weight_le n r m st v u.val _ hv
      (sc₀_grid_eq n ▸ u.property) h.2.2.2 ?_ hshort hlong hG2
    intro w hw
    obtain ⟨hwA, _, _, hdet⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwA).1, hdet⟩
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- The long-direction branch of Event 4 is covered by the same future
line estimate. Its short and medium directions require separate bounds. -/
theorem dlong_event4_long_weight_le (n r m : ℕ) (st : State) (v z : Point) (u : (sc₀ n).grid)
    (hz : z ∈ RawNibbleTarget.grid n) (hstep : aStar0 n < stepSize z u.val)
    (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w) (hlong : ∀ w, 0 ≤ st.longSurvival w)
    (hG2 : qlongFutureGood n r m m st) :
    event4Weight (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m) z u ≤
      (n : ℝ) ^ (-(eta0 / 8)) := by
  unfold event4Weight
  split_ifs
  · refine dlong_future_long_line_subset_weight_le n r m st z u.val _ hz
      (sc₀_grid_eq n ▸ u.property) hstep ?_ hshort hlong hG2
    intro w hw
    obtain ⟨hwA, _, _, hdet⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwA).1, hdet⟩
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _


/-- A line away from the center contains at most one active vertex per old
witness. Cq bounds these witnesses on its coded trace. -/
theorem dlong_old_line_card_le_of_Cq (n r m : ℕ) (st : State) (v z u : Point)
    (hv : v ∈ (sc₀ n).grid) (hz : z ∈ (sc₀ n).grid) (hu : u ∈ (sc₀ n).grid)
    (hvu : det z u v ≠ 0) (hraw : st.raw ⊆ (sc₀ n).grid) (hCq : Cq n r st) :
    (((activeLongNeighborhood (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m)).filter
        (fun w => det z u w = 0)).card : ℝ) ≤ (n : ℝ) ^ (eta0 / 10) := by
  let G := (sc₀ n).grid
  let S := (activeLongNeighborhood (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m)).filter
    (fun w => det z u w = 0)
  let B := codedTrace G z u
  let T := hittingVertices G v B ∩ st.raw
  have hzu : z ≠ u := by
    intro h
    subst u
    exact hvu (by simp [det])
  have hvB : v ∉ B := by
    unfold B codedTrace
    rw [ite_eq_right hzu]
    exact fun h => hvu (Finset.mem_filter.mp h).2
  have htest : (v, z, u) ∈ codedChecks G G :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hv, hv⟩,
      Finset.mem_product.mpr ⟨hz, hu⟩⟩, hvB⟩
  have hchoose (w : Point) (hw : w ∈ S) :
      ∃ a ∈ T, det v a w = 0 := by
    obtain ⟨hwA, hdet⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwO, _, _, hcard⟩ := Finset.mem_filter.mp hwA
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (witnesses st v w).card by omega)
    obtain ⟨har, hav, hcola⟩ := Finset.mem_filter.mp ha
    have hwB : w ∈ B := by
      unfold B codedTrace
      rw [ite_eq_right hzu]
      exact Finset.mem_filter.mpr ⟨((mem_openInRectangle _ _ _ _).mp hwO).1, hdet⟩
    have hcola' : det v a w = 0 := by rw [NibbleGammaSystem.det_swap_two, hcola, neg_zero]
    exact ⟨a, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨hraw har, hav, w, hwB, hcola'⟩, har⟩, hcola'⟩
  let f (w : Point) := if hw : w ∈ S then (hchoose w hw).choose else v
  have hf (w : Point) (hw : w ∈ S) : f w ∈ T ∧ det v (f w) w = 0 := by
    dsimp only [f]
    rw [dite_eq_left hw]
    exact (hchoose w hw).choose_spec
  have hcard : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn f (fun w hw => (hf w hw).1) ?_
    intro a ha b hb heq
    by_contra hab
    have hfa := hf a ha
    have hfb := hf b hb
    rw [← heq] at hfb
    have hne : v ≠ f a :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp hfa.1).1).2.1.symm
    have h₁ := (det_collinear_trans hne hab hfa.2 hfb.2).2 (det_self_left _ _)
    have h₂ := (det_collinear_trans hzu hab (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2).1 h₁
    exact hvu h₂
  exact (show (S.card : ℝ) ≤ T.card by exact_mod_cast hcard).trans (hCq (v, z, u) htest)


/-- Event 4's complementary short and medium directions are bounded
by the coded line count and the individual inverse-compensator cap. -/
theorem dlong_event4_weight_le (n r m : ℕ) (st : State) (v z : Point) (u : (sc₀ n).grid)
    (hn : 1 ≤ n) (hv : v ∈ (sc₀ n).grid) (hz : z ∈ (sc₀ n).grid)
    (hraw : st.raw ⊆ (sc₀ n).grid) (hCq : Cq n r st)
    (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w) (hlong : ∀ w, 0 ≤ st.longSurvival w)
    (hG2 : qlongFutureGood n r m m st)
    (hinv : ∀ w ∈ openInRectangle (sc₀ n) st ((sc₀ n).rectangle m),
      1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) ≤ (n : ℝ) ^ (-(9 * eta0 / 10))) :
    event4Weight (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m) z u ≤
      (n : ℝ) ^ (-(eta0 / 8)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  by_cases hzu : aStar0 n < stepSize z u.val
  · exact dlong_event4_long_weight_le n r m st v z u (sc₀_grid_eq n ▸ hz) hzu hshort hlong hG2
  unfold event4Weight
  split_ifs with h
  · let S := (activeLongNeighborhood (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m)).filter
      (fun w => w ≠ z ∧ w ≠ u.val ∧ det z u.val w = 0)
    change (∑ w ∈ S, _) ≤ _
    have hcard : (S.card : ℝ) ≤ (n : ℝ) ^ (eta0 / 10) := by
      by_cases hvL : det z u.val v = 0
      · have he : S = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro w hw
          obtain ⟨hA, hwz, _, hwL⟩ := Finset.mem_filter.mp hw
          obtain ⟨_, hwv, hstep, _⟩ := Finset.mem_filter.mp hA
          apply hzu
          have hstep_line : stepSize z u.val = stepSize z w :=
            NibbleGammaSystem.stepSize_eq_of_det_zero h.2.symm hwz.symm hwL
          by_cases hvz : v = z
          · simpa only [hvz, hstep_line] using hstep
          · have hdet : det v z w = 0 :=
              (det_collinear_trans h.2.symm hvz hvL (det_self_left _ _)).2 hwL
            have hsym (a b : Point) : stepSize a b = stepSize b a := by
              unfold stepSize displacementGCD directionSize
              rw [show b.1 - a.1 = -(a.1 - b.1) by omega,
                show b.2 - a.2 = -(a.2 - b.2) by omega]
              simp only [Int.gcd, Int.natAbs_neg]
            rw [NibbleGammaSystem.stepSize_eq_of_det_zero hwv.symm hvz (by
              rw [NibbleGammaSystem.det_swap_two, hdet, neg_zero]), hsym v z,
              ← NibbleGammaSystem.stepSize_eq_of_det_zero h.2.symm (Ne.symm hvz) hvL] at hstep
            exact hstep
        rw [he, Finset.card_empty, Nat.cast_zero]
        exact Real.rpow_nonneg hn_pos.le _
      · refine le_trans ?_ (dlong_old_line_card_le_of_Cq n r m st v z u.val hv hz u.property hvL hraw hCq)
        exact_mod_cast Finset.card_le_card (show S ⊆ _ from fun w hw =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.2.2⟩)
    calc
      _ ≤ ∑ _w ∈ S, (n : ℝ) ^ (-(9 * eta0 / 10)) := Finset.sum_le_sum fun w hw =>
        hinv w (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
      _ = (S.card : ℝ) * (n : ℝ) ^ (-(9 * eta0 / 10)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ (eta0 / 10) * (n : ℝ) ^ (-(9 * eta0 / 10)) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hn_pos.le _)
      _ ≤ _ := by
        rw [← Real.rpow_add hn_pos]
        exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
  · exact Real.rpow_nonneg hn_pos.le _

end NibbleDlongBitExposure
