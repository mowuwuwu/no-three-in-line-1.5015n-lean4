import NibbleG3Observable

/-! Decomposition of `longBlockers` and `longRatio` into on-line (`L`) and off-line (`Lᶜ`)
components for a medium-direction line `L = lineVertices plan.grid v d`, and the exact
one-sided cancellation inequality `medLineFactor / longRatio ≤ 1 / longRatioOffLine`. -/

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
open NibbleG3UpperBridge NibbleG3Observable NibbleOverlapFactors NibbleDirectionIndependence
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine PrefixBernoulli Filter
open scoped BigOperators Classical Topology

namespace NibbleG3LineFactor

private theorem schedule_grid_eq (p : Plan) : (schedule p).grid = p.grid := rfl
private theorem schedule_longDirection_eq (p : Plan) (w z : Point) :
    (schedule p).longDirection w z = (p.cutoff < stepSize w z) := rfl

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst

/-! ### On-line / off-line split of `longBlockers` and `longRatio` -/

noncomputable def longBlockersOnLine (sc : Schedule) (r : ℕ) (st : State)
    (L : Finset Point) (w : Point) : Finset Point := by
  classical
  exact (longBlockers sc r st w).filter fun z => z ∈ L

noncomputable def longBlockersOffLine (sc : Schedule) (r : ℕ) (st : State)
    (L : Finset Point) (w : Point) : Finset Point := by
  classical
  exact (longBlockers sc r st w).filter fun z => z ∉ L

noncomputable def longRatioOnLine (plan : Plan) (r : ℕ) (st : State)
    (L : Finset Point) (w : Point) : ℝ :=
  survivalProduct (fun z : (schedule plan).grid => sampling (schedule plan) r st z.val)
    (liftGrid (schedule plan).grid (longBlockersOnLine (schedule plan) r st L w))

noncomputable def longRatioOffLine (plan : Plan) (r : ℕ) (st : State)
    (L : Finset Point) (w : Point) : ℝ :=
  survivalProduct (fun z : (schedule plan).grid => sampling (schedule plan) r st z.val)
    (liftGrid (schedule plan).grid (longBlockersOffLine (schedule plan) r st L w))

noncomputable def avoidLongOffLine (plan : Plan) (r : ℕ) (st : State)
    (L : Finset Point) (w : Point) (bits : (schedule plan).grid → Bool) : ℝ := by
  classical
  exact if ∀ z ∈ liftGrid (schedule plan).grid (longBlockersOffLine (schedule plan) r st L w),
      bits z = false then 1 else 0

theorem longBlockers_disjoint_on_off (sc : Schedule) (r : ℕ) (st : State)
    (L : Finset Point) (w : Point) :
    Disjoint (longBlockersOnLine sc r st L w) (longBlockersOffLine sc r st L w) := by
  classical
  refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
  exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

theorem longBlockers_eq_union_on_off (sc : Schedule) (r : ℕ) (st : State)
    (L : Finset Point) (w : Point) :
    longBlockers sc r st w =
      longBlockersOnLine sc r st L w ∪ longBlockersOffLine sc r st L w := by
  classical
  ext z
  simp only [longBlockersOnLine, longBlockersOffLine, Finset.mem_union, Finset.mem_filter]
  tauto

theorem longRatio_eq_mul_on_off (plan : Plan) (r : ℕ) (st : State)
    (L : Finset Point) (w : Point) :
    longRatio plan r st w =
      longRatioOnLine plan r st L w * longRatioOffLine plan r st L w := by
  classical
  let sc := schedule plan
  unfold longRatio longRatioOnLine longRatioOffLine survivalProduct
  have hunion : liftGrid sc.grid (longBlockers sc r st w) =
      liftGrid sc.grid (longBlockersOnLine sc r st L w) ∪
        liftGrid sc.grid (longBlockersOffLine sc r st L w) := by
    ext z
    simp only [Finset.mem_union, mem_liftGrid, longBlockersOnLine, longBlockersOffLine,
      Finset.mem_filter]
    tauto
  have hdisj : Disjoint (liftGrid sc.grid (longBlockersOnLine sc r st L w))
      (liftGrid sc.grid (longBlockersOffLine sc r st L w)) := by
    refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
    exact (Finset.mem_filter.mp ((mem_liftGrid _ _ _).mp h2)).2
      (Finset.mem_filter.mp ((mem_liftGrid _ _ _).mp h1)).2
  rw [hunion, Finset.prod_union hdisj]

theorem longRatioOnLine_nonneg (plan : Plan) (r : ℕ) (st : State)
    (L : Finset Point) (w : Point) :
    0 ≤ longRatioOnLine plan r st L w := by
  unfold longRatioOnLine survivalProduct
  exact Finset.prod_nonneg fun z _ => sub_nonneg.mpr (sampling_le_one (schedule plan) r st z.val)

theorem longRatioOnLine_le_one (plan : Plan) (r : ℕ) (st : State)
    (L : Finset Point) (w : Point)
    (hinc : 0 ≤ (schedule plan).increment r)
    (hshort : ∀ z, 0 ≤ (schedule plan).shortSurvival r z)
    (hlong : ∀ z, 0 ≤ st.longSurvival z) :
    longRatioOnLine plan r st L w ≤ 1 := by
  unfold longRatioOnLine survivalProduct
  calc
    ∏ z ∈ liftGrid (schedule plan).grid (longBlockersOnLine (schedule plan) r st L w),
        (1 - sampling (schedule plan) r st z.val)
      ≤ ∏ _z ∈ liftGrid (schedule plan).grid (longBlockersOnLine (schedule plan) r st L w),
          (1 : ℝ) :=
        Finset.prod_le_prod₀
          (fun z _ => sub_nonneg.mpr (sampling_le_one _ _ _ _))
          (fun z _ => sub_le_self 1 (sampling_nonneg _ _ _ _ hinc (hshort z.val) (hlong z.val)))
    _ = 1 := by simp

theorem longRatioOffLine_nonneg (plan : Plan) (r : ℕ) (st : State)
    (L : Finset Point) (w : Point) :
    0 ≤ longRatioOffLine plan r st L w := by
  unfold longRatioOffLine survivalProduct
  exact Finset.prod_nonneg fun z _ => sub_nonneg.mpr (sampling_le_one (schedule plan) r st z.val)

theorem longRatio_le_longRatioOffLine (plan : Plan) (r : ℕ) (st : State)
    (L : Finset Point) (w : Point)
    (hinc : 0 ≤ (schedule plan).increment r)
    (hshort : ∀ z, 0 ≤ (schedule plan).shortSurvival r z)
    (hlong : ∀ z, 0 ≤ st.longSurvival z) :
    longRatio plan r st w ≤ longRatioOffLine plan r st L w := by
  rw [longRatio_eq_mul_on_off plan r st L w]
  calc
    longRatioOnLine plan r st L w * longRatioOffLine plan r st L w
      ≤ 1 * longRatioOffLine plan r st L w :=
        mul_le_mul_of_nonneg_right (longRatioOnLine_le_one plan r st L w hinc hshort hlong)
          (longRatioOffLine_nonneg plan r st L w)
    _ = longRatioOffLine plan r st L w := one_mul _

/-! ### Exact identification of on-line blockers on a medium line -/

private theorem det_zero_iff_detFromLine_zero {v d w z u : Point}
    (hd_ne : d ≠ (0, 0)) (hvw : detFromLine v d w = 0) (hvz : detFromLine v d z = 0)
    (hzw : z ≠ w) :
    det w z u = 0 ↔ detFromLine v d u = 0 := by
  have hwz : detFromLine w d z = 0 := (detFromLine_sub_eq hvw z).trans hvz
  rw [← detFromLine_sub_eq hvw u]
  constructor
  · intro hdet
    have h1 : (z.1 - w.1) * detFromLine w d u = 0 := by
      unfold det at hdet
      unfold detFromLine at hwz ⊢
      linear_combination d.1 * hdet + (u.1 - w.1) * hwz
    have h2 : (z.2 - w.2) * detFromLine w d u = 0 := by
      unfold det at hdet
      unfold detFromLine at hwz ⊢
      linear_combination d.2 * hdet + (u.2 - w.2) * hwz
    by_contra hn
    exact hzw (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hn))
      (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hn)))
  · intro hwu
    have h1 : d.1 * det w z u = 0 := by
      unfold detFromLine at hwu hwz
      unfold det
      linear_combination (z.1 - w.1) * hwu - (u.1 - w.1) * hwz
    have h2 : d.2 * det w z u = 0 := by
      unfold detFromLine at hwu hwz
      unfold det
      linear_combination (z.2 - w.2) * hwu - (u.2 - w.2) * hwz
    by_contra hn
    exact hd_ne (Prod.ext ((mul_eq_zero.mp h1).resolve_right hn)
      ((mul_eq_zero.mp h2).resolve_right hn))

/-- For distinct `w, z` on `L = lineVertices plan.grid v d`, when `w ∉ st.raw` and
`st.raw ⊆ plan.grid`, the old witnesses on the line through `w, z` equal `L ∩ st.raw`. -/
theorem witnesses_eq_inter_of_mem_line (plan : Plan) (st : State) {v d w z : Point}
    (hprim : Int.gcd d.1 d.2 = 1) (hvw : detFromLine v d w = 0)
    (hvz : detFromLine v d z = 0) (hzw : z ≠ w)
    (hsub : st.raw ⊆ plan.grid) (hw_not_raw : w ∉ st.raw) :
    witnesses st w z = lineVertices plan.grid v d ∩ st.raw := by
  classical
  have hd_ne : d ≠ (0, 0) := by
    intro h0; rw [h0] at hprim; simp at hprim
  ext u
  simp only [witnesses, lineVertices, Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro ⟨hu_raw, _, hdet⟩
    exact ⟨⟨hsub hu_raw, (det_zero_iff_detFromLine_zero hd_ne hvw hvz hzw).mp hdet⟩, hu_raw⟩
  · rintro ⟨⟨_, hdu⟩, hu_raw⟩
    have huw : u ≠ w := fun h => hw_not_raw (h ▸ hu_raw)
    exact ⟨hu_raw, huw, (det_zero_iff_detFromLine_zero hd_ne hvw hvz hzw).mpr hdu⟩

/-- Any two distinct points on a medium line (`plan.cutoff < directionSize d`) form a
long direction under `schedule plan`. -/
theorem longDirection_of_mem_line (plan : Plan) {v d w z : Point}
    (hprim : Int.gcd d.1 d.2 = 1) (hd_gt : plan.cutoff < directionSize d)
    (hvw : detFromLine v d w = 0) (hvz : detFromLine v d z = 0) (hzw : z ≠ w) :
    (schedule plan).longDirection w z := by
  rw [schedule_longDirection_eq]
  have hd_ne : d ≠ (0, 0) := by
    intro h0; rw [h0] at hprim; simp at hprim
  have hdir : w ≠ pointAt w d 1 := by
    intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp [pointAt] at h₁ h₂
    exact hd_ne (Prod.ext (by omega) (by omega))
  have hdet' : det w (pointAt w d 1) z = 0 := by
    have hwz : detFromLine w d z = 0 := (detFromLine_sub_eq hvw z).trans hvz
    simpa [det, detFromLine, pointAt] using hwz
  have hsize : stepSize w (pointAt w d 1) = directionSize d := by
    simp [stepSize, displacementGCD, pointAt, hprim]
  have heq := NibbleGammaSystem.stepSize_eq_of_det_zero hdir hzw.symm hdet'
  simpa [← heq, hsize] using hd_gt

/-- When `L` does not have exactly one raw point, there are no on-line long blockers. -/
theorem longBlockersOnLine_eq_empty_of_card_ne_one (plan : Plan) (r : ℕ) (st : State)
    {v d w : Point} (hprim : Int.gcd d.1 d.2 = 1) (hvw : detFromLine v d w = 0)
    (hsub : st.raw ⊆ plan.grid) (hw_not_raw : w ∉ st.raw)
    (hne : (lineVertices plan.grid v d ∩ st.raw).card ≠ 1) :
    longBlockersOnLine (schedule plan) r st (lineVertices plan.grid v d) w = ∅ := by
  classical
  ext z
  simp only [longBlockersOnLine, longBlockers, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨⟨_, hzw, _, hcard⟩, hzL⟩
  have hvz : detFromLine v d z = 0 := (Finset.mem_filter.mp hzL).2
  rw [witnesses_eq_inter_of_mem_line plan st hprim hvw hvz hzw hsub hw_not_raw] at hcard
  exact hne hcard

/-- When `L` has exactly one raw point, the on-line long blockers of `w` are exactly
`(candidates sc r st ∩ L).erase w`. -/
theorem longBlockersOnLine_eq_erase_of_card_eq_one (plan : Plan) (r : ℕ) (st : State)
    {v d w : Point} (hprim : Int.gcd d.1 d.2 = 1) (hd_gt : plan.cutoff < directionSize d)
    (hvw : detFromLine v d w = 0) (hsub : st.raw ⊆ plan.grid) (hw_not_raw : w ∉ st.raw)
    (hcard : (lineVertices plan.grid v d ∩ st.raw).card = 1) :
    longBlockersOnLine (schedule plan) r st (lineVertices plan.grid v d) w =
      (candidates (schedule plan) r st ∩ lineVertices plan.grid v d).erase w := by
  classical
  ext z
  simp only [longBlockersOnLine, longBlockers, Finset.mem_filter, Finset.mem_erase,
    Finset.mem_inter]
  constructor
  · rintro ⟨⟨hzC, hzw, _, _⟩, hzL⟩
    exact ⟨hzw, hzC, hzL⟩
  · rintro ⟨hzw, hzC, hzL⟩
    have hvz : detFromLine v d z = 0 := (Finset.mem_filter.mp hzL).2
    refine ⟨⟨hzC, hzw, longDirection_of_mem_line plan hprim hd_gt hvw hvz hzw, ?_⟩, hzL⟩
    rw [witnesses_eq_inter_of_mem_line plan st hprim hvw hvz hzw hsub hw_not_raw]
    exact hcard

/-- Product helper: `survivalProduct` on `liftGrid sc.grid S` equals `∏ z ∈ S, (1 - sampling z)`
whenever `S ⊆ sc.grid`. -/
private theorem survivalProduct_liftGrid_eq (sc : Schedule) (r : ℕ) (st : State)
    (S : Finset Point) (hS : S ⊆ sc.grid) :
    survivalProduct (fun z : sc.grid => sampling sc r st z.val) (liftGrid sc.grid S) =
      ∏ z ∈ S, (1 - sampling sc r st z) := by
  classical
  unfold survivalProduct
  refine Finset.prod_bij (fun (z : sc.grid) _ => z.val) ?_ ?_ ?_ ?_
  · intro z hz; exact (mem_liftGrid sc.grid S z).mp hz
  · intro a _ b _ h; exact Subtype.ext h
  · intro z hz
    exact ⟨⟨z, hS hz⟩, (mem_liftGrid sc.grid S ⟨z, hS hz⟩).mpr hz, rfl⟩
  · intro _ _; rfl

/-- Exact product identity when `(L ∩ st.raw).card = 1`:
`medLineFactor = (if w ∈ candidates ∩ L then 1 - sampling w else 1) * longRatioOnLine`. -/
theorem medLineFactor_eq_mul_longRatioOnLine (plan : Plan) (r : ℕ) (st : State)
    {v d w : Point} (hprim : Int.gcd d.1 d.2 = 1) (hd_gt : plan.cutoff < directionSize d)
    (hvw : detFromLine v d w = 0) (hsub : st.raw ⊆ plan.grid) (hw_not_raw : w ∉ st.raw)
    (hcard : (lineVertices plan.grid v d ∩ st.raw).card = 1) :
    let sc := schedule plan
    let L := lineVertices plan.grid v d
    medLineFactor sc L r st =
      (if w ∈ candidates sc r st ∩ L then 1 - sampling sc r st w else 1) *
        longRatioOnLine plan r st L w := by
  classical
  intro sc L
  have hS_sub : (candidates sc r st ∩ L).erase w ⊆ sc.grid := by
    intro z hz
    have hzC := (Finset.mem_inter.mp (Finset.mem_erase.mp hz).2).1
    exact ((mem_candidates_iff sc r st z).mp hzC).1
  have hon : longRatioOnLine plan r st L w =
      ∏ z ∈ (candidates sc r st ∩ L).erase w, (1 - sampling sc r st z) := by
    unfold longRatioOnLine
    rw [longBlockersOnLine_eq_erase_of_card_eq_one plan r st hprim hd_gt hvw hsub hw_not_raw hcard]
    exact survivalProduct_liftGrid_eq sc r st ((candidates sc r st ∩ L).erase w) hS_sub
  rw [hon]
  unfold medLineFactor
  rw [ite_eq_left hcard]
  split_ifs with hwCL
  · exact (Finset.mul_prod_erase (candidates sc r st ∩ L) (fun z => 1 - sampling sc r st z) hwCL).symm
  · rw [one_mul, Finset.erase_eq_of_notMem hwCL]

/-- **Core one-sided cancellation inequality**: on any medium line `L` with `w ∈ L \ st.raw`,
`medLineFactor sc L r st ≤ longRatioOnLine plan r st L w`. -/
theorem medLineFactor_le_longRatioOnLine (plan : Plan) (r : ℕ) (st : State)
    {v d w : Point} (hprim : Int.gcd d.1 d.2 = 1) (hd_gt : plan.cutoff < directionSize d)
    (hvw : detFromLine v d w = 0) (hsub : st.raw ⊆ plan.grid) (hw_not_raw : w ∉ st.raw)
    (hinc : 0 ≤ (schedule plan).increment r)
    (hshort : ∀ z, 0 ≤ (schedule plan).shortSurvival r z)
    (hlong : ∀ z, 0 ≤ st.longSurvival z) :
    medLineFactor (schedule plan) (lineVertices plan.grid v d) r st ≤
      longRatioOnLine plan r st (lineVertices plan.grid v d) w := by
  classical
  let sc := schedule plan
  let L := lineVertices plan.grid v d
  by_cases hcard : (L ∩ st.raw).card = 1
  · rw [medLineFactor_eq_mul_longRatioOnLine plan r st hprim hd_gt hvw hsub hw_not_raw hcard]
    have hfactor_le : (if w ∈ candidates sc r st ∩ L then 1 - sampling sc r st w else 1) ≤ 1 := by
      split_ifs
      · exact sub_le_self 1 (sampling_nonneg sc r st w hinc (hshort w) (hlong w))
      · exact le_rfl
    calc
      (if w ∈ candidates sc r st ∩ L then 1 - sampling sc r st w else 1) *
          longRatioOnLine plan r st L w
        ≤ 1 * longRatioOnLine plan r st L w :=
          mul_le_mul_of_nonneg_right hfactor_le (longRatioOnLine_nonneg plan r st L w)
      _ = longRatioOnLine plan r st L w := one_mul _
  · have hempty : longBlockersOnLine sc r st L w = ∅ :=
      longBlockersOnLine_eq_empty_of_card_ne_one plan r st hprim hvw hsub hw_not_raw hcard
    have hon1 : longRatioOnLine plan r st L w = 1 := by
      unfold longRatioOnLine survivalProduct
      rw [hempty]
      have hl : liftGrid sc.grid ∅ = ∅ := by
        ext z; simp [mem_liftGrid]
      rw [hl, Finset.prod_empty]
    have hfac1 : medLineFactor sc L r st = 1 := by
      unfold medLineFactor; exact ite_eq_right hcard
    rw [hon1, hfac1]

/-- **Divided cancellation inequality**: when `0 < longRatio plan r st w`,
`medLineFactor sc L r st / longRatio plan r st w ≤ 1 / longRatioOffLine plan r st L w`. -/
theorem medLineFactor_div_longRatio_le (plan : Plan) (r : ℕ) (st : State)
    {v d w : Point} (hprim : Int.gcd d.1 d.2 = 1) (hd_gt : plan.cutoff < directionSize d)
    (hvw : detFromLine v d w = 0) (hsub : st.raw ⊆ plan.grid) (hw_not_raw : w ∉ st.raw)
    (hinc : 0 ≤ (schedule plan).increment r)
    (hshort : ∀ z, 0 ≤ (schedule plan).shortSurvival r z)
    (hlong : ∀ z, 0 ≤ st.longSurvival z)
    (hRpos : 0 < longRatio plan r st w) :
    medLineFactor (schedule plan) (lineVertices plan.grid v d) r st / longRatio plan r st w ≤
      1 / longRatioOffLine plan r st (lineVertices plan.grid v d) w := by
  let L := lineVertices plan.grid v d
  have hmul : longRatio plan r st w = longRatioOnLine plan r st L w * longRatioOffLine plan r st L w :=
    longRatio_eq_mul_on_off plan r st L w
  have hon_nn : 0 ≤ longRatioOnLine plan r st L w := longRatioOnLine_nonneg plan r st L w
  have hoff_nn : 0 ≤ longRatioOffLine plan r st L w := longRatioOffLine_nonneg plan r st L w
  have hon_pos : 0 < longRatioOnLine plan r st L w := by
    by_contra hle
    have h0 : longRatioOnLine plan r st L w = 0 := le_antisymm (not_lt.mp hle) hon_nn
    rw [h0, zero_mul] at hmul
    linarith
  have hoff_pos : 0 < longRatioOffLine plan r st L w := by
    by_contra hle
    have h0 : longRatioOffLine plan r st L w = 0 := le_antisymm (not_lt.mp hle) hoff_nn
    rw [h0, mul_zero] at hmul
    linarith
  rw [hmul, div_le_div_iff₀ (mul_pos hon_pos hoff_pos) hoff_pos, one_mul]
  have hle := medLineFactor_le_longRatioOnLine plan r st hprim hd_gt hvw hsub hw_not_raw
    hinc hshort hlong
  exact mul_le_mul_of_nonneg_right hle hoff_pos.le

/-! ### Off-line avoidance indicator and its exact expectation -/

/-- If `w` stays open off `L` after transitioning with `bits`, then no off-line long blocker
of `w` was drawn. -/
theorem avoidLongOffLine_eq_one_of_isOpenExceptLine (plan : Plan) (r : ℕ) (st : State)
    {v d w : Point} (bits : (schedule plan).grid → Bool)
    (hopen : IsOpenExceptLine v d ((transition (schedule plan) r st bits).raw : Set Point) w) :
    avoidLongOffLine plan r st (lineVertices plan.grid v d) w bits = 1 := by
  classical
  let sc := schedule plan
  let L := lineVertices plan.grid v d
  unfold avoidLongOffLine
  refine ite_eq_left fun z hz => ?_
  by_contra hne
  have htrue : bits z = true := Bool.eq_true_of_not_eq_false hne
  have hz_off := (mem_liftGrid sc.grid (longBlockersOffLine sc r st L w) z).mp hz
  have hz_lb := (Finset.mem_filter.mp hz_off).1
  have hz_notL : z.val ∉ L := (Finset.mem_filter.mp hz_off).2
  have hz_det_ne : detFromLine v d z.val ≠ 0 := by
    intro h0
    have hzG : z.val ∈ plan.grid := by rw [← schedule_grid_eq plan]; exact z.property
    exact hz_notL (Finset.mem_filter.mpr ⟨hzG, h0⟩)
  have hz_cand : z.val ∈ candidates sc r st := (Finset.mem_filter.mp hz_lb).1
  have hcard1 : (witnesses st w z.val).card = 1 := (Finset.mem_filter.mp hz_lb).2.2.2
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (witnesses st w z.val).card)
  have hu_raw : u ∈ st.raw := (Finset.mem_filter.mp hu).1
  have hdet_wzu : det w z.val u = 0 := (Finset.mem_filter.mp hu).2.2
  have hz_drawn : z.val ∈ drawn sc r st (liftBits sc.grid bits) :=
    Finset.mem_filter.mpr ⟨hz_cand, (liftBits_at sc.grid bits z).trans htrue⟩
  have hz_out : z.val ∈ (transition sc r st bits).raw := Finset.mem_union_right _ hz_drawn
  have hu_out : u ∈ (transition sc r st bits).raw := Finset.mem_union_left _ hu_raw
  have hzu_ne : z.val ≠ u := fun heq =>
    Finset.disjoint_left.mp (drawn_disjoint_raw sc r st (liftBits sc.grid bits)) hz_drawn
      (heq ▸ hu_raw)
  exact hopen.2 z.val hz_out u hu_out hzu_ne (Or.inl hz_det_ne) hdet_wzu

/-- Exact expectation of `avoidLongOffLine / longRatioOffLine` is `1`. -/
theorem expect_avoidLongOffLine_div_longRatioOffLine (plan : Plan) (r : ℕ) (st : State)
    (L : Finset Point) (w : Point) (hRatio : longRatioOffLine plan r st L w ≠ 0) :
    expect (roundProbs (schedule plan) r st)
      (fun bits => avoidLongOffLine plan r st L w bits / longRatioOffLine plan r st L w) = 1 := by
  classical
  let sc := schedule plan
  let B := liftGrid sc.grid (longBlockersOffLine sc r st L w)
  have hcyl := include_avoid_cylinder (roundProbs sc r st) ∅ B (Finset.disjoint_empty_left B)
  simp only [Finset.notMem_empty, false_implies, implies_true, true_and,
    Finset.prod_empty, one_mul] at hcyl
  have habs : expect (roundProbs sc r st) (avoidLongOffLine plan r st L w) =
      longRatioOffLine plan r st L w := by
    change (∑ bits : sc.grid → Bool, law (roundProbs sc r st) bits *
      (if ∀ z ∈ B, bits z = false then (1 : ℝ) else 0)) = ∏ z ∈ B, (1 - roundProbs sc r st z)
    simpa only [mul_ite, mul_one, mul_zero] using hcyl
  change expect (roundProbs sc r st)
    (fun bits => avoidLongOffLine plan r st L w bits * (longRatioOffLine plan r st L w)⁻¹) = 1
  rw [expect_mul_const, habs, mul_inv_cancel₀ hRatio]

end NibbleG3LineFactor
