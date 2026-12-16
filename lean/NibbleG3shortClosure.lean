import NibbleFreedmanFirstFailure
import NibbleConcreteEventOneClosure
import NibbleCqClosure
import NibbleG4CertifiedRoundDrift

/-! Closure of `Comp.g3short` and `TwoSidedG3shortBound` (providing `hδ` for `Comp.qlong` and `Comp.dlong`). -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open NibbleGammaSystem NibbleDirectionIndependence
open NibbleRoundDriftProbability NibbleOverlapFactors NibbleMartingaleAssembly NoThreeInLine.Activation PrefixBernoulli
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
open PrimitiveLineDivisors SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open NibbleCertifiedActiveCountClosure
open scoped BigOperators Classical Topology

namespace NibbleG3shortClosure

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
private theorem certifiedPlan_cutoff (n : ℕ) : (certifiedPlan cutoff0 eta0 n).cutoff = cutoff0 := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedPlan st c η m).cutoff = c := fun _ _ _ _ => rfl
  rw [certifiedPlan]
  exact h _ cutoff0 eta0 n

private theorem schedule_certifiedPlan_eq (n : ℕ) :
    schedule (certifiedPlan cutoff0 eta0 n) = sc₀ n := by
  unfold sc₀ certifiedPlan certifiedSchedule
  have hrect : ∀ (sts : List NibbleRectanglePlan.RectangleStage) (c : ℕ) (η : ℝ) (m : ℕ),
      NibbleRectanglePlan.rectangleSchedule sts c η m =
        schedule (subdividedPlan (sts.map (NibbleRectanglePlan.latticeStage m)) c η m) :=
    fun _ _ _ _ => rfl
  exact (hrect (stages fullLeaves) cutoff0 eta0 n).symm

private theorem certifiedPlan_grid_eq (n : ℕ) :
    (certifiedPlan cutoff0 eta0 n).grid = RawNibbleTarget.grid n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedPlan st c η m).grid = RawNibbleTarget.grid m := fun _ _ _ _ => rfl
  rw [certifiedPlan]
  exact h _ cutoff0 eta0 n

private theorem certifiedPlan_side_eq (n : ℕ) :
    (certifiedPlan cutoff0 eta0 n).side = n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedPlan st c η m).side = m := fun _ _ _ _ => rfl
  rw [certifiedPlan]
  exact h _ cutoff0 eta0 n

private theorem UShort_nonneg : 0 ≤ UShort := by
  unfold UShort
  exact mul_nonneg (by norm_num)
    (Real.log_nonneg ((le_div_iff₀ cShortGap_pos).mpr (by simpa using cShortGap_le_one)))

private theorem certified_increment_nonneg (n t : ℕ) :
    0 ≤ (certifiedPlan cutoff0 eta0 n).increment t := by
  have h : ∀ (p : Plan), p.increment t = (schedule p).increment t := fun _ => rfl
  rw [h, schedule_certifiedPlan_eq]
  unfold sc₀ certifiedSchedule NibbleRectanglePlan.rectangleSchedule
  exact subdividedSchedule_increment_nonneg _ cutoff0 eta0
    (NibbleRectanglePlan.latticeStages_density_nonneg _ n (stages_density_nonneg fullLeaves)) n t

private theorem schedule_grid_eq (p : Plan) : (schedule p).grid = p.grid := rfl

private theorem schedule_side_eq (p : Plan) : (schedule p).side = p.side := rfl

private theorem schedule_increment_eq (p : Plan) (t : ℕ) :
    (schedule p).increment t = p.increment t := rfl

private theorem schedule_shortSurvival_eq (p : Plan) (t : ℕ) (v : Point) :
    (schedule p).shortSurvival t v = shortWeight p t v := rfl

private theorem schedule_longDirection_eq (p : Plan) (w z : Point) :
    (schedule p).longDirection w z = (p.cutoff < stepSize w z) := rfl

private theorem schedule_increment_nonneg (plan : Plan) (t : ℕ) (h : 0 ≤ plan.increment t) :
    0 ≤ (schedule plan).increment t := h

private theorem schedule_shortSurvival_nonneg (plan : Plan) (t : ℕ) (v : Point)
    (h : 0 ≤ shortWeight plan t v) : 0 ≤ (schedule plan).shortSurvival t v := h

theorem g3ShortGronwallConst_nonneg : 0 ≤ g3ShortGronwallConst := by
  unfold g3ShortGronwallConst
  have hU0 : 0 ≤ UShort := UShort_nonneg
  have h1 : 0 ≤ 1 + UShort := add_nonneg zero_le_one hU0
  have h2 : 0 ≤ 2 + UShort := add_nonneg (by norm_num) hU0
  have h3 : 0 ≤ (1 + UShort) * Real.exp UShort := mul_nonneg h1 (Real.exp_nonneg _)
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (pow_nonneg h3 _))
        h2)
      (mul_nonneg (by norm_num) (Real.exp_nonneg _)))
    (pow_nonneg h1 _)

attribute [local irreducible] certifiedPlan certifiedStages schedule

section GeometricHelpers

theorem detFromLine_sub_eq {v d w : Point} (hvw : detFromLine v d w = 0) (z : Point) :
    detFromLine w d z = detFromLine v d z := by
  unfold detFromLine at hvw ⊢
  linear_combination -hvw

theorem lineVertices_eq_of_detFromLine {F : Finset Point} {v d w : Point}
    (hvw : detFromLine v d w = 0) :
    lineVertices F w d = lineVertices F v d := by
  ext z
  simp only [lineVertices, Finset.mem_filter, detFromLine_sub_eq hvw]

theorem load_eq_of_detFromLine (plan : Plan) {v d w : Point} (hvw : detFromLine v d w = 0)
    (r : ℕ) : load plan w d r = load plan v d r := by
  unfold load
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lineVertices_eq_of_detFromLine hvw]

/-- Openness in all lines except the fixed line `L(v, d)`. -/
def IsOpenExceptLine (v d : Point) (drawn : Set Point) (w : Point) : Prop :=
  w ∉ drawn ∧
    ∀ a ∈ drawn, ∀ b ∈ drawn, a ≠ b → (detFromLine v d a ≠ 0 ∨ detFromLine v d b ≠ 0) →
      det w a b ≠ 0

theorem isOpen_iff_isOpenExceptLine {grid : Finset Point} {v d : Point} {raw : Finset Point}
    (hsub : raw ⊆ grid)
    (hcard : (lineVertices grid v d ∩ raw).card ≤ 1)
    {w : Point} (hw : w ∈ lineVertices grid v d) :
    OpenFlipWitness.IsOpen (raw : Set Point) w ↔ IsOpenExceptLine v d (raw : Set Point) w := by
  constructor
  · intro h
    exact ⟨h.1, fun a ha b hb hab _ => h.2 a ha b hb hab⟩
  · intro h
    refine ⟨h.1, fun a ha b hb hab hdet => ?_⟩
    by_cases hne : detFromLine v d a ≠ 0 ∨ detFromLine v d b ≠ 0
    · exact (h.2 a ha b hb hab hne) hdet
    · push Not at hne
      have haL : a ∈ lineVertices grid v d ∩ raw :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hsub ha, hne.1⟩, ha⟩
      have hbL : b ∈ lineVertices grid v d ∩ raw :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hsub hb, hne.2⟩, hb⟩
      exact hab (Finset.card_le_one.mp hcard a haL b hbL)

theorem isOpenExceptLine_of_subset {v d : Point} {drawn drawn' : Set Point}
    (hsub : drawn ⊆ drawn') {w : Point} (h : IsOpenExceptLine v d drawn' w) :
    IsOpenExceptLine v d drawn w :=
  ⟨fun hw => h.1 (hsub hw), fun a ha b hb hab hne => h.2 a (hsub ha) b (hsub hb) hab hne⟩

end GeometricHelpers

section VertexHarmonicExcept

noncomputable def vertexHarmonicExcept (plan : Plan) (drawn : Finset Point)
    (r horizon : ℕ) (w d : Point) : ℝ :=
  ∏ d' ∈ (shortDirections plan.cutoff).erase d,
    shortLineHarmonic plan r horizon w d' ((lineSupport drawn w d').card)

theorem vertexHarmonicExcept_initial (plan : Plan) (horizon : ℕ) (w d : Point) :
    vertexHarmonicExcept plan ∅ 0 horizon w d = 1 := by
  unfold vertexHarmonicExcept
  refine Finset.prod_eq_one fun d' _ => ?_
  have h0 : (lineSupport (∅ : Finset Point) w d').card = 0 := by
    simp [lineSupport, lineVertices]
  rw [h0]
  unfold shortLineHarmonic
  have hload0 : load plan w d' 0 = 0 := by simp [load]
  rw [hload0, clock_zero]
  unfold NoThreeInLine.HarmonicLine.harmonic
  have hpsi_ne : Bench.Tier1ODE.psi (clock (load plan w d' horizon)) ≠ 0 :=
    (psi_pos (clock_nonneg _)).ne'
  simp only [sub_zero, survival, psi, neg_zero, Real.exp_zero, add_zero, mul_one]
  exact div_self hpsi_ne

theorem vertexHarmonicExcept_terminal (plan : Plan) (drawn : Finset Point)
    (horizon : ℕ) (w d : Point)
    (hs : ∀ d' ∈ (shortDirections plan.cutoff).erase d, (lineSupport drawn w d').card < 2) :
    vertexHarmonicExcept plan drawn horizon horizon w d = 1 := by
  unfold vertexHarmonicExcept
  refine Finset.prod_eq_one fun d' hd' => ?_
  have hcard := hs d' hd'
  unfold shortLineHarmonic NoThreeInLine.HarmonicLine.harmonic
  have hsurv : survival (lineSupport drawn w d').card
      (clock (load plan w d' horizon) - clock (load plan w d' horizon)) = 1 := by
    rw [sub_self]
    interval_cases (lineSupport drawn w d').card <;> simp [survival]
  rw [hsurv, one_mul, div_self (psi_pos (clock_nonneg _)).ne']

theorem certified_vertexHarmonicExcept_bounds {n t horizon : ℕ} (hn : cutoff0 ≤ n)
    (ht : t ≤ horizon) (st : State) (w d : Point)
    (hs : ∀ d' ∈ (shortDirections cutoff0).erase d, (lineSupport st.raw w d').card < 2) :
    certifiedHarmonicLower ≤ vertexHarmonicExcept (certifiedPlan cutoff0 eta0 n) st.raw t horizon w d ∧
      vertexHarmonicExcept (certifiedPlan cutoff0 eta0 n) st.raw t horizon w d ≤ certifiedVertexCap := by
  let plan := certifiedPlan cutoff0 eta0 n
  have hcut : plan.cutoff = cutoff0 := certifiedPlan_cutoff n
  let D := (shortDirections cutoff0).erase d
  have hF : ∀ d' ∈ D, (1 + UShort)⁻¹ ≤
      shortLineHarmonic plan t horizon w d' ((lineSupport st.raw w d').card) ∧
      shortLineHarmonic plan t horizon w d' ((lineSupport st.raw w d').card) ≤ 1 + UShort := by
    intro d' hd'
    obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp (Finset.mem_of_mem_erase hd')
    have hlt2 := hs d' hd'
    have hclock_le : clock (load plan w d' horizon) ≤ UShort :=
      certifiedPlan_clock_le_U (t := horizon) hn w d' hsize hprim horient
    have hload0 : 0 ≤ load plan w d' t :=
      load_nonneg plan w d' t (fun j _ => certified_increment_nonneg n j)
    have hgap : load plan w d' horizon ≤ 2 - 2 * cShortGap :=
      certifiedPlan_load_le_gap_of_short hn w d' hsize hprim horient
    have hmono : clock (load plan w d' t) ≤ clock (load plan w d' horizon) := by
      apply clock_mono hload0 _ (hgap.trans_lt (by linarith only [cShortGap_pos]))
      unfold load
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
      intro j _ _
      exact div_nonneg (mul_nonneg (certified_increment_nonneg n j) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    exact harmonic_bounds hlt2 (clock_nonneg (load plan w d' t)) hmono hclock_le
  have h1_le : 1 ≤ 1 + UShort := by linarith only [UShort_nonneg]
  have hinv_le : (1 + UShort)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le
  have hinv_pos : 0 < (1 + UShort)⁻¹ := inv_pos.mpr (by linarith only [UShort_nonneg])
  have hcard_le : D.card ≤ (shortDirections cutoff0).card := Finset.card_erase_le
  have hprod_lo : ((1 + UShort)⁻¹) ^ (shortDirections cutoff0).card ≤
      ∏ d' ∈ D, shortLineHarmonic plan t horizon w d' ((lineSupport st.raw w d').card) := by
    calc
      ((1 + UShort)⁻¹) ^ (shortDirections cutoff0).card
          ≤ ((1 + UShort)⁻¹) ^ D.card := pow_le_pow_of_le_one hinv_pos.le hinv_le hcard_le
      _ = ∏ _d' ∈ D, (1 + UShort)⁻¹ := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hinv_pos.le) fun d' hd' => (hF d' hd').1
  have hprod_hi : ∏ d' ∈ D, shortLineHarmonic plan t horizon w d' ((lineSupport st.raw w d').card) ≤
      (1 + UShort) ^ (shortDirections cutoff0).card := by
    calc
      ∏ d' ∈ D, shortLineHarmonic plan t horizon w d' ((lineSupport st.raw w d').card)
          ≤ ∏ _d' ∈ D, (1 + UShort) :=
            Finset.prod_le_prod₀ (fun d' hd' => hinv_pos.le.trans (hF d' hd').1)
              fun d' hd' => (hF d' hd').2
      _ = (1 + UShort) ^ D.card := by simp
      _ ≤ (1 + UShort) ^ (shortDirections cutoff0).card :=
            pow_le_pow_right₀ h1_le hcard_le
  refine ⟨?_, ?_⟩
  · unfold certifiedHarmonicLower
    rw [← inv_pow]
    change ((1 + UShort)⁻¹) ^ (shortDirections cutoff0).card ≤
      vertexHarmonicExcept plan st.raw t horizon w d
    unfold vertexHarmonicExcept
    rw [hcut]
    exact hprod_lo
  · unfold certifiedVertexCap
    have hcap : (1 + UShort) ^ (shortDirections cutoff0).card ≤
        shortFactorCap ^ (shortDirections cutoff0).card :=
      pow_le_pow_left₀ (by linarith only [UShort_nonneg]) one_add_UShort_le_shortFactorCap _
    have hnn : 0 ≤ shortFactorCap ^ (shortDirections cutoff0).card :=
      pow_nonneg (zero_le_one.trans one_le_shortFactorCap) _
    have hle2 : (1 + UShort) ^ (shortDirections cutoff0).card ≤
        2 * shortFactorCap ^ (shortDirections cutoff0).card :=
      hcap.trans (le_mul_of_one_le_left hnn (by norm_num))
    change vertexHarmonicExcept plan st.raw t horizon w d ≤
        2 * shortFactorCap ^ (shortDirections cutoff0).card
    unfold vertexHarmonicExcept
    rw [hcut]
    exact hprod_hi.trans hle2

end VertexHarmonicExcept

section ShortLineObservable

/-- Compensated harmonic observable for a fixed short line `L(v, d)` at step `r ≤ horizon`. -/
noncomputable def shortLineObservable (plan : Plan) (r horizon : ℕ) (s : State)
    (v d : Point) : ℝ :=
  (Bench.Tier1ODE.psi (clock (load plan v d r)) / (plan.side : ℝ)) *
    ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle horizon) v d,
      if IsOpenExceptLine v d (s.raw : Set Point) w then
        vertexHarmonicExcept plan s.raw r horizon w d / compensator (schedule plan) r s w
      else 0

theorem shortLineObservable_initial (plan : Plan) (horizon : ℕ) (v d : Point) :
    shortLineObservable plan 0 horizon initial v d =
      ((lineVertices (plan.grid ∩ plan.rectangle horizon) v d).card : ℝ) / plan.side := by
  unfold shortLineObservable
  have hload0 : load plan v d 0 = 0 := by simp [load]
  have hpsi0 : Bench.Tier1ODE.psi (clock (load plan v d 0)) = 1 := by
    rw [hload0, clock_zero]
    simp [Bench.Tier1ODE.psi]
  rw [hpsi0]
  have hsum : (∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle horizon) v d,
      if IsOpenExceptLine v d (initial.raw : Set Point) w then
        vertexHarmonicExcept plan initial.raw 0 horizon w d /
          compensator (schedule plan) 0 initial w
      else 0) = ((lineVertices (plan.grid ∩ plan.rectangle horizon) v d).card : ℝ) := by
    calc
      _ = ∑ _w ∈ lineVertices (plan.grid ∩ plan.rectangle horizon) v d, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        have hopen : IsOpenExceptLine v d (initial.raw : Set Point) w := by
          refine ⟨by simp [initial], ?_⟩
          intro a ha
          simp [initial] at ha
        rw [ite_eq_left hopen]
        have hcomp : compensator (schedule plan) 0 initial w = 1 := by
          simp [compensator, initial, schedule, shortWeight_initial]
        have hraw : initial.raw = ∅ := rfl
        rw [hraw, vertexHarmonicExcept_initial, hcomp, div_one]
      _ = _ := by simp
  rw [hsum, one_div, mul_comm, div_eq_mul_inv]

/-- At the target round `r = horizon`, whenever `(lineVertices plan.grid v d ∩ s.raw).card ≤ 1`
and `s.raw ⊆ plan.grid`, `shortLineObservable` equals `psi (clock (load plan v d horizon)) *
hittingWeight (schedule plan) horizon s (lineVertices plan.grid v d)`. -/
theorem shortLineObservable_terminal (plan : Plan) (horizon : ℕ) (s : State) (v d : Point)
    (hsub : s.raw ⊆ plan.grid)
    (hcard : (lineVertices plan.grid v d ∩ s.raw).card ≤ 1) :
    shortLineObservable plan horizon horizon s v d =
      Bench.Tier1ODE.psi (clock (load plan v d horizon)) *
        hittingWeight (schedule plan) horizon s (lineVertices plan.grid v d) := by
  classical
  unfold shortLineObservable hittingWeight
  have helig : eligible (schedule plan) horizon s (lineVertices plan.grid v d) =
      (lineVertices (plan.grid ∩ plan.rectangle horizon) v d).filter
        (OpenFlipWitness.IsOpen (s.raw : Set Point)) := by
    ext w
    simp only [eligible, candidates, schedule, lineVertices, Finset.mem_inter, Finset.mem_filter]
    tauto
  rw [helig, Finset.mul_sum, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw_grid : w ∈ lineVertices plan.grid v d := by
    simp only [lineVertices, Finset.mem_filter, Finset.mem_inter] at hw ⊢
    exact ⟨hw.1.1, hw.2⟩
  have hiff := isOpen_iff_isOpenExceptLine hsub hcard hw_grid
  by_cases ho : OpenFlipWitness.IsOpen (s.raw : Set Point) w
  · have hoE : IsOpenExceptLine v d (s.raw : Set Point) w := hiff.mp ho
    have hlt2 : ∀ d' ∈ (shortDirections plan.cutoff).erase d, (lineSupport s.raw w d').card < 2 :=
      fun d' hd' => open_lineSupport_card_lt_two plan s.raw horizon w ho d'
        (Finset.mem_of_mem_erase hd')
    have hside : (schedule plan).side = plan.side := schedule_side_eq plan
    rw [ite_eq_left ho, ite_eq_left hoE, vertexHarmonicExcept_terminal plan s.raw horizon w d hlt2,
      one_div, hside]
    ring
  · have hoE : ¬ IsOpenExceptLine v d (s.raw : Set Point) w := fun h => ho (hiff.mpr h)
    rw [ite_eq_right ho, ite_eq_right hoE, mul_zero, mul_zero]

private theorem psi_clock_ge_exp_neg_UShort {n t : ℕ} (hn : cutoff0 ≤ n) (x d : Point)
    (hd : d ∈ shortDirections cutoff0) :
    Real.exp (-UShort) ≤
      Bench.Tier1ODE.psi (clock (load (certifiedPlan cutoff0 eta0 n) x d t)) := by
  obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hd
  have hU : clock (load (certifiedPlan cutoff0 eta0 n) x d t) ≤ UShort :=
    certifiedPlan_clock_le_U (t := t) hn x d hsize hprim horient
  have hclock0 : 0 ≤ clock (load (certifiedPlan cutoff0 eta0 n) x d t) := clock_nonneg _
  calc
    Real.exp (-UShort) ≤ Real.exp (-(clock (load (certifiedPlan cutoff0 eta0 n) x d t))) :=
      Real.exp_le_exp.mpr (neg_le_neg hU)
    _ ≤ Bench.Tier1ODE.psi (clock (load (certifiedPlan cutoff0 eta0 n) x d t)) := by
      unfold Bench.Tier1ODE.psi
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show 1 ≤ 1 + clock (load (certifiedPlan cutoff0 eta0 n) x d t) from
          le_add_of_nonneg_right hclock0)
        (Real.exp_nonneg _)

private theorem shortSampleMass_eq_increment_mul_hittingWeight_sub_plan (plan : Plan) (t : ℕ)
    (st : State) (z d : Point) (hinc_nn : 0 ≤ plan.increment t)
    (hcap : ∀ w : (schedule plan).grid, sampling (schedule plan) t st w.val ≤ 1 / 2) :
    shortSampleMass plan t st z d =
      plan.increment t * hittingWeight (schedule plan) t st (lineVertices plan.grid z d) -
        if z ∈ candidates (schedule plan) t st then sampling (schedule plan) t st z else 0 := by
  let sc := schedule plan
  have hgrid : plan.grid = sc.grid := (schedule_grid_eq plan).symm
  have hinc_eq : plan.increment t = sc.increment t := (schedule_increment_eq plan t).symm
  unfold shortSampleMass hittingWeight eligible
  have hterm : ∀ w (hwG : w ∈ sc.grid), w ∈ candidates sc t st →
      roundProbs sc t st ⟨w, hwG⟩ =
        sc.increment t * (1 / ((sc.side : ℝ) * compensator sc t st w)) := by
    intro w hwG hwC
    have hle : sampling sc t st w ≤ 1 / 2 := hcap ⟨w, hwG⟩
    unfold roundProbs
    by_cases hdiv : sc.increment t / ((sc.side : ℝ) * compensator sc t st w) ≤ 1
    · rw [sampling_eq_ratio sc t st w hwC hdiv, mul_one_div]
    · exfalso
      have h1 : sampling sc t st w = 1 := by
        simp [sampling, hwC, min_eq_left (le_of_not_ge hdiv)]
      linarith only [hle, h1]
  let S := (candidates sc t st ∩ lineVertices plan.grid z d)
  have hS_sub : S ⊆ sc.grid := fun w hw =>
    ((mem_candidates_iff sc t st w).mp (Finset.mem_inter.mp hw).1).1
  have hcand_eq : candidateLineSupport plan t st z d =
      sc.grid.attach.filter (fun w => w.val ∈ S.erase z) := by
    ext w
    simp only [candidateLineSupport, lineSupport, Finset.mem_filter, Finset.mem_attach,
      true_and, Finset.mem_erase, Finset.mem_inter, S, lineVertices, sc]
    constructor
    · rintro ⟨⟨hne, hwC⟩, hdet⟩
      exact ⟨hne, hwC, by rw [hgrid]; exact ((mem_candidates_iff sc t st w.val).mp hwC).1, hdet⟩
    · rintro ⟨hne, hwC, _, hdet⟩
      exact ⟨⟨hne, hwC⟩, hdet⟩
  have hsum_cand : (∑ w ∈ candidateLineSupport plan t st z d, roundProbs sc t st w) =
      ∑ w ∈ S.erase z,
        sc.increment t * (1 / ((sc.side : ℝ) * compensator sc t st w)) := by
    rw [hcand_eq]
    refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
    · intro w hw
      exact (Finset.mem_filter.mp hw).2
    · intro a _ b _ h
      exact Subtype.ext h
    · intro w hw
      have hwS : w ∈ S := Finset.mem_of_mem_erase hw
      exact ⟨⟨w, hS_sub hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hw⟩, rfl⟩
    · intro w hw
      have hwS : w.val ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).2
      exact hterm w.val w.2 (Finset.mem_inter.mp hwS).1
  change (∑ w ∈ candidateLineSupport plan t st z d, roundProbs sc t st w) =
    plan.increment t * (∑ v ∈ S, 1 / ((sc.side : ℝ) * compensator sc t st v)) -
      if z ∈ candidates sc t st then sampling sc t st z else 0
  rw [hsum_cand, hinc_eq, Finset.mul_sum]
  by_cases hzC : z ∈ candidates sc t st
  · have hzS : z ∈ S := by
      refine Finset.mem_inter.mpr ⟨hzC, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · rw [hgrid]
        exact ((mem_candidates_iff sc t st z).mp hzC).1
      · simp [detFromLine]
    rw [ite_eq_left hzC]
    have hz_samp : sampling sc t st z =
        sc.increment t * (1 / ((sc.side : ℝ) * compensator sc t st z)) :=
      hterm z ((mem_candidates_iff sc t st z).mp hzC).1 hzC
    rw [hz_samp, ← Finset.sum_erase_add S _ hzS]
    ring
  · have hzS : z ∉ S := fun h => hzC (Finset.mem_inter.mp h).1
    rw [ite_eq_right hzC, Finset.erase_eq_of_notMem hzS, sub_zero]

/-- Bridge from `shortSampleMass` to `hittingWeight` along a fixed short line `L(z, d)`
whenever `sampling ≤ 1 / 2` on all grid points. -/
theorem shortSampleMass_eq_increment_mul_hittingWeight_sub {n t : ℕ} (hn : 1 ≤ n)
    (st : State) (z d : Point)
    (hcap : ∀ w : (sc₀ n).grid, sampling (sc₀ n) t st w.val ≤ 1 / 2) :
    let plan := certifiedPlan cutoff0 eta0 n
    shortSampleMass plan t st z d =
      plan.increment t * hittingWeight (sc₀ n) t st (lineVertices plan.grid z d) -
        if z ∈ candidates (sc₀ n) t st then sampling (sc₀ n) t st z else 0 := by
  intro plan
  have hsc : schedule plan = sc₀ n := schedule_certifiedPlan_eq n
  have hcap' : ∀ w : (schedule plan).grid, sampling (schedule plan) t st w.val ≤ 1 / 2 := by
    rw [hsc]
    exact hcap
  have hmain := shortSampleMass_eq_increment_mul_hittingWeight_sub_plan plan t st z d
    (certified_increment_nonneg n t) hcap'
  rw [hsc] at hmain
  exact hmain

/-- **Downstream `hδ` extraction from `G3short`**: converts `G3short n t st` into the
exact two-sided short-sample drift bound needed by
`NibbleG4CertifiedRoundDrift.certified_twoHorizon_relative_drift_le`. -/
theorem shortSampleMass_abs_sub_le_of_G3short {n t : ℕ} (hn : cutoff0 ≤ n)
    (hG3short : G3short n t st) {z d : Point} (hz : z ∈ RawNibbleTarget.grid n)
    (hd : d ∈ shortDirections cutoff0) (hOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) z)
    (hlong : 0 ≤ st.longSurvival z)
    (hcap : ∀ w : (sc₀ n).grid, sampling (sc₀ n) t st w.val ≤ 1 / 2) :
    let plan := certifiedPlan cutoff0 eta0 n
    |shortSampleMass plan t st z d -
        shortLoadStep plan t z d / Bench.Tier1ODE.psi (clock (load plan z d t))| ≤
      Real.exp UShort * plan.increment t * g3ShortErrCoeff n t *
        max (((lineVertices (plan.grid ∩ plan.rectangle t) z d).card : ℝ) / plan.side)
          (g3Floor n) +
        (if z ∈ candidates (sc₀ n) t st then sampling (sc₀ n) t st z else 0) := by
  intro plan
  have hn1 : 1 ≤ n := (by norm_num [cutoff0] : 1 ≤ cutoff0).trans hn
  have hcard_lt2 : (lineSupport st.raw z d).card < 2 :=
    open_lineSupport_card_lt_two plan st.raw t z hOpen d (by rwa [certifiedPlan_cutoff])
  have hcard_le1 : (lineVertices plan.grid z d ∩ st.raw).card ≤ 1 := by
    have hsub : lineVertices plan.grid z d ∩ st.raw ⊆ lineSupport st.raw z d := by
      intro w hw
      obtain ⟨hwL, hwR⟩ := Finset.mem_inter.mp hw
      have hwne : w ≠ z := fun h => hOpen.1 (h ▸ hwR)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwne, hwR⟩, (Finset.mem_filter.mp hwL).2⟩
    exact (Finset.card_le_card hsub).trans (Nat.lt_succ_iff.mp hcard_lt2)
  have hg3 := hG3short z hz d hd hcard_le1
  dsimp only at hg3
  have hpsi_lo := psi_clock_ge_exp_neg_UShort (t := t) hn z d hd
  have hpsi_pos : 0 < Bench.Tier1ODE.psi (clock (load plan z d t)) :=
    (Real.exp_pos _).trans_le hpsi_lo
  have hinv_le : (Bench.Tier1ODE.psi (clock (load plan z d t)))⁻¹ ≤ Real.exp UShort := by
    rw [inv_le_comm₀ hpsi_pos (Real.exp_pos UShort)]
    simpa only [Real.exp_neg] using hpsi_lo
  have hinc_nn : 0 ≤ plan.increment t := certified_increment_nonneg n t
  have hhit_err :
      |plan.increment t * hittingWeight (sc₀ n) t st (lineVertices plan.grid z d) -
          shortLoadStep plan t z d / Bench.Tier1ODE.psi (clock (load plan z d t))| ≤
        Real.exp UShort * plan.increment t * g3ShortErrCoeff n t *
          max (((lineVertices (plan.grid ∩ plan.rectangle t) z d).card : ℝ) / plan.side)
            (g3Floor n) := by
    have hscale :
        plan.increment t * hittingWeight (sc₀ n) t st (lineVertices plan.grid z d) -
            shortLoadStep plan t z d / Bench.Tier1ODE.psi (clock (load plan z d t)) =
          (plan.increment t * (Bench.Tier1ODE.psi (clock (load plan z d t)))⁻¹) *
            (Bench.Tier1ODE.psi (clock (load plan z d t)) *
                hittingWeight (sc₀ n) t st (lineVertices plan.grid z d) -
              ((lineVertices (plan.grid ∩ plan.rectangle t) z d).card : ℝ) / plan.side) := by
      unfold shortLoadStep
      have hne : Bench.Tier1ODE.psi (clock (load plan z d t)) ≠ 0 := hpsi_pos.ne'
      rw [mul_sub, show plan.increment t * (Bench.Tier1ODE.psi (clock (load plan z d t)))⁻¹ *
          (Bench.Tier1ODE.psi (clock (load plan z d t)) *
            hittingWeight (sc₀ n) t st (lineVertices plan.grid z d)) =
          plan.increment t * hittingWeight (sc₀ n) t st (lineVertices plan.grid z d) by
            rw [mul_assoc (plan.increment t), ← mul_assoc (Bench.Tier1ODE.psi _ )⁻¹,
              inv_mul_cancel₀ hne, one_mul]]
      ring
    rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg hinc_nn (inv_nonneg.mpr hpsi_pos.le))]
    calc
      (plan.increment t * (Bench.Tier1ODE.psi (clock (load plan z d t)))⁻¹) *
          |Bench.Tier1ODE.psi (clock (load plan z d t)) *
              hittingWeight (sc₀ n) t st (lineVertices plan.grid z d) -
            ((lineVertices (plan.grid ∩ plan.rectangle t) z d).card : ℝ) / plan.side|
        ≤ (plan.increment t * Real.exp UShort) *
            (g3ShortErrCoeff n t *
              max (((lineVertices (plan.grid ∩ plan.rectangle t) z d).card : ℝ) / plan.side)
                (g3Floor n)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hinc_nn) hg3 (abs_nonneg _)
            (mul_nonneg hinc_nn (Real.exp_nonneg _))
      _ = _ := by ring
  have hmass := shortSampleMass_eq_increment_mul_hittingWeight_sub hn1 st z d hcap
  dsimp only at hmass
  rw [hmass]
  have hsub_eq :
      (plan.increment t * hittingWeight (sc₀ n) t st (lineVertices plan.grid z d) -
          if z ∈ candidates (sc₀ n) t st then sampling (sc₀ n) t st z else 0) -
        shortLoadStep plan t z d / Bench.Tier1ODE.psi (clock (load plan z d t)) =
      (plan.increment t * hittingWeight (sc₀ n) t st (lineVertices plan.grid z d) -
        shortLoadStep plan t z d / Bench.Tier1ODE.psi (clock (load plan z d t))) -
        (if z ∈ candidates (sc₀ n) t st then sampling (sc₀ n) t st z else 0) := by ring
  rw [hsub_eq]
  have hsamp_nn : 0 ≤ if z ∈ candidates (sc₀ n) t st then sampling (sc₀ n) t st z else 0 := by
    split_ifs
    · exact sampling_nonneg (sc₀ n) t st z
        (by rw [← schedule_certifiedPlan_eq n, schedule_increment_eq]; exact hinc_nn)
        (by
          rw [← schedule_certifiedPlan_eq n]
          exact schedule_shortSurvival_nonneg plan t z (shortWeight_pos plan t z).le)
        hlong
    · exact le_rfl
  exact (abs_sub _ _).trans (add_le_add hhit_err (by rw [abs_of_nonneg hsamp_nn]))

/-- **Downstream `hδ` extraction from `P n t st`**: packages `shortSampleMass_abs_sub_le_of_G3short`
together with the `P0` compensator lower bound on the single-vertex `z` subtraction term. -/
theorem shortSampleMass_abs_sub_le_of_P {n t : ℕ} (hn : cutoff0 ≤ n)
    (hP : P n t st) {z d : Point} (hz : z ∈ RawNibbleTarget.grid n)
    (hd : d ∈ shortDirections cutoff0) (hOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) z)
    (hlong : 0 ≤ st.longSurvival z)
    (hcap : ∀ w : (sc₀ n).grid, sampling (sc₀ n) t st w.val ≤ 1 / 2) :
    let plan := certifiedPlan cutoff0 eta0 n
    |shortSampleMass plan t st z d -
        shortLoadStep plan t z d / Bench.Tier1ODE.psi (clock (load plan z d t))| ≤
      (Real.exp UShort + 1) * plan.increment t * g3ShortErrCoeff n t *
        max (((lineVertices (plan.grid ∩ plan.rectangle t) z d).card : ℝ) / plan.side)
          (g3Floor n) := by
  intro plan
  have hbase := shortSampleMass_abs_sub_le_of_G3short (st := st) hn (P_g3short hP) hz hd hOpen hlong hcap
  dsimp only at hbase
  have hn1 : 1 ≤ n := (by norm_num [cutoff0] : 1 ≤ cutoff0).trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hinc_nn : 0 ≤ plan.increment t := certified_increment_nonneg n t
  have hsamp_le : (if z ∈ candidates (sc₀ n) t st then sampling (sc₀ n) t st z else 0) ≤
      plan.increment t * g3ShortErrCoeff n t *
        max (((lineVertices (plan.grid ∩ plan.rectangle t) z d).card : ℝ) / plan.side)
          (g3Floor n) := by
    by_cases hzC : z ∈ candidates (sc₀ n) t st
    · rw [ite_eq_left hzC]
      have hcomp : (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator (sc₀ n) t st z :=
        compensator_lower_of_P hP z hzC
      have hcomp_pos : 0 < compensator (sc₀ n) t st z :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le hnR) _) hcomp
      have hside_eq : ((sc₀ n).side : ℝ) = n := by
        rw [← schedule_certifiedPlan_eq n, schedule_side_eq, certifiedPlan_side_eq n]
      have hsc_inc : (sc₀ n).increment t = plan.increment t := by
        rw [← schedule_certifiedPlan_eq n]
        exact schedule_increment_eq plan t
      have hsamp_eq : sampling (sc₀ n) t st z ≤
          plan.increment t * (1 / ((n : ℝ) * compensator (sc₀ n) t st z)) := by
        unfold sampling
        rw [ite_eq_left hzC]
        exact (min_le_right _ _).trans_eq (by rw [hsc_inc, hside_eq, div_eq_mul_one_div])
      have hinv : 1 / ((n : ℝ) * compensator (sc₀ n) t st z) ≤
          (n : ℝ) ^ (-(1 : ℝ) / 250 + eta0 / 10) := by
        rw [one_div, mul_inv, ← Real.rpow_neg_one]
        have hcomp_inv : (compensator (sc₀ n) t st z)⁻¹ ≤
            (n : ℝ) ^ ((249 : ℝ) / 250 + eta0 / 10) := by
          rw [inv_le_comm₀ hcomp_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hnR) _)]
          rw [← Real.rpow_neg (zero_lt_one.trans_le hnR).le]
          simpa only [show -((249 : ℝ) / 250 + eta0 / 10) = -((249 : ℝ) / 250) - eta0 / 10 by ring]
            using hcomp
        calc
          (n : ℝ) ^ (-1 : ℝ) * (compensator (sc₀ n) t st z)⁻¹
            ≤ (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ ((249 : ℝ) / 250 + eta0 / 10) :=
              mul_le_mul_of_nonneg_left hcomp_inv (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          _ = (n : ℝ) ^ (-(1 : ℝ) / 250 + eta0 / 10) := by
              rw [← Real.rpow_add (zero_lt_one.trans_le hnR)]
              ring_nf
      have hpow_le : (n : ℝ) ^ (-(1 : ℝ) / 250 + eta0 / 10) ≤
          g3ShortErrCoeff n t * g3Floor n := by
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range t, plan.increment j :=
          Finset.sum_nonneg fun j _ => certified_increment_nonneg n j
        have hexp_ge : 1 ≤ Real.exp (g3ShortGronwallConst * ∑ j ∈ Finset.range t, plan.increment j) :=
          Real.one_le_exp (mul_nonneg g3ShortGronwallConst_nonneg hsum_nn)
        have hg3_lo : (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) ≤ g3ShortErrCoeff n t := by
          unfold g3ShortErrCoeff
          refine le_min (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])) ?_
          exact le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg n) _) hexp_ge
        calc
          (n : ℝ) ^ (-(1 : ℝ) / 250 + eta0 / 10)
            ≤ (n : ℝ) ^ (-(2 : ℝ) / 5 * eta0) :=
              Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
          _ = (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * g3Floor n := by
              unfold g3Floor
              rw [← Real.rpow_add (zero_lt_one.trans_le hnR)]
              ring_nf
          _ ≤ g3ShortErrCoeff n t * g3Floor n :=
              mul_le_mul_of_nonneg_right hg3_lo (g3Floor_nonneg n)
      calc
        sampling (sc₀ n) t st z
          ≤ plan.increment t * (n : ℝ) ^ (-(1 : ℝ) / 250 + eta0 / 10) :=
            hsamp_eq.trans (mul_le_mul_of_nonneg_left hinv hinc_nn)
        _ ≤ plan.increment t * (g3ShortErrCoeff n t * g3Floor n) :=
            mul_le_mul_of_nonneg_left hpow_le hinc_nn
        _ ≤ plan.increment t * (g3ShortErrCoeff n t *
              max (((lineVertices (plan.grid ∩ plan.rectangle t) z d).card : ℝ) / plan.side)
                (g3Floor n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (g3ShortErrCoeff_nonneg n t)) hinc_nn
        _ = _ := by ring
    · rw [ite_eq_right hzC]
      exact mul_nonneg (mul_nonneg hinc_nn (g3ShortErrCoeff_nonneg n t))
        (le_max_of_le_right (g3Floor_nonneg n))
  linarith only [hbase, hsamp_le]

/-- **Bridge from observable concentration to `G3short`**: if `|shortLineObservable - target| ≤ err`
at terminal horizon `t`, then `G3short n t st` holds. -/
theorem G3short_of_observable_abs_sub_le {n t : ℕ} (hn : 1 ≤ n) (st : State)
    (hsub : st.raw ⊆ (certifiedPlan cutoff0 eta0 n).grid)
    (hobs : ∀ v ∈ RawNibbleTarget.grid n, ∀ d ∈ shortDirections cutoff0,
      (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ st.raw).card ≤ 1 →
        let plan := certifiedPlan cutoff0 eta0 n
        |shortLineObservable plan t t st v d -
            ((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side| ≤
          g3ShortErrCoeff n t *
            max (((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side)
              (g3Floor n)) :
    G3short n t st := by
  intro v hv d hd hcard
  have hterm := shortLineObservable_terminal (certifiedPlan cutoff0 eta0 n) t st v d hsub hcard
  rw [schedule_certifiedPlan_eq n] at hterm
  dsimp only at hterm ⊢
  rw [← hterm]
  exact hobs v hv d hd hcard

end ShortLineObservable

section ShortExceptionalRoundDrift

private theorem eq_of_mem_shortDirections_of_detFromLine {A : ℕ} {d d' w a : Point}
    (hd : d ∈ shortDirections A) (hd' : d' ∈ shortDirections A) (haw : a ≠ w)
    (h1 : detFromLine w d a = 0) (h2 : detFromLine w d' a = 0) : d' = d := by
  obtain ⟨_, hprim, horient⟩ := mem_shortDirections_iff.mp hd
  obtain ⟨_, hprim', horient'⟩ := mem_shortDirections_iff.mp hd'
  have hcross : d'.1 * d.2 - d'.2 * d.1 = 0 := by
    have hx : (a.1 - w.1) * (d'.1 * d.2 - d'.2 * d.1) = 0 := by
      unfold detFromLine at h1 h2
      linear_combination -d'.1 * h1 + d.1 * h2
    have hy : (a.2 - w.2) * (d'.1 * d.2 - d'.2 * d.1) = 0 := by
      unfold detFromLine at h1 h2
      linear_combination -d'.2 * h1 + d.2 * h2
    by_contra hne
    exact haw (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hne))
      (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hne)))
  have hmul : d'.1 * d.2 = d'.2 * d.1 := sub_eq_zero.mp hcross
  rcases horient with hd_pos | rfl <;> rcases horient' with hd'_pos | rfl
  · have hcop : IsCoprime d.1 d.2 := Int.isCoprime_iff_gcd_eq_one.mpr hprim
    have hcop' : IsCoprime d'.1 d'.2 := Int.isCoprime_iff_gcd_eq_one.mpr hprim'
    have hdvd1 : d.1 ∣ d'.1 := hcop.dvd_of_dvd_mul_right ⟨d'.2, hmul.trans (mul_comm d'.2 d.1)⟩
    have hdvd2 : d'.1 ∣ d.1 := hcop'.dvd_of_dvd_mul_right ⟨d.2, (hmul.trans (mul_comm d'.2 d.1)).symm⟩
    have hfst : d'.1 = d.1 :=
      le_antisymm (Int.le_of_dvd hd_pos hdvd2) (Int.le_of_dvd hd'_pos hdvd1)
    have hsnd : d'.2 = d.2 := by
      have hmul' : d.1 * d'.2 = d.1 * d.2 := by
        rw [hfst, mul_comm d'.2 d.1] at hmul
        exact hmul.symm
      exact mul_left_cancel₀ (ne_of_gt hd_pos) hmul'
    exact Prod.ext hfst hsnd
  · exfalso
    simp only [mul_zero, mul_one] at hmul
    omega
  · exfalso
    simp only [mul_zero, mul_one] at hmul
    omega
  · rfl

private theorem longBlockers_disjoint_lineVertices (plan : Plan) (r : ℕ) (st : State)
    {v d w z : Point} (hd : d ∈ shortDirections plan.cutoff) (hvw : detFromLine v d w = 0)
    (hz : z ∈ longBlockers (schedule plan) r st w) : detFromLine v d z ≠ 0 := by
  intro hvz
  have hwz : detFromLine w d z = 0 := by rwa [detFromLine_sub_eq hvw]
  obtain ⟨_, hzw, hlong, _⟩ := Finset.mem_filter.mp hz
  obtain ⟨hsize, hprim, _⟩ := mem_shortDirections_iff.mp hd
  have hdir : w ≠ pointAt w d 1 := by
    intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp [pointAt] at h₁ h₂
    rw [show d = (0, 0) from Prod.ext (by omega) (by omega)] at hprim
    simp at hprim
  have hdet' : det w (pointAt w d 1) z = 0 := by
    simpa [det, detFromLine, pointAt] using hwz
  have hsize' : stepSize w (pointAt w d 1) = directionSize d := by
    simp [stepSize, displacementGCD, pointAt, hprim]
  have he := NibbleGammaSystem.stepSize_eq_of_det_zero hdir hzw.symm hdet'
  exact (not_lt_of_ge hsize) (by simpa [schedule, ← he, hsize'] using hlong)

theorem lineSupport_card_lt_two_of_isOpenExceptLine (plan : Plan) (raw : Finset Point)
    {v d w : Point} (hd : d ∈ shortDirections plan.cutoff)
    (hOpen : IsOpenExceptLine v d (raw : Set Point) w)
    (hvw : detFromLine v d w = 0) {d' : Point}
    (hd' : d' ∈ (shortDirections plan.cutoff).erase d) :
    (lineSupport raw w d').card < 2 := by
  by_contra! hbad
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hbad)
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have ha_raw : a ∈ raw := (Finset.mem_erase.mp ha'.1).2
  have hb_raw : b ∈ raw := (Finset.mem_erase.mp hb'.1).2
  have haw : a ≠ w := (Finset.mem_erase.mp ha'.1).1
  have hd'_mem : d' ∈ shortDirections plan.cutoff := Finset.mem_of_mem_erase hd'
  obtain ⟨_, hprim', _⟩ := mem_shortDirections_iff.mp hd'_mem
  have hdet_ab : det w a b = 0 := by
    have ha2 : d'.1 * (a.2 - w.2) - d'.2 * (a.1 - w.1) = 0 := ha'.2
    have hb2 : d'.1 * (b.2 - w.2) - d'.2 * (b.1 - w.1) = 0 := hb'.2
    have hd1 : d'.1 * det w a b = 0 := by
      unfold det
      linear_combination (a.1 - w.1) * hb2 - (b.1 - w.1) * ha2
    have hd2 : d'.2 * det w a b = 0 := by
      unfold det
      linear_combination (a.2 - w.2) * hb2 - (b.2 - w.2) * ha2
    by_contra hne
    have h01 : d'.1 = 0 := (mul_eq_zero.mp hd1).resolve_right hne
    have h02 : d'.2 = 0 := (mul_eq_zero.mp hd2).resolve_right hne
    rw [h01, h02] at hprim'
    simp at hprim'
  have hva : detFromLine v d a = 0 := by
    by_contra hne
    exact hOpen.2 a ha_raw b hb_raw hab (Or.inl hne) hdet_ab
  have hwa : detFromLine w d a = 0 := by rwa [detFromLine_sub_eq hvw]
  exact (Finset.mem_erase.mp hd').1
    (eq_of_mem_shortDirections_of_detFromLine hd hd'_mem haw hwa ha'.2)

/-- Exceptional one-vertex proxy excluding the fixed direction `d`. -/
noncomputable def vertexProxyExcept (plan : Plan) (r horizon : ℕ) (st : State)
    (v d w : Point) (bits : (schedule plan).grid → Bool) : ℝ :=
  (avoidLong plan r st w bits / longRatio plan r st w) *
    ∏ d' ∈ (shortDirections plan.cutoff).erase d,
      compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)

/-- Actual post-round exceptional vertex weight excluding `d`. -/
noncomputable def actualExcept (plan : Plan) (r horizon : ℕ) (st : State)
    (v d w : Point) (bits : (schedule plan).grid → Bool) : ℝ := by
  classical
  let sc := schedule plan
  let out := transition sc r st bits
  exact if IsOpenExceptLine v d (out.raw : Set Point) w then
    (Bench.Tier1ODE.psi (clock (load plan v d (r + 1))) /
        Bench.Tier1ODE.psi (clock (load plan v d r))) *
      vertexHarmonicExcept plan out.raw (r + 1) horizon w d *
      (compensator sc r st w / compensator sc (r + 1) out w)
  else 0

theorem compensatedShortProductExcept_eq (plan : Plan) (r horizon : ℕ) (st : State)
    {v d w : Point} (hd : d ∈ shortDirections plan.cutoff) (hvw : detFromLine v d w = 0)
    (bits : (schedule plan).grid → Bool) :
    (∏ d' ∈ (shortDirections plan.cutoff).erase d,
      compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)) =
      (Bench.Tier1ODE.psi (clock (load plan v d (r + 1))) /
        Bench.Tier1ODE.psi (clock (load plan v d r))) *
      vertexHarmonicExcept plan (transition (schedule plan) r st bits).raw (r + 1) horizon w d *
      (shortWeight plan r w / shortWeight plan (r + 1) w) := by
  have hsw_split (k : ℕ) : shortWeight plan k w =
      Bench.Tier1ODE.psi (clock (load plan v d k)) *
        ∏ d' ∈ (shortDirections plan.cutoff).erase d,
          Bench.Tier1ODE.psi (clock (load plan w d' k)) := by
    unfold shortWeight
    rw [← Finset.mul_prod_erase _ _ hd, load_eq_of_detFromLine plan hvw k]
  rw [hsw_split r, hsw_split (r + 1)]
  have hpsi0_ne : Bench.Tier1ODE.psi (clock (load plan v d r)) ≠ 0 :=
    (psi_pos (clock_nonneg _)).ne'
  have hpsi1_ne : Bench.Tier1ODE.psi (clock (load plan v d (r + 1))) ≠ 0 :=
    (psi_pos (clock_nonneg _)).ne'
  have hprod_eq : (∏ d' ∈ (shortDirections plan.cutoff).erase d,
      compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)) =
      vertexHarmonicExcept plan (transition (schedule plan) r st bits).raw (r + 1) horizon w d *
        ((∏ d' ∈ (shortDirections plan.cutoff).erase d,
            Bench.Tier1ODE.psi (clock (load plan w d' r))) /
         (∏ d' ∈ (shortDirections plan.cutoff).erase d,
            Bench.Tier1ODE.psi (clock (load plan w d' (r + 1))))) := by
    unfold vertexHarmonicExcept
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d' _ => ?_
    beta_reduce
    rw [lineSupport_transition_card plan r st w d' bits]
    rfl
  rw [hprod_eq]
  field_simp [hpsi0_ne, hpsi1_ne]

private theorem short_support_disjoint_long_local (plan : Plan) (r : ℕ) (st : State)
    (w d' : Point) (hd' : d' ∈ shortDirections plan.cutoff) :
    Disjoint (candidateLineSupport plan r st w d')
      (liftGrid (schedule plan).grid (longBlockers (schedule plan) r st w)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz hl
  have hline := (Finset.mem_filter.mp hz).2
  have hdet := (Finset.mem_filter.mp hline).2
  have hzw := (Finset.mem_erase.mp (Finset.mem_filter.mp hline).1).1
  have hlong := (Finset.mem_filter.mp ((mem_liftGrid _ _ _).mp hl)).2.2.1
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
  exact (not_lt_of_ge hsize) (by simpa [schedule, ← he, hsize'] using hlong)

theorem vertexProxyExcept_expect (plan : Plan) (r horizon : ℕ) (st : State) (v d w : Point)
    (hRatio : longRatio plan r st w ≠ 0) :
    (∑ bits, roundLaw (schedule plan) r st bits * vertexProxyExcept plan r horizon st v d w bits) =
      ∏ d' ∈ (shortDirections plan.cutoff).erase d, ∑ bits, roundLaw (schedule plan) r st bits *
        compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits) := by
  let sc := schedule plan
  let D := (shortDirections plan.cutoff).erase d
  let L := liftGrid (schedule plan).grid (longBlockers sc r st w)
  let S := D.biUnion (candidateLineSupport plan r st w)
  let short (bits : (schedule plan).grid → Bool) := ∏ d' ∈ D,
    compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)
  let long (bits : (schedule plan).grid → Bool) := avoidLong plan r st w bits / longRatio plan r st w
  have hdisj : Disjoint L S := by
    apply Finset.disjoint_left.mpr
    intro z hz hzs
    obtain ⟨d', hd', hzd⟩ := Finset.mem_biUnion.mp hzs
    exact Finset.disjoint_left.mp
      (short_support_disjoint_long_local plan r st w d' (Finset.mem_of_mem_erase hd')) hzd hz
  have hlocalL : IsLocal L long := by
    classical
    intro bits other he
    have ha : (∀ z ∈ L, bits z = false) ↔ (∀ z ∈ L, other z = false) := by
      constructor <;> intro h z hz
      · rw [← he z hz, h z hz]
      · rw [he z hz, h z hz]
    change (if ∀ z ∈ L, bits z = false then (1 : ℝ) else 0) / longRatio plan r st w =
      (if ∀ z ∈ L, other z = false then (1 : ℝ) else 0) / longRatio plan r st w
    simp only [ha]
  have hlocalS : IsLocal S short := by
    intro bits other he
    apply Finset.prod_congr rfl
    intro d' hd'
    unfold shortLineHits
    congr 2
    exact Finset.filter_congr fun z hz => by rw [he z (Finset.mem_biUnion.mpr ⟨d', hd', hz⟩)]
  change (∑ bits, roundLaw sc r st bits * (long bits * short bits)) = _
  rw [show (∑ bits, roundLaw sc r st bits * (long bits * short bits)) =
      (∑ bits, roundLaw sc r st bits * long bits) *
        (∑ bits, roundLaw sc r st bits * short bits) from
      law_expect_mul_of_disjoint _ L S long short hdisj hlocalL hlocalS]
  have hlong : (∑ bits, roundLaw sc r st bits * long bits) = 1 := by
    classical
    have hcyl := include_avoid_cylinder (fun z : (schedule plan).grid => sampling sc r st z.val)
      ∅ L (Finset.disjoint_empty_left L)
    simp only [Finset.notMem_empty, false_implies, implies_true, true_and,
      Finset.prod_empty, one_mul] at hcyl
    let p (z : sc.grid) := sampling sc r st z.val
    have habs : expect p (avoidLong plan r st w) = longRatio plan r st w := by
      change (∑ bits : sc.grid → Bool, law p bits *
        (if ∀ z ∈ L, bits z = false then (1 : ℝ) else 0)) = ∏ z ∈ L, (1 - p z)
      simpa only [mul_ite, mul_one, mul_zero] using hcyl
    change expect p (fun bits => avoidLong plan r st w bits / longRatio plan r st w) = 1
    simp only [div_eq_mul_inv, expect_mul_const, habs, mul_inv_cancel₀ hRatio]
  rw [hlong, one_mul]
  let f (d' : Point) (bits : (schedule plan).grid → Bool) :=
    compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)
  have hlocal : ∀ d' ∈ D, IsLocal (candidateLineSupport plan r st w d') (f d') := by
    intro d' _ bits other he
    dsimp [f, shortLineHits]
    congr 2
    exact Finset.filter_congr fun z hz => by rw [he z hz]
  have hpair : (↑D : Set Point).PairwiseDisjoint (candidateLineSupport plan r st w) :=
    (candidateLineSupport_pairwiseDisjoint plan r st w).subset fun x hx =>
      Finset.mem_of_mem_erase hx
  unfold roundLaw
  exact law_expect_prod_of_pairwiseDisjoint (roundProbs sc r st) D
    (candidateLineSupport plan r st w) f hpair hlocal

theorem certified_vertexProxyExcept_range {n r horizon : ℕ} (hn : cutoff0 ≤ n) (ht : r + 1 ≤ horizon)
    (st : State) (v d w : Point)
    (hR : 1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st w)
    (bits : (schedule (certifiedPlan cutoff0 eta0 n)).grid → Bool) :
    vertexProxyExcept (certifiedPlan cutoff0 eta0 n) r horizon st v d w bits ∈
      Set.Icc 0 certifiedVertexCap := by
  let plan := certifiedPlan cutoff0 eta0 n
  have hPos : 0 < longRatio plan r st w := lt_of_lt_of_le (by norm_num) hR
  have hAvoid : avoidLong plan r st w bits ∈ Set.Icc 0 1 := by
    unfold avoidLong
    split <;> constructor <;> norm_num
  have hQuot : avoidLong plan r st w bits / longRatio plan r st w ≤ 2 := by
    apply (div_le_iff₀ hPos).mpr
    linarith only [hAvoid.2, hR]
  have hQuot0 := div_nonneg hAvoid.1 hPos.le
  have hF d' (hd' : d' ∈ (shortDirections cutoff0).erase d) := by
    obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp (Finset.mem_of_mem_erase hd')
    exact certified_compensatedShortFactor_range hn ht st w d' hsize hprim horient
      (shortLineHits plan r st w d' bits)
  have hcut : plan.cutoff = cutoff0 := certifiedPlan_cutoff n
  have hProd0 : 0 ≤ ∏ d' ∈ (shortDirections plan.cutoff).erase d,
      compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits) := by
    rw [hcut]
    exact Finset.prod_nonneg fun d' hd' => (hF d' hd').1
  have hProd : (∏ d' ∈ (shortDirections plan.cutoff).erase d,
      compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)) ≤
      shortFactorCap ^ (shortDirections cutoff0).card := by
    rw [hcut]
    calc
      _ ≤ ∏ _d' ∈ (shortDirections cutoff0).erase d, shortFactorCap :=
        Finset.prod_le_prod₀ (fun d' hd' => (hF d' hd').1) (fun d' hd' => (hF d' hd').2)
      _ = shortFactorCap ^ ((shortDirections cutoff0).erase d).card := by simp
      _ ≤ shortFactorCap ^ (shortDirections cutoff0).card :=
        pow_le_pow_right₀ one_le_shortFactorCap Finset.card_erase_le
  exact ⟨mul_nonneg hQuot0 hProd0, mul_le_mul hQuot hProd hProd0 (by norm_num)⟩

theorem certified_compensatedShortFactor_drift_le_of_lt_two {n r horizon : ℕ} (hn : cutoff0 ≤ n)
    (ht : r + 1 ≤ horizon) (st : State) (w d' : Point) (hsize : directionSize d' ≤ cutoff0)
    (hprim : Int.gcd d'.1 d'.2 = 1) (horient : 0 < d'.1 ∨ d' = (0, 1))
    (hcount : (lineSupport st.raw w d').card < 2) (hlong : ∀ z, 0 ≤ st.longSurvival z)
    (δ : ℝ)
    (hδ : let plan := certifiedPlan cutoff0 eta0 n
      |shortSampleMass plan r st w d' - shortLoadStep plan r w d' /
        Bench.Tier1ODE.psi (clock (load plan w d' r))| ≤ δ) :
    let plan := certifiedPlan cutoff0 eta0 n
    |(∑ bits, roundLaw (schedule plan) r st bits *
        compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)) -
      shortLineHarmonic plan r horizon w d' ((lineSupport st.raw w d').card)| ≤
      shortFactorError plan r st w d' δ := by
  intro plan
  let sc := schedule plan
  have hincSc : 0 ≤ sc.increment r := schedule_increment_nonneg plan r (certified_increment_nonneg n r)
  have hshortSc : ∀ z, 0 ≤ sc.shortSurvival r z :=
    fun z => schedule_shortSurvival_nonneg plan r z (shortWeight_pos plan r z).le
  let p (z : sc.grid) : Set.Icc (0 : ℝ) 1 := ⟨roundProbs sc r st z,
    roundProbs_nonneg sc r st hincSc hshortSc hlong z, roundProbs_le_one sc r st z⟩
  rw [roundLaw_eq_law]
  have hinc : ∀ j < horizon, 0 ≤ plan.increment j := fun j _ => certified_increment_nonneg n j
  have hgap : load plan w d' horizon ≤ 2 - 2 * cShortGap :=
    certifiedPlan_load_le_gap_of_short hn w d' hsize hprim horient
  have hU : clock (load plan w d' horizon) ≤ UShort :=
    certifiedPlan_clock_le_U (t := horizon) hn w d' hsize hprim horient
  exact short_direction_harmonic_step_abs_error plan w d' r horizon p
    (candidateLineSupport plan r st w d') (lineSupport st.raw w d').card hcount cShortGap_pos ht
    hinc hgap hU hδ

/-- Error of the `(shortDirections cutoff0).erase d` product in `certified_shortProductExcept_drift_le`. -/
noncomputable def certifiedShortProductExceptError (n r : ℕ) (st : State) (w d : Point)
    (δ : Point → ℝ) : ℝ :=
  let plan := certifiedPlan cutoff0 eta0 n
  shortFactorCap ^ (shortDirections cutoff0).card *
    ∑ d' ∈ (shortDirections cutoff0).erase d, shortFactorError plan r st w d' (δ d')

theorem certified_shortProductExcept_drift_le {n r horizon : ℕ} (hn : cutoff0 ≤ n)
    (ht : r + 1 ≤ horizon) (st : State) (v d w : Point)
    (hd : d ∈ shortDirections cutoff0) (hvw : detFromLine v d w = 0)
    (hOpen : IsOpenExceptLine v d (st.raw : Set Point) w)
    (hlong : ∀ z, 0 ≤ st.longSurvival z)
    (δ : Point → ℝ) (hδ : ∀ d' ∈ (shortDirections cutoff0).erase d,
      let plan := certifiedPlan cutoff0 eta0 n
      |shortSampleMass plan r st w d' - shortLoadStep plan r w d' /
        Bench.Tier1ODE.psi (clock (load plan w d' r))| ≤ δ d') :
    let plan := certifiedPlan cutoff0 eta0 n
    |(∏ d' ∈ (shortDirections cutoff0).erase d, ∑ bits, roundLaw (schedule plan) r st bits *
        compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)) -
      vertexHarmonicExcept plan st.raw r horizon w d| ≤
      certifiedShortProductExceptError n r st w d δ := by
  intro plan
  let sc := schedule plan
  let p := roundProbs sc r st
  have hincSc : 0 ≤ sc.increment r := schedule_increment_nonneg plan r (certified_increment_nonneg n r)
  have hshortSc : ∀ z, 0 ≤ sc.shortSurvival r z :=
    fun z => schedule_shortSurvival_nonneg plan r z (shortWeight_pos plan r z).le
  have hp0 := roundProbs_nonneg sc r st hincSc hshortSc hlong
  have hp1 := roundProbs_le_one sc r st
  have hcut : plan.cutoff = cutoff0 := certifiedPlan_cutoff n
  have hprod :
      |(∏ d' ∈ (shortDirections cutoff0).erase d, ∑ bits, roundLaw sc r st bits *
          compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)) -
        vertexHarmonicExcept plan st.raw r horizon w d| ≤
        shortFactorCap ^ ((shortDirections cutoff0).erase d).card *
          ∑ d' ∈ (shortDirections cutoff0).erase d, shortFactorError plan r st w d' (δ d') := by
    unfold vertexHarmonicExcept
    rw [hcut]
    apply abs_prod_sub_prod_le _ one_le_shortFactorCap
    · intro d' hd'
      let f (bits : sc.grid → Bool) :=
        compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits)
      obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp (Finset.mem_of_mem_erase hd')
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
      obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp (Finset.mem_of_mem_erase hd')
      have h := certified_shortLineHarmonic_range hn (by omega : r ≤ horizon) w d' hsize hprim horient
        (lineSupport st.raw w d').card
      exact ⟨h.1, h.2.trans one_add_UShort_le_shortFactorCap⟩
    · intro d' hd'
      obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp (Finset.mem_of_mem_erase hd')
      have hcount := lineSupport_card_lt_two_of_isOpenExceptLine plan st.raw
        (by rwa [hcut]) hOpen hvw (by rwa [hcut])
      exact certified_compensatedShortFactor_drift_le_of_lt_two hn ht st w d' hsize hprim horient
        hcount hlong (δ d') (hδ d' hd')
  refine hprod.trans ?_
  unfold certifiedShortProductExceptError
  have hpow : shortFactorCap ^ ((shortDirections cutoff0).erase d).card ≤
      shortFactorCap ^ (shortDirections cutoff0).card :=
    pow_le_pow_right₀ one_le_shortFactorCap Finset.card_erase_le
  have hsum_nn : 0 ≤ ∑ d' ∈ (shortDirections cutoff0).erase d, shortFactorError plan r st w d' (δ d') := by
    refine Finset.sum_nonneg fun d' hd' => ?_
    exact (abs_nonneg _).trans (by
      obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp (Finset.mem_of_mem_erase hd')
      have hcount := lineSupport_card_lt_two_of_isOpenExceptLine plan st.raw
        (by rwa [hcut]) hOpen hvw (by rwa [hcut])
      exact certified_compensatedShortFactor_drift_le_of_lt_two hn ht st w d' hsize hprim horient
        hcount hlong (δ d') (hδ d' hd'))
  exact mul_le_mul_of_nonneg_right hpow hsum_nn

private theorem shortLine_spans_of_det_zero' {x z a d : Point} (hzx : z ≠ x)
    (hd : detFromLine x d z = 0) (ha : det x z a = 0) : detFromLine x d a = 0 := by
  have h₁ : (z.1 - x.1) * detFromLine x d a = 0 := by
    unfold det detFromLine at *
    linear_combination d.1 * ha + (a.1 - x.1) * hd
  have h₂ : (z.2 - x.2) * detFromLine x d a = 0 := by
    unfold det detFromLine at *
    linear_combination d.2 * ha + (a.2 - x.2) * hd
  by_contra hn
  exact hzx (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hn))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hn)))

private theorem exists_short_direction' {A : ℕ} {x z : Point} (hne : z ≠ x)
    (hstep : stepSize x z ≤ A) : ∃ d ∈ shortDirections A, detFromLine x d z = 0 := by
  let dx : ℤ := z.1 - x.1
  let dy : ℤ := z.2 - x.2
  let g : ℕ := displacementGCD x z
  have hg : 0 < g := by
    by_cases hx : dx = 0
    · have hy : dy ≠ 0 := fun h => hne (Prod.ext (by omega) (by omega))
      exact Int.gcd_pos_of_ne_zero_right dx hy
    · exact Int.gcd_pos_of_ne_zero_left dy hx
  let e : Point := (dx / (g : ℤ), dy / (g : ℤ))
  have he : Int.gcd e.1 e.2 = 1 := Int.gcd_ediv_gcd_ediv_gcd hg
  have hx : dx = (g : ℤ) * e.1 := (Int.mul_ediv_cancel' (Int.gcd_dvd_left dx dy)).symm
  have hy : dy = (g : ℤ) * e.2 := (Int.mul_ediv_cancel' (Int.gcd_dvd_right dx dy)).symm
  have hsize : directionSize e = stepSize x z := by
    change max e.1.natAbs e.2.natAbs = max dx.natAbs dy.natAbs / g
    have hxa := congrArg Int.natAbs hx
    have hya := congrArg Int.natAbs hy
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hxa hya
    rw [hxa, hya, Nat.mul_max_mul_left, Nat.mul_div_cancel_left _ hg]
  have hdet : detFromLine x e z = 0 := by
    change e.1 * dy - e.2 * dx = 0
    rw [hx, hy]
    ring
  rcases lt_trichotomy 0 e.1 with hpos | hzero | hneg
  · exact ⟨e, mem_shortDirections_iff.mpr ⟨hsize.le.trans hstep, he, Or.inl hpos⟩, hdet⟩
  · have hdy : dx = 0 := by rw [hx, ← hzero, mul_zero]
    have hbound : 1 ≤ A := by
      have habs : e.2.natAbs = 1 := by simpa [← hzero] using he
      calc
        1 = e.2.natAbs := habs.symm
        _ ≤ directionSize e := le_max_right _ _
        _ ≤ A := hsize.le.trans hstep
    exact ⟨(0, 1), mem_shortDirections_iff.mpr ⟨by simpa [directionSize] using hbound,
      by decide, Or.inr rfl⟩, by unfold detFromLine dx at *; dsimp; omega⟩
  · let d : Point := (-e.1, -e.2)
    exact ⟨d, mem_shortDirections_iff.mpr ⟨by simpa [d, directionSize] using hsize.le.trans hstep,
      by simpa [d, Int.gcd] using he, Or.inl (by simpa [d] using neg_pos.mpr hneg)⟩,
      by simp only [d, detFromLine] at hdet ⊢; linear_combination -hdet⟩

theorem actualExcept_eq_proxyExcept_of_open (plan : Plan) (r horizon : ℕ) (st : State)
    {v d w : Point} (hd : d ∈ shortDirections plan.cutoff) (hvw : detFromLine v d w = 0)
    (bits : (schedule plan).grid → Bool) (hlong : st.longSurvival w ≠ 0)
    (hR : longRatio plan r st w ≠ 0)
    (hopen : IsOpenExceptLine v d ((transition (schedule plan) r st bits).raw : Set Point) w) :
    actualExcept plan r horizon st v d w bits = vertexProxyExcept plan r horizon st v d w bits := by
  classical
  let sc := schedule plan
  let L := liftGrid sc.grid (longBlockers sc r st w)
  have havoid : ∀ z ∈ L, bits z = false := by
    intro z hz
    have hblock := (mem_liftGrid _ _ _).mp hz
    cases hb : bits z
    · rfl
    · exfalso
      obtain ⟨hzc, hzw, _, hcard⟩ := Finset.mem_filter.mp hblock
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (witnesses st w z.val).card)
      obtain ⟨haraw, haw, hadet⟩ := Finset.mem_filter.mp ha
      have hz_draw : z.val ∈ drawn sc r st (liftBits sc.grid bits) :=
        Finset.mem_filter.mpr ⟨hzc, (liftBits_at sc.grid bits z).trans hb⟩
      have hz_out : z.val ∈ (transition sc r st bits).raw := Finset.mem_union_right _ hz_draw
      have ha_out : a ∈ (transition sc r st bits).raw := Finset.mem_union_left _ haraw
      have hza : z.val ≠ a := fun h =>
        Finset.disjoint_left.mp (drawn_disjoint_raw sc r st (liftBits sc.grid bits)) hz_draw (h ▸ haraw)
      have hvz : detFromLine v d z.val ≠ 0 :=
        longBlockers_disjoint_lineVertices plan r st hd hvw hblock
      exact hopen.2 z.val hz_out a ha_out hza (Or.inl hvz) (by
        unfold det at hadet ⊢; linear_combination hadet)
  unfold actualExcept vertexProxyExcept avoidLong
  dsimp only
  rw [ite_eq_left hopen, ite_eq_left havoid, compensatedShortProductExcept_eq plan r horizon st hd hvw bits]
  unfold compensator
  rw [transition_longSurvival_eq_mul_survivalProduct sc r st bits w,
    schedule_shortSurvival_eq, schedule_shortSurvival_eq]
  have hsurv : survivalProduct (fun w => sampling sc r st w.val)
      (liftGrid sc.grid (longBlockers sc r st w)) = longRatio plan r st w := rfl
  rw [hsurv]
  field_simp [(shortWeight_pos plan (r + 1) w).ne', hlong, hR]

theorem vertexProxyExcept_zero_of_mixed_witness (plan : Plan) (r horizon : ℕ) (st : State)
    {v d w : Point} (hd : d ∈ shortDirections plan.cutoff) (hvw : detFromLine v d w = 0)
    (bits : (schedule plan).grid → Bool) (hopen : IsOpenExceptLine v d (st.raw : Set Point) w)
    {z a : Point} (hz : z ∈ drawn (schedule plan) r st (liftBits (schedule plan).grid bits))
    (hzw : z ≠ w) (ha : a ∈ st.raw) (hcol : det w z a = 0)
    (hdet_ne : detFromLine v d z ≠ 0 ∨ detFromLine v d a ≠ 0) :
    vertexProxyExcept plan r horizon st v d w bits = 0 := by
  classical
  let sc := schedule plan
  have hvz_ne : detFromLine v d z ≠ 0 := by
    intro hvz
    have hwz : detFromLine w d z = 0 := by rwa [detFromLine_sub_eq hvw]
    have hwa : detFromLine w d a = 0 := shortLine_spans_of_det_zero' hzw hwz hcol
    have hva : detFromLine v d a = 0 := by rwa [← detFromLine_sub_eq hvw]
    exact hdet_ne.elim (fun h => h hvz) (fun h => h hva)
  have hva_ne : detFromLine v d a ≠ 0 := by
    intro hva
    have hwa : detFromLine w d a = 0 := by rwa [detFromLine_sub_eq hvw]
    have haw : a ≠ w := fun h => hopen.1 (h ▸ ha)
    have hcol' : det w a z = 0 := by unfold det at hcol ⊢; linear_combination -hcol
    have hwz : detFromLine w d z = 0 := shortLine_spans_of_det_zero' haw hwa hcol'
    exact hvz_ne (by rwa [← detFromLine_sub_eq hvw])
  by_cases hlong : plan.cutoff < stepSize w z
  · have hzc := (Finset.mem_filter.mp hz).1
    let z' : sc.grid := ⟨z, ((mem_candidates_iff sc r st z).mp hzc).1⟩
    have hwit_card : (witnesses st w z).card = 1 := by
      have haw : a ≠ w := fun h => hopen.1 (h ▸ ha)
      have ha_wit : a ∈ witnesses st w z := Finset.mem_filter.mpr ⟨ha, haw, hcol⟩
      refine le_antisymm ?_ (Finset.card_pos.mpr ⟨a, ha_wit⟩)
      refine Finset.card_le_one_iff.mpr fun {b c} hb hc => ?_
      have hb_eq : b = a := by
        by_contra hba
        obtain ⟨hbraw, _, hbdet⟩ := Finset.mem_filter.mp hb
        have hdet := (det_collinear_trans hzw.symm hba hbdet hcol).2 (det_self_left _ _)
        exact hopen.2 b hbraw a ha hba (Or.inr hva_ne) (by
          unfold det at hdet ⊢; linear_combination hdet)
      have hc_eq : c = a := by
        by_contra hca
        obtain ⟨hcraw, _, hcdet⟩ := Finset.mem_filter.mp hc
        have hdet := (det_collinear_trans hzw.symm hca hcdet hcol).2 (det_self_left _ _)
        exact hopen.2 c hcraw a ha hca (Or.inr hva_ne) (by
          unfold det at hdet ⊢; linear_combination hdet)
      exact hb_eq.trans hc_eq.symm
    have hblocked : z ∈ longBlockers sc r st w := Finset.mem_filter.mpr
      ⟨hzc, hzw, by rw [schedule_longDirection_eq]; exact hlong, hwit_card⟩
    have hbit : bits z' = true := (liftBits_at sc.grid bits z').symm.trans (Finset.mem_filter.mp hz).2
    have hfail : ¬ ∀ u ∈ liftGrid sc.grid (longBlockers sc r st w), bits u = false := by
      intro h
      exact Bool.noConfusion (hbit.symm.trans (h z' ((mem_liftGrid _ _ _).mpr hblocked)))
    have hzero : avoidLong plan r st w bits = 0 := ite_eq_right hfail
    unfold vertexProxyExcept
    rw [hzero, zero_div, zero_mul]
  · obtain ⟨d', hd', hdcol⟩ := exists_short_direction' hzw (le_of_not_gt hlong)
    have hne_d : d' ≠ d := by
      intro he
      subst he
      exact hvz_ne (by rwa [← detFromLine_sub_eq hvw])
    have had := shortLine_spans_of_det_zero' hzw hdcol hcol
    let out := transition sc r st bits
    have ha' : a ∈ lineSupport out.raw w d' := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨fun h => hopen.1 (h ▸ ha), Finset.mem_union_left _ ha⟩, had⟩
    have hz' : z ∈ lineSupport out.raw w d' := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hzw, Finset.mem_union_right _ hz⟩, hdcol⟩
    have hne : z ≠ a := fun h => Finset.disjoint_left.mp
      (drawn_disjoint_raw sc r st (liftBits sc.grid bits)) hz (h ▸ ha)
    have htwo : 2 ≤ (lineSupport out.raw w d').card := by
      have hsub : ({z, a} : Finset Point) ⊆ lineSupport out.raw w d' := by
        simpa [Finset.insert_subset_iff] using And.intro hz' ha'
      simpa [Finset.card_insert_of_notMem, hne] using Finset.card_le_card hsub
    rw [lineSupport_transition_card] at htwo
    have hzero : compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits) = 0 := by
      unfold compensatedShortFactor shortLineHarmonic
      rw [NibbleHarmonicStep.harmonic_of_two_le htwo, zero_mul]
    unfold vertexProxyExcept
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne_d, hd'⟩) hzero, mul_zero]

theorem actualExcept_eq_proxyExcept_of_no_fresh_witness (plan : Plan) (r horizon : ℕ) (st : State)
    {v d w : Point} (hd : d ∈ shortDirections plan.cutoff) (hvw : detFromLine v d w = 0)
    (bits : (schedule plan).grid → Bool) (hlong : st.longSurvival w ≠ 0)
    (hR : longRatio plan r st w ≠ 0) (hopen : IsOpenExceptLine v d (st.raw : Set Point) w)
    (hself : w ∉ drawn (schedule plan) r st (liftBits (schedule plan).grid bits))
    (hpair : ∀ z ∈ drawn (schedule plan) r st (liftBits (schedule plan).grid bits),
      ∀ a ∈ drawn (schedule plan) r st (liftBits (schedule plan).grid bits), z ≠ a → det w z a ≠ 0) :
    actualExcept plan r horizon st v d w bits = vertexProxyExcept plan r horizon st v d w bits := by
  classical
  by_cases hnew : IsOpenExceptLine v d ((transition (schedule plan) r st bits).raw : Set Point) w
  · exact actualExcept_eq_proxyExcept_of_open plan r horizon st hd hvw bits hlong hR hnew
  have hmixed : ∃ z ∈ drawn (schedule plan) r st (liftBits (schedule plan).grid bits),
      ∃ a ∈ st.raw, det w z a = 0 ∧ (detFromLine v d z ≠ 0 ∨ detFromLine v d a ≠ 0) := by
    by_contra! habs
    apply hnew
    change IsOpenExceptLine v d ((st.raw ∪ drawn (schedule plan) r st
      (liftBits (schedule plan).grid bits) : Finset Point) : Set Point) w
    constructor
    · intro hx
      exact (Finset.mem_union.mp hx).elim hopen.1 hself
    · intro a ha b hb hab hne hDet
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact hopen.2 a ha b hb hab hne hDet
      · have h0 := habs b hb a ha (by unfold det at hDet ⊢; linear_combination -hDet)
        exact hne.elim (fun h => h h0.2) (fun h => h h0.1)
      · have h0 := habs a ha b hb hDet
        exact hne.elim (fun h => h h0.1) (fun h => h h0.2)
      · exact hpair a ha b hb hab hDet
  obtain ⟨z, hz, a, ha, hcol, hne⟩ := hmixed
  have hzw : z ≠ w := fun h => hself (h ▸ hz)
  rw [vertexProxyExcept_zero_of_mixed_witness plan r horizon st hd hvw bits hopen hz hzw ha hcol hne]
  exact ite_eq_right hnew

theorem actualExcept_range {n r horizon : ℕ} (hn : cutoff0 ≤ n) (ht : r + 1 ≤ horizon)
    (st : State) {v d w : Point} (hd : d ∈ shortDirections cutoff0) (hvw : detFromLine v d w = 0)
    (hlong : st.longSurvival w ≠ 0)
    (hR : 1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st w)
    (bits : (schedule (certifiedPlan cutoff0 eta0 n)).grid → Bool) :
    actualExcept (certifiedPlan cutoff0 eta0 n) r horizon st v d w bits ∈
      Set.Icc 0 certifiedVertexCap := by
  classical
  let plan := certifiedPlan cutoff0 eta0 n
  have hcut : plan.cutoff = cutoff0 := certifiedPlan_cutoff n
  have hRne : longRatio plan r st w ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hR)
  by_cases hopen : IsOpenExceptLine v d ((transition (schedule plan) r st bits).raw : Set Point) w
  · rw [actualExcept_eq_proxyExcept_of_open plan r horizon st (by rwa [hcut]) hvw bits hlong hRne hopen]
    exact certified_vertexProxyExcept_range hn ht st v d w hR bits
  · have hzero : actualExcept plan r horizon st v d w bits = 0 := ite_eq_right hopen
    rw [hzero]
    have hb := certified_vertexProxyExcept_range hn ht st v d w hR bits
    exact ⟨le_rfl, hb.1.trans hb.2⟩

theorem abs_actualExcept_sub_proxyExcept_le {n r horizon : ℕ} (hn : cutoff0 ≤ n) (ht : r + 1 ≤ horizon)
    (st : State) {v d w : Point} (hd : d ∈ shortDirections cutoff0) (hvw : detFromLine v d w = 0)
    (hlong : st.longSurvival w ≠ 0)
    (hR : 1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st w)
    (hOpen : IsOpenExceptLine v d (st.raw : Set Point) w)
    (bits : (schedule (certifiedPlan cutoff0 eta0 n)).grid → Bool) :
    let plan := certifiedPlan cutoff0 eta0 n
    |actualExcept plan r horizon st v d w bits - vertexProxyExcept plan r horizon st v d w bits| ≤
      certifiedVertexCap * exceptionalDrawCount (schedule plan) r st w bits := by
  intro plan
  let sc := schedule plan
  have hcut : plan.cutoff = cutoff0 := certifiedPlan_cutoff n
  have hRne : longRatio plan r st w ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hR)
  have hB0 : 0 ≤ certifiedVertexCap := by
    have hb := certified_vertexProxyExcept_range hn ht st v d w hR bits
    exact hb.1.trans hb.2
  rcases lt_or_ge (exceptionalDrawCount sc r st w bits) 1 with hlt | hge
  · obtain ⟨hSelf, hPair⟩ := no_fresh_witness_of_exceptionalDrawCount_lt_one sc r st w bits hlt
    rw [actualExcept_eq_proxyExcept_of_no_fresh_witness plan r horizon st (by rwa [hcut]) hvw bits
      hlong hRne hOpen hSelf hPair, sub_self, abs_zero]
    exact mul_nonneg hB0 (exceptionalDrawCount_nonneg _ _ _ _ _)
  · have ha := actualExcept_range hn ht st hd hvw hlong hR bits
    have hp := certified_vertexProxyExcept_range hn ht st v d w hR bits
    have hb : |actualExcept plan r horizon st v d w bits -
        vertexProxyExcept plan r horizon st v d w bits| ≤ certifiedVertexCap := by
      rw [abs_le]
      exact ⟨by linarith only [ha.1, hp.2], by linarith only [ha.2, hp.1]⟩
    exact hb.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hge hB0)

theorem shortLineObservable_eq_sum_actualExcept (plan : Plan) (r horizon : ℕ) (st : State)
    (v d : Point) (hlong : ∀ w, 0 < st.longSurvival w)
    (bits : (schedule plan).grid → Bool) :
    shortLineObservable plan (r + 1) horizon (transition (schedule plan) r st bits) v d =
      (Bench.Tier1ODE.psi (clock (load plan v d r)) / (plan.side : ℝ)) *
        ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle horizon) v d,
          if IsOpenExceptLine v d (st.raw : Set Point) w then
            actualExcept plan r horizon st v d w bits / compensator (schedule plan) r st w
          else 0 := by
  classical
  let sc := schedule plan
  let out := transition sc r st bits
  unfold shortLineObservable actualExcept
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hpsi_ne : Bench.Tier1ODE.psi (clock (load plan v d r)) ≠ 0 :=
    (psi_pos (clock_nonneg _)).ne'
  have hcomp_ne : compensator sc r st w ≠ 0 := by
    unfold compensator
    rw [schedule_shortSurvival_eq]
    exact (mul_pos (shortWeight_pos plan r w) (hlong w)).ne'
  by_cases ho1 : IsOpenExceptLine v d (out.raw : Set Point) w
  · have ho0 : IsOpenExceptLine v d (st.raw : Set Point) w :=
      isOpenExceptLine_of_subset (fun x hx => Finset.mem_union_left _ hx) ho1
    rw [ite_eq_left ho1, ite_eq_left ho0, ite_eq_left ho1]
    field_simp [hpsi_ne, hcomp_ne]
    rw [mul_div_mul_right _ _ hcomp_ne]
  · by_cases ho0 : IsOpenExceptLine v d (st.raw : Set Point) w
    · rw [ite_eq_right ho1, ite_eq_left ho0, ite_eq_right ho1]
      simp
    · rw [ite_eq_right ho1, ite_eq_right ho0]
      simp

theorem shortLineObservable_step_drift_le {n r horizon : ℕ} (hn : cutoff0 ≤ n)
    (ht : r + 1 ≤ horizon) (st : State) (v d : Point) (hd : d ∈ shortDirections cutoff0)
    (hlong : ∀ w, 0 < st.longSurvival w)
    (hR : ∀ w ∈ lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
        (certifiedPlan cutoff0 eta0 n).rectangle horizon) v d,
      IsOpenExceptLine v d (st.raw : Set Point) w →
      1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st w)
    (δ : Point → Point → ℝ)
    (hδ : ∀ w ∈ lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
        (certifiedPlan cutoff0 eta0 n).rectangle horizon) v d,
      IsOpenExceptLine v d (st.raw : Set Point) w →
      ∀ d' ∈ (shortDirections cutoff0).erase d,
        let plan := certifiedPlan cutoff0 eta0 n
        |shortSampleMass plan r st w d' - shortLoadStep plan r w d' /
          Bench.Tier1ODE.psi (clock (load plan w d' r))| ≤ δ w d') :
    let plan := certifiedPlan cutoff0 eta0 n
    let sc := schedule plan
    |expect (roundProbs sc r st)
        (fun bits => shortLineObservable plan (r + 1) horizon (transition sc r st bits) v d) -
        shortLineObservable plan r horizon st v d| ≤
      (Bench.Tier1ODE.psi (clock (load plan v d r)) / (plan.side : ℝ)) *
        ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle horizon) v d,
          if IsOpenExceptLine v d (st.raw : Set Point) w then
            (certifiedVertexCap * exceptionalDrawMean sc r st w +
              certifiedShortProductExceptError n r st w d (δ w)) / compensator sc r st w
          else 0 := by
  intro plan sc
  let p := roundProbs sc r st
  let L := lineVertices (plan.grid ∩ plan.rectangle horizon) v d
  have hincSc : 0 ≤ sc.increment r := schedule_increment_nonneg plan r (certified_increment_nonneg n r)
  have hshortSc : ∀ z, 0 ≤ sc.shortSurvival r z :=
    fun z => schedule_shortSurvival_nonneg plan r z (shortWeight_pos plan r z).le
  have hp0 := roundProbs_nonneg sc r st hincSc hshortSc (fun z => (hlong z).le)
  have hp1 := roundProbs_le_one sc r st
  have hExp_eq : expect p (fun bits => shortLineObservable plan (r + 1) horizon (transition sc r st bits) v d) =
      (Bench.Tier1ODE.psi (clock (load plan v d r)) / (plan.side : ℝ)) *
        ∑ w ∈ L, if IsOpenExceptLine v d (st.raw : Set Point) w then
          expect p (actualExcept plan r horizon st v d w) / compensator sc r st w else 0 := by
    have hpt : (fun bits => shortLineObservable plan (r + 1) horizon (transition sc r st bits) v d) =
        fun bits => (Bench.Tier1ODE.psi (clock (load plan v d r)) / (plan.side : ℝ)) *
          ∑ w ∈ L, if IsOpenExceptLine v d (st.raw : Set Point) w then
            actualExcept plan r horizon st v d w bits / compensator sc r st w else 0 := by
      funext bits
      exact shortLineObservable_eq_sum_actualExcept plan r horizon st v d hlong bits
    rw [hpt, expect_const_mul, expect_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases ho : IsOpenExceptLine v d (st.raw : Set Point) w
    · simp only [ite_eq_left ho, div_eq_mul_inv]
      exact expect_mul_const p _ _
    · simp only [ite_eq_right ho]
      exact expect_const p 0
  rw [hExp_eq]
  have hObs_eq : shortLineObservable plan r horizon st v d =
      (Bench.Tier1ODE.psi (clock (load plan v d r)) / (plan.side : ℝ)) *
        ∑ w ∈ L, if IsOpenExceptLine v d (st.raw : Set Point) w then
          vertexHarmonicExcept plan st.raw r horizon w d / compensator sc r st w else 0 := rfl
  rw [hObs_eq, ← mul_sub]
  have hpref_nn : 0 ≤ Bench.Tier1ODE.psi (clock (load plan v d r)) / (plan.side : ℝ) :=
    div_nonneg (psi_pos (clock_nonneg _)).le (Nat.cast_nonneg _)
  rw [abs_mul, abs_of_nonneg hpref_nn]
  refine mul_le_mul_of_nonneg_left ?_ hpref_nn
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
  by_cases ho : IsOpenExceptLine v d (st.raw : Set Point) w
  · simp only [ite_eq_left ho]
    have hcomp_pos : 0 < compensator sc r st w := by
      unfold compensator
      rw [schedule_shortSurvival_eq]
      exact mul_pos (shortWeight_pos plan r w) (hlong w)
    rw [← sub_div, abs_div, abs_of_pos hcomp_pos]
    refine div_le_div_of_nonneg_right ?_ hcomp_pos.le
    have hvw : detFromLine v d w = 0 := (Finset.mem_filter.mp hw).2
    have hRw := hR w hw ho
    have hRne : longRatio plan r st w ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hRw)
    have h1 : |expect p (actualExcept plan r horizon st v d w) -
        expect p (vertexProxyExcept plan r horizon st v d w)| ≤
        certifiedVertexCap * exceptionalDrawMean sc r st w := by
      rw [← expect_exceptionalDrawCount sc r st w, ← expect_const_mul]
      exact abs_expect_sub_le p hp0 hp1 fun bits =>
        abs_actualExcept_sub_proxyExcept_le hn ht st hd hvw (hlong w).ne' hRw ho bits
    have h2 : |expect p (vertexProxyExcept plan r horizon st v d w) -
        vertexHarmonicExcept plan st.raw r horizon w d| ≤
        certifiedShortProductExceptError n r st w d (δ w) := by
      have hexp : expect p (vertexProxyExcept plan r horizon st v d w) =
          ∏ d' ∈ (shortDirections plan.cutoff).erase d, ∑ bits, roundLaw sc r st bits *
            compensatedShortFactor plan r horizon st w d' (shortLineHits plan r st w d' bits) := by
        unfold expect
        rw [← roundLaw_eq_law]
        exact vertexProxyExcept_expect plan r horizon st v d w hRne
      rw [hexp, certifiedPlan_cutoff n]
      exact certified_shortProductExcept_drift_le hn ht st v d w hd hvw ho
        (fun z => (hlong z).le) (δ w) (hδ w hw ho)
    exact (abs_sub_le _ (expect p (vertexProxyExcept plan r horizon st v d w)) _).trans
      (add_le_add h1 h2)
  · simp [ho]

end ShortExceptionalRoundDrift

end NibbleG3shortClosure
