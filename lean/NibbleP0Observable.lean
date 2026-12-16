import NibbleP0MassBridge
import NibbleP0RectangleBounds
import NibbleG3shortFreedman

/-! Global rectangle product-harmonic observable `p0Observable`, its initial and terminal
    identities, nonnegativity, and certified rectangle-in-grid inclusion. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds NibbleRectanglePlan
open NibblePlanSubdivision NibbleLongHarmonicObservables NibblePhiBounds NibbleMedDirectionBudget
open NibbleCertifiedLineLoad NibbleGammaEventOne NibbleClockHorizonClosure NibbleAggregateClosure NibbleAggregatePlanClosure
open NibbleMedLineGamma NibbleG4RoundDrift NibbleG4CertifiedRoundDrift
open NibbleG3shortClosure NibbleG3shortFreedman NibbleCertifiedActiveCountClosure
open NibbleP0MassBridge NibbleP0RectangleBounds
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleP0Observable

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

theorem schedule_certifiedPlan_eq (n : ℕ) :
    schedule (certifiedPlan cutoff0 eta0 n) = sc₀ n := rfl

private theorem schedule_grid_eq (p : Plan) : (schedule p).grid = p.grid := rfl
private theorem schedule_rectangle_eq (p : Plan) (t : ℕ) : (schedule p).rectangle t = p.rectangle t := rfl
private theorem schedule_side_eq (p : Plan) : (schedule p).side = p.side := rfl

/-- Every rectangle in `rectangleSchedule` is a subset of the `n × n` grid. -/
theorem rectangleSchedule_rectangle_subset_grid (ls : List RectangleStage) (cutoff : ℕ)
    (η : ℝ) (n q : ℕ) :
    (rectangleSchedule ls cutoff η n).rectangle q ⊆ (rectangleSchedule ls cutoff η n).grid := by
  let rs := rounds ((n : ℝ) ^ (η / 5)) (ls.map (latticeStage n))
  change (rs[q]?.getD ⟨∅, 0⟩).rectangle ⊆ RawNibbleTarget.grid n
  cases hget : rs[q]? with
  | none =>
    simp only [Option.getD_none, Finset.empty_subset]
  | some s =>
    simp only [Option.getD_some]
    obtain ⟨t, ht_map, _, hrect_eq, _⟩ :=
      mem_rounds ((n : ℝ) ^ (η / 5)) (ls.map (latticeStage n)) (List.mem_of_getElem? hget)
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht_map
    rw [hrect_eq]
    intro v hv
    rw [mem_latticeStage] at hv
    exact hv.1

theorem certifiedSchedule_rectangle_subset_grid (n q : ℕ) :
    (sc₀ n).rectangle q ⊆ (sc₀ n).grid :=
  rectangleSchedule_rectangle_subset_grid (stages fullLeaves) cutoff0 eta0 n q

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower

theorem certifiedPlan_rectangle_subset_grid (n q : ℕ) :
    (certifiedPlan cutoff0 eta0 n).rectangle q ⊆ (certifiedPlan cutoff0 eta0 n).grid := by
  have h := certifiedSchedule_rectangle_subset_grid n q
  rw [← schedule_certifiedPlan_eq n, schedule_rectangle_eq, schedule_grid_eq] at h
  exact h

/-- At `r = 0` with empty `raw`, `vertexHarmonic` equals `1`. -/
theorem vertexHarmonic_initial (plan : Plan) (horizon : ℕ) (w : Point) :
    vertexHarmonic plan ∅ 0 horizon w = 1 := by
  unfold vertexHarmonic phiProduct
  refine Finset.prod_eq_one fun d' _ => ?_
  dsimp only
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

/-- Global rectangle product-harmonic observable `N_r` for target horizon `horizon`. -/
noncomputable def p0Observable (plan : Plan) (r horizon : ℕ) (st : State) : ℝ :=
  (1 / (plan.side : ℝ)) *
    ∑ w ∈ plan.grid ∩ plan.rectangle horizon,
      if OpenFlipWitness.IsOpen (st.raw : Set Point) w then
        vertexHarmonic plan st.raw r horizon w / compensator (schedule plan) r st w
      else 0

/-- At `r = 0`, `N_0 = |plan.grid ∩ plan.rectangle horizon| / plan.side`. -/
theorem p0Observable_initial (plan : Plan) (horizon : ℕ) :
    p0Observable plan 0 horizon initial =
      ((plan.grid ∩ plan.rectangle horizon).card : ℝ) / (plan.side : ℝ) := by
  unfold p0Observable
  have hterm : ∀ w ∈ plan.grid ∩ plan.rectangle horizon,
      (if OpenFlipWitness.IsOpen (initial.raw : Set Point) w then
        vertexHarmonic plan initial.raw 0 horizon w / compensator (schedule plan) 0 initial w
      else 0) = 1 := by
    intro w _
    have ho : OpenFlipWitness.IsOpen (initial.raw : Set Point) w :=
      ⟨by simp [initial], fun a ha _ _ _ _ => by simp [initial] at ha⟩
    have hc : compensator (schedule plan) 0 initial w = 1 := by
      simp [compensator, initial, schedule_shortSurvival_eq, shortWeight_initial]
    rw [ite_eq_left ho, show initial.raw = ∅ from rfl, vertexHarmonic_initial, hc, div_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
    one_div, inv_mul_eq_div]

/-- Exact terminal identity: `N_horizon = hittingWeight (schedule plan) horizon st ((schedule plan).rectangle horizon)`. -/
theorem p0Observable_terminal (plan : Plan) (horizon : ℕ) (st : State) :
    p0Observable plan horizon horizon st =
      hittingWeight (schedule plan) horizon st ((schedule plan).rectangle horizon) := by
  classical
  let sc := schedule plan
  have hgrid : sc.grid = plan.grid := schedule_grid_eq plan
  have hrect : sc.rectangle horizon = plan.rectangle horizon := schedule_rectangle_eq plan horizon
  have hside : sc.side = plan.side := schedule_side_eq plan
  unfold p0Observable hittingWeight eligible
  rw [Finset.mul_sum]
  have hfilter : candidates sc horizon st ∩ sc.rectangle horizon =
      (plan.grid ∩ plan.rectangle horizon).filter
        (fun w => OpenFlipWitness.IsOpen (st.raw : Set Point) w) := by
    ext w
    simp only [Finset.mem_inter, mem_candidates_iff, Finset.mem_filter, hgrid, hrect]
    tauto
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases ho : OpenFlipWitness.IsOpen (st.raw : Set Point) w
  · rw [ite_eq_left ho, ite_eq_left ho, vertexHarmonic_terminal plan st.raw horizon w ho, hside]
    ring
  · rw [ite_eq_right ho, ite_eq_right ho, mul_zero]

/-- Nonnegativity of `p0Observable` whenever `r ≤ horizon`, `cutoff0 ≤ n`, and `longSurvival > 0`. -/
theorem p0Observable_nonneg {n r horizon : ℕ} (hcut : cutoff0 ≤ n) (hrh : r ≤ horizon)
    (st : State) (hlong : ∀ w, 0 < st.longSurvival w) :
    0 ≤ p0Observable (certifiedPlan cutoff0 eta0 n) r horizon st := by
  unfold p0Observable
  refine mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (Finset.sum_nonneg fun w _ => ?_)
  split_ifs with ho
  · refine div_nonneg (certifiedHarmonicLower_pos.le.trans
      (certified_vertexHarmonic_bounds hcut hrh st w ho).1) ?_
    unfold compensator
    have hss : 0 ≤ (schedule (certifiedPlan cutoff0 eta0 n)).shortSurvival r w := by
      rw [schedule_shortSurvival_eq]
      exact (shortWeight_pos _ r w).le
    exact mul_nonneg hss (hlong w).le
  · exact le_rfl

/-- For `certifiedPlan cutoff0 eta0 n`, `N_0 = |rectangle horizon| / n`. -/
theorem p0Observable_certified_initial (n horizon : ℕ) :
    p0Observable (certifiedPlan cutoff0 eta0 n) 0 horizon initial =
      (((sc₀ n).rectangle horizon).card : ℝ) / (n : ℝ) := by
  rw [p0Observable_initial, Finset.inter_eq_right.mpr (certifiedPlan_rectangle_subset_grid n horizon),
    certifiedPlan_side_eq n]
  have hrect : (certifiedPlan cutoff0 eta0 n).rectangle horizon = (sc₀ n).rectangle horizon := by
    rw [← schedule_rectangle_eq, schedule_certifiedPlan_eq]
  rw [hrect]

end NibbleP0Observable
