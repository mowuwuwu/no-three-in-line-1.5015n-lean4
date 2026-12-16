import NibbleG3shortClosure
import NibbleP1DirectionSplit
import NibbleRound0Codegree

/-! Unconditional closure of `Comp.g3short` via bit-exposure Freedman concentration:
1. **Part 1 (`DriftAndGronwall`)**: On `GoodPrefix (sc₀ n) (P n) t`, combine
   `NibbleG3shortClosure.shortLineObservable_step_drift_le` with
   `shortSampleMass_abs_sub_le_of_P` and `g3ShortGronwallConst` to absorb the
   accumulated conditional drift into `(1 / 2) * g3ShortErrCoeff n m * M_ref`.
2. **Part 2 (`BitExposureMartingale`)**: Build the predictable bit-exposure martingale
   `(active, score)` for `shortLineObservable`, prove jump `M n = O(n^(-19/5 * eta0))`
   and predictable variation `V n = O((log n)^2 * n^(-19/5 * eta0))`, and obtain the
   per-line first-failure tail via `NibbleFreedmanFirstFailure`.
3. **Part 3 (`UnionAndRoundSum`)**: Union over `(v, d) ∈ grid n ×ˢ shortDirections cutoff0`
   and sum over `t < R₀ n` to deliver `bG3short`, `g3short_componentMass_sum_le`, and
   `bG3short_tendsto_zero`. -/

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
open NibbleCertifiedActiveCountClosure NibbleG3shortClosure
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleG3shortFreedman

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections

theorem certifiedPlan_cutoff (n : ℕ) : (certifiedPlan cutoff0 eta0 n).cutoff = cutoff0 := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedPlan st c η m).cutoff = c := fun _ _ _ _ => rfl
  rw [certifiedPlan]
  exact h _ cutoff0 eta0 n

theorem schedule_certifiedPlan_eq (n : ℕ) :
    schedule (certifiedPlan cutoff0 eta0 n) = sc₀ n := by
  unfold sc₀ certifiedPlan certifiedSchedule
  have hrect : ∀ (sts : List NibbleRectanglePlan.RectangleStage) (c : ℕ) (η : ℝ) (m : ℕ),
      NibbleRectanglePlan.rectangleSchedule sts c η m =
        schedule (subdividedPlan (sts.map (NibbleRectanglePlan.latticeStage m)) c η m) :=
    fun _ _ _ _ => rfl
  exact (hrect (stages fullLeaves) cutoff0 eta0 n).symm

theorem certifiedPlan_grid_eq (n : ℕ) :
    (certifiedPlan cutoff0 eta0 n).grid = RawNibbleTarget.grid n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedPlan st c η m).grid = RawNibbleTarget.grid m := fun _ _ _ _ => rfl
  rw [certifiedPlan]
  exact h _ cutoff0 eta0 n

theorem certifiedPlan_side_eq (n : ℕ) :
    (certifiedPlan cutoff0 eta0 n).side = n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedPlan st c η m).side = m := fun _ _ _ _ => rfl
  rw [certifiedPlan]
  exact h _ cutoff0 eta0 n

theorem sc₀_grid_eq (n : ℕ) : (sc₀ n).grid = RawNibbleTarget.grid n := by
  have h : ∀ (p : Plan), (schedule p).grid = p.grid := fun _ => rfl
  rw [← schedule_certifiedPlan_eq n, h, certifiedPlan_grid_eq n]

theorem sc₀_side_eq (n : ℕ) : (sc₀ n).side = n := by
  have h : ∀ (p : Plan), (schedule p).side = p.side := fun _ => rfl
  rw [← schedule_certifiedPlan_eq n, h, certifiedPlan_side_eq n]

theorem certifiedPlan_increment_eq (n t : ℕ) :
    (certifiedPlan cutoff0 eta0 n).increment t = (sc₀ n).increment t := by
  have h : ∀ (p : Plan), p.increment t = (schedule p).increment t := fun _ => rfl
  rw [h, schedule_certifiedPlan_eq n]

theorem certifiedPlan_rectangle_eq (n t : ℕ) :
    (certifiedPlan cutoff0 eta0 n).rectangle t = (sc₀ n).rectangle t := by
  have h : ∀ (p : Plan), p.rectangle t = (schedule p).rectangle t := fun _ => rfl
  rw [h, schedule_certifiedPlan_eq n]

theorem UShort_nonneg : 0 ≤ UShort := by
  unfold UShort
  exact mul_nonneg (by norm_num)
    (Real.log_nonneg ((le_div_iff₀ cShortGap_pos).mpr (by simpa using cShortGap_le_one)))

theorem certified_increment_nonneg (n t : ℕ) :
    0 ≤ (certifiedPlan cutoff0 eta0 n).increment t := by
  rw [certifiedPlan_increment_eq]
  unfold sc₀ certifiedSchedule NibbleRectanglePlan.rectangleSchedule
  exact subdividedSchedule_increment_nonneg _ cutoff0 eta0
    (NibbleRectanglePlan.latticeStages_density_nonneg _ n (stages_density_nonneg fullLeaves)) n t

theorem schedule_shortSurvival_eq (p : Plan) (t : ℕ) (v : Point) :
    (schedule p).shortSurvival t v = shortWeight p t v := rfl

theorem schedule_shortSurvival_nonneg (p : Plan) (t : ℕ) (v : Point) :
    0 ≤ (schedule p).shortSurvival t v :=
  (shortWeight_pos p t v).le

theorem load_mono (plan : Plan) (v d : Point)
    (hinc : ∀ t, 0 ≤ plan.increment t) {r horizon : ℕ} (hr : r ≤ horizon) :
    load plan v d r ≤ load plan v d horizon := by
  unfold load
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) fun j _ _ =>
    div_nonneg (mul_nonneg (hinc j) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem certifiedPlan_load_le_gap {n t : ℕ} (hn : cutoff0 ≤ n) (v d : Point)
    (hd : d ∈ shortDirections cutoff0) :
    load (certifiedPlan cutoff0 eta0 n) v d t ≤ 2 - 2 * cShortGap :=
  certifiedPlan_load_le_gap_at (by norm_num [cutoff0]) hn v d hd

attribute [local irreducible] certifiedPlan certifiedStages schedule

/-! ### Part 1: Accumulated Conditional Drift and Gronwall Absorption -/

section DriftAndGronwall

/-- Discrete Gronwall telescoping sum: `∑_{q < m} C * a_q * exp(C * ∑_{j < q} a_j) ≤ exp(C * ∑_{j < m} a_j) - 1`. -/
theorem gronwall_exp_sum_le {C : ℝ} (hC : 0 ≤ C) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (m : ℕ) :
    ∑ q ∈ Finset.range m, C * a q * Real.exp (C * ∑ j ∈ Finset.range q, a j) ≤
      Real.exp (C * ∑ j ∈ Finset.range m, a j) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep : C * a m * Real.exp (C * ∑ j ∈ Finset.range m, a j) ≤
        Real.exp (C * (∑ j ∈ Finset.range m, a j + a m)) -
          Real.exp (C * ∑ j ∈ Finset.range m, a j) := by
      have hexp : 1 + C * a m ≤ Real.exp (C * a m) := by
        simpa [add_comm] using Real.add_one_le_exp (C * a m)
      have hmul : C * a m * Real.exp (C * ∑ j ∈ Finset.range m, a j) ≤
          (Real.exp (C * a m) - 1) * Real.exp (C * ∑ j ∈ Finset.range m, a j) :=
        mul_le_mul_of_nonneg_right (by linarith only [hexp]) (Real.exp_nonneg _)
      have hprod : (Real.exp (C * a m) - 1) * Real.exp (C * ∑ j ∈ Finset.range m, a j) =
          Real.exp (C * (∑ j ∈ Finset.range m, a j + a m)) -
            Real.exp (C * ∑ j ∈ Finset.range m, a j) := by
        rw [sub_mul, one_mul, ← Real.exp_add]
        congr 2
        ring
      exact hmul.trans_eq hprod
    linarith only [ih, hstep]

theorem g3ShortGronwallConst_nonneg : 0 ≤ g3ShortGronwallConst :=
  NibbleG3shortClosure.g3ShortGronwallConst_nonneg

theorem g3ShortErrCoeff_ge_rpow {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) ≤ g3ShortErrCoeff n r := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range r, (certifiedPlan cutoff0 eta0 n).increment j :=
    Finset.sum_nonneg fun j _ => certified_increment_nonneg n j
  have hexp_ge : 1 ≤ Real.exp (g3ShortGronwallConst *
      ∑ j ∈ Finset.range r, (certifiedPlan cutoff0 eta0 n).increment j) :=
    Real.one_le_exp (mul_nonneg g3ShortGronwallConst_nonneg hsum_nn)
  unfold g3ShortErrCoeff
  exact le_min (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
    (le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg n) _) hexp_ge)

/-- Eventually, for all `r`, `g3ShortErrCoeff n r` is unclipped (strictly below `1`). -/
theorem eventually_g3ShortErrCoeff_eq :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      g3ShortErrCoeff n r =
        (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) *
          Real.exp (g3ShortGronwallConst *
            ∑ j ∈ Finset.range r, (certifiedPlan cutoff0 eta0 n).increment j) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) *
      Real.exp (g3ShortGronwallConst * B0)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0)) atTop (𝓝 0) := by
      have h := tendsto_natCast_rpow_neg_atTop (show 0 < (3 : ℝ) / 20 * eta0 by norm_num [eta0])
      simpa only [show -((3 : ℝ) / 20 * eta0) = -(3 : ℝ) / 20 * eta0 by ring] using h
    simpa only [zero_mul] using h1.mul_const (Real.exp (g3ShortGronwallConst * B0))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually_le_const (show (0 : ℝ) < 1 by norm_num)]
    with n hn1 hle1 r
  have hsum : ∑ j ∈ Finset.range r, (certifiedPlan cutoff0 eta0 n).increment j ≤ B0 := by
    simpa only [certifiedPlan_increment_eq] using certifiedSchedule_prefix_increment_le_B0 n r hn1
  have hexp : Real.exp (g3ShortGronwallConst *
      ∑ j ∈ Finset.range r, (certifiedPlan cutoff0 eta0 n).increment j) ≤
      Real.exp (g3ShortGronwallConst * B0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum g3ShortGronwallConst_nonneg)
  have hprod : (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) *
      Real.exp (g3ShortGronwallConst *
        ∑ j ∈ Finset.range r, (certifiedPlan cutoff0 eta0 n).increment j) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hle1
  unfold g3ShortErrCoeff
  exact min_eq_right hprod

theorem shortDirection_data {A : ℕ} {d : Point} (hd : d ∈ shortDirections A) :
    directionSize d ≤ A ∧ Int.gcd d.1 d.2 = 1 ∧ 0 < directionSize d ∧ d ≠ (0, 0) := by
  obtain ⟨hsize, hprim, hor⟩ := mem_shortDirections_iff.mp hd
  have hne : d ≠ (0, 0) := by
    intro h0
    rw [h0] at hprim
    simp at hprim
  have hpos : 0 < directionSize d := by
    unfold directionSize
    rcases hor with h1 | h2
    · exact lt_max_of_lt_left (Int.natAbs_pos.mpr (ne_of_gt h1))
    · rw [h2]; decide
  exact ⟨hsize, hprim, hpos, hne⟩

theorem lineVertices_rect_card_div_le_two {n : ℕ} (hn1 : 1 ≤ n) (hcut : cutoff0 ≤ n)
    (rect : Finset Point) (w d : Point) (hd : d ∈ shortDirections cutoff0) :
    ((lineVertices (RawNibbleTarget.grid n ∩ rect) w d).card : ℝ) / (n : ℝ) ≤ 2 := by
  obtain ⟨hsize, hprim, hpos, _⟩ := shortDirection_data hd
  have hsub : lineVertices (RawNibbleTarget.grid n ∩ rect) w d ⊆
      lineVertices (RawNibbleTarget.grid n) w d := by
    intro x hx
    obtain ⟨hxI, hxD⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hxI).1, hxD⟩
  have hcard : ((lineVertices (RawNibbleTarget.grid n) w d).card : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 := PrimitiveLineHitting.line_grid_card_mul_step_lt w d n
      (lineVertices (RawNibbleTarget.grid n) w d) hprim
      (by simpa [PrimitiveLineHarmonic.step, directionSize] using hpos)
      (fun p hp => (RawNibbleTarget.mem_grid_iff n p).mp (Finset.mem_filter.mp hp).1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    have h1N : (lineVertices (RawNibbleTarget.grid n) w d).card * directionSize d <
        n + directionSize d := by
      have h1' : ((lineVertices (RawNibbleTarget.grid n) w d).card : ℤ) * (directionSize d : ℤ) <
          (n : ℤ) + (directionSize d : ℤ) := by
        simpa [PrimitiveLineHarmonic.step, directionSize] using h1
      omega
    have hle : (lineVertices (RawNibbleTarget.grid n) w d).card ≤
        (lineVertices (RawNibbleTarget.grid n) w d).card * directionSize d :=
      Nat.le_mul_of_pos_right _ hpos
    have h2 : (lineVertices (RawNibbleTarget.grid n) w d).card < n + directionSize d :=
      lt_of_le_of_lt hle h1N
    have h3 : (lineVertices (RawNibbleTarget.grid n) w d).card ≤ 2 * n := by omega
    exact_mod_cast h3
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_le_iff₀ hn_pos]
  exact (show ((lineVertices (RawNibbleTarget.grid n ∩ rect) w d).card : ℝ) ≤
      (lineVertices (RawNibbleTarget.grid n) w d).card by
    exact_mod_cast Finset.card_le_card hsub).trans hcard

theorem shortLineObservable_nonneg {n : ℕ} (hcut : cutoff0 ≤ n) (r horizon : ℕ)
    (st : State) (v d : Point) (hr : r ≤ horizon)
    (hlong : ∀ w, 0 ≤ st.longSurvival w) :
    0 ≤ shortLineObservable (certifiedPlan cutoff0 eta0 n) r horizon st v d := by
  let plan := certifiedPlan cutoff0 eta0 n
  unfold shortLineObservable
  have hpref : 0 ≤ Bench.Tier1ODE.psi (clock (load plan v d r)) / (plan.side : ℝ) :=
    div_nonneg (psi_pos (clock_nonneg _)).le (Nat.cast_nonneg _)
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

/-- At `r = 0` (`st = initial`), `shortSampleMass` differs from `shortLoadStep / psi 0`
by at most `sampling z ≤ plan.increment 0 * g3ShortErrCoeff n 0 * max _ (g3Floor n)`. -/
private theorem shortSampleMass_abs_sub_le_initial {n : ℕ} (hn : cutoff0 ≤ n)
    {z d : Point} (hd : d ∈ shortDirections cutoff0)
    (hcap : ∀ w : (sc₀ n).grid, sampling (sc₀ n) 0 initial w.val ≤ 1 / 2) :
    let plan := certifiedPlan cutoff0 eta0 n
    |shortSampleMass plan 0 initial z d -
        shortLoadStep plan 0 z d / Bench.Tier1ODE.psi (clock (load plan z d 0))| ≤
      (Real.exp UShort + 1) * plan.increment 0 * g3ShortErrCoeff n 0 *
        max (((lineVertices (plan.grid ∩ plan.rectangle 0) z d).card : ℝ) / plan.side)
          (g3Floor n) := by
  intro plan
  have hn1 : 1 ≤ n := (by norm_num [cutoff0] : 1 ≤ cutoff0).trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hinc_nn : 0 ≤ plan.increment 0 := certified_increment_nonneg n 0
  have hpsi0 : Bench.Tier1ODE.psi (clock (load plan z d 0)) = 1 := by
    simp [load, clock_zero, Bench.Tier1ODE.psi]
  have hhit0 : hittingWeight (sc₀ n) 0 initial (lineVertices plan.grid z d) =
      ((lineVertices (plan.grid ∩ plan.rectangle 0) z d).card : ℝ) / plan.side := by
    unfold hittingWeight eligible
    have helig : candidates (sc₀ n) 0 initial ∩ lineVertices plan.grid z d =
        lineVertices (plan.grid ∩ plan.rectangle 0) z d := by
      ext w
      dsimp only [plan]
      simp only [Finset.mem_inter, mem_candidates_iff, lineVertices, Finset.mem_filter,
        sc₀_grid_eq, certifiedPlan_grid_eq, certifiedPlan_rectangle_eq]
      have hopen : OpenFlipWitness.IsOpen (initial.raw : Set Point) w := by
        refine ⟨by simp [initial], fun a ha _ _ _ _ => by simp [initial] at ha⟩
      tauto
    rw [helig]
    have hcomp : ∀ w ∈ lineVertices (plan.grid ∩ plan.rectangle 0) z d,
        1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial w) = 1 / (plan.side : ℝ) := by
      intro w _
      have hc : compensator (sc₀ n) 0 initial w = 1 := by
        rw [← schedule_certifiedPlan_eq n]
        simp [compensator, initial, schedule, shortWeight_initial]
      rw [hc, mul_one, sc₀_side_eq, certifiedPlan_side_eq]
    rw [Finset.sum_congr rfl hcomp, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hmass : shortSampleMass plan 0 initial z d =
      plan.increment 0 * hittingWeight (sc₀ n) 0 initial (lineVertices plan.grid z d) -
        (if z ∈ candidates (sc₀ n) 0 initial then sampling (sc₀ n) 0 initial z else 0) :=
    shortSampleMass_eq_increment_mul_hittingWeight_sub hn1 initial z d hcap
  rw [hmass, hhit0, hpsi0, div_one]
  have heq : plan.increment 0 *
      (((lineVertices (plan.grid ∩ plan.rectangle 0) z d).card : ℝ) / plan.side) =
      shortLoadStep plan 0 z d := by
    unfold shortLoadStep; ring
  rw [heq, sub_sub_cancel_left, abs_neg]
  have hsamp_le : (if z ∈ candidates (sc₀ n) 0 initial then sampling (sc₀ n) 0 initial z else 0) ≤
      plan.increment 0 * g3ShortErrCoeff n 0 * g3Floor n := by
    split_ifs with hzC
    · have hcomp : compensator (sc₀ n) 0 initial z = 1 := by
        rw [← schedule_certifiedPlan_eq n]
        simp [compensator, initial, schedule, shortWeight_initial]
      have hsamp : sampling (sc₀ n) 0 initial z ≤ plan.increment 0 / (n : ℝ) := by
        unfold sampling
        rw [ite_eq_left hzC, hcomp, mul_one, sc₀_side_eq, ← certifiedPlan_increment_eq]
        exact min_le_right _ _
      have hinv : (n : ℝ)⁻¹ ≤ g3ShortErrCoeff n 0 * g3Floor n := by
        have h1 : (n : ℝ)⁻¹ = (n : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (n : ℝ)).symm
        have h2 : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-(2 : ℝ) / 5 * eta0) :=
          Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
        have h3 : (n : ℝ) ^ (-(2 : ℝ) / 5 * eta0) =
            (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * g3Floor n := by
          unfold g3Floor
          rw [← Real.rpow_add (zero_lt_one.trans_le hnR)]
          ring_nf
        exact (h1.trans_le h2).trans (h3.le.trans
          (mul_le_mul_of_nonneg_right (g3ShortErrCoeff_ge_rpow hn1 0) (g3Floor_nonneg n)))
      calc
        sampling (sc₀ n) 0 initial z ≤ plan.increment 0 * (n : ℝ)⁻¹ := by
          simpa only [div_eq_mul_inv] using hsamp
        _ ≤ plan.increment 0 * (g3ShortErrCoeff n 0 * g3Floor n) :=
          mul_le_mul_of_nonneg_left hinv hinc_nn
        _ = _ := by ring
    · exact mul_nonneg (mul_nonneg hinc_nn (g3ShortErrCoeff_nonneg n 0)) (g3Floor_nonneg n)
  have hsamp_nn : 0 ≤ if z ∈ candidates (sc₀ n) 0 initial then sampling (sc₀ n) 0 initial z else 0 := by
    split_ifs
    · exact sampling_nonneg _ _ _ _ (by rw [← certifiedPlan_increment_eq]; exact hinc_nn)
        (by rw [← schedule_certifiedPlan_eq n]; exact schedule_shortSurvival_nonneg _ _ _)
        (by simp [initial])
    · exact le_rfl
  rw [abs_of_nonneg hsamp_nn]
  have hge1 : 1 ≤ Real.exp UShort + 1 := by linarith [Real.exp_nonneg UShort]
  calc
    (if z ∈ candidates (sc₀ n) 0 initial then sampling (sc₀ n) 0 initial z else 0)
      ≤ 1 * (plan.increment 0 * g3ShortErrCoeff n 0 * g3Floor n) := by
          simpa only [one_mul] using hsamp_le
    _ ≤ (Real.exp UShort + 1) * (plan.increment 0 * g3ShortErrCoeff n 0 * g3Floor n) :=
          mul_le_mul_of_nonneg_right hge1
            (mul_nonneg (mul_nonneg hinc_nn (g3ShortErrCoeff_nonneg n 0)) (g3Floor_nonneg n))
    _ ≤ (Real.exp UShort + 1) * plan.increment 0 * g3ShortErrCoeff n 0 *
          max (((lineVertices (plan.grid ∩ plan.rectangle 0) z d).card : ℝ) / plan.side)
            (g3Floor n) := by
          rw [mul_assoc, mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith [Real.exp_nonneg UShort])
          refine mul_le_mul_of_nonneg_left ?_ hinc_nn
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (g3ShortErrCoeff_nonneg n 0)

/-- Bridge `offDiagPairMass` at the current rectangle to `candidateCodegreeWeight`. -/
private theorem offDiagPairMass_eq_candidateCodegreeWeight (sc : Schedule) (t : ℕ) (s : State)
    (w : Point) :
    offDiagPairMass sc t s w (sc.rectangle t) = candidateCodegreeWeight sc t s w := by
  classical
  unfold offDiagPairMass candidateCodegreeWeight event3Weight
  rw [openInRectangle_current]
  rw [Finset.univ_eq_attach, Finset.sum_attach sc.grid (fun z =>
    (1 / ((sc.side : ℝ) * compensator sc t s z)) *
      (if z ∈ candidates sc t s ∧ z ≠ w then
        ∑ u ∈ (candidates sc t s).filter (fun u => u ≠ w ∧ u ≠ z ∧ det w z u = 0),
          1 / ((sc.side : ℝ) * compensator sc t s u)
      else 0))]
  have hite : (∑ z ∈ sc.grid,
      (1 / ((sc.side : ℝ) * compensator sc t s z)) *
        (if z ∈ candidates sc t s ∧ z ≠ w then
          ∑ u ∈ (candidates sc t s).filter (fun u => u ≠ w ∧ u ≠ z ∧ det w z u = 0),
            1 / ((sc.side : ℝ) * compensator sc t s u)
        else 0)) =
      ∑ z ∈ sc.grid.filter (fun z => z ∈ candidates sc t s ∧ z ≠ w),
        (1 / ((sc.side : ℝ) * compensator sc t s z)) *
          ∑ u ∈ (candidates sc t s).filter (fun u => u ≠ w ∧ u ≠ z ∧ det w z u = 0),
            1 / ((sc.side : ℝ) * compensator sc t s u) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  rw [hite]
  have hfilt : sc.grid.filter (fun z => z ∈ candidates sc t s ∧ z ≠ w) =
      (candidates sc t s).filter (fun z1 => w ≠ z1) := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, hC, hne⟩; exact ⟨hC, hne.symm⟩
    · rintro ⟨hC, hne⟩; exact ⟨((mem_candidates_iff sc t s z).mp hC).1, hC, hne.symm⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [Finset.mem_filter]
  tauto

/-! #### Sampling cap, positive `longSurvival`, and active-vertex `D`/`Q` bounds -/

theorem aStar0_le_side {n : ℕ} (hn : 1 ≤ n) : aStar0 n ≤ n := by
  unfold aStar0
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le hnR (by norm_num [eta0]))

theorem aStar0_le_two_rpow {n : ℕ} (hn : 1 ≤ n) :
    (aStar0 n : ℝ) ≤ 2 * (n : ℝ) ^ (eta0 / 4) := by
  unfold aStar0
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hge1 : 1 ≤ (n : ℝ) ^ (eta0 / 4) := Real.one_le_rpow hnR (by norm_num [eta0])
  have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (eta0 / 4) by linarith)
  linarith

theorem lineVertices_rect_card_div_le_dir {n : ℕ} (hn1 : 1 ≤ n)
    (rect : Finset Point) (w d : Point) (hprim : Int.gcd d.1 d.2 = 1)
    (hpos : 0 < directionSize d) (hle : directionSize d ≤ n) :
    ((lineVertices (RawNibbleTarget.grid n ∩ rect) w d).card : ℝ) / (n : ℝ) ≤
      2 / (directionSize d : ℝ) := by
  have hsub : lineVertices (RawNibbleTarget.grid n ∩ rect) w d ⊆
      lineVertices (RawNibbleTarget.grid n) w d := by
    intro x hx
    obtain ⟨hxI, hxD⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hxI).1, hxD⟩
  have h1 := PrimitiveLineHitting.line_grid_card_mul_step_lt w d n
    (lineVertices (RawNibbleTarget.grid n) w d) hprim
    (by simpa [PrimitiveLineHarmonic.step, directionSize] using hpos)
    (fun p hp => (RawNibbleTarget.mem_grid_iff n p).mp (Finset.mem_filter.mp hp).1)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have hcard_mul : (lineVertices (RawNibbleTarget.grid n) w d).card * directionSize d < 2 * n := by
    have h1' : ((lineVertices (RawNibbleTarget.grid n) w d).card : ℤ) * (directionSize d : ℤ) <
        (n : ℤ) + (directionSize d : ℤ) := by
      simpa [PrimitiveLineHarmonic.step, directionSize] using h1
    omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have ha_pos : (0 : ℝ) < directionSize d := by exact_mod_cast hpos
  rw [div_le_div_iff₀ hn_pos ha_pos]
  have hle_cast : ((lineVertices (RawNibbleTarget.grid n ∩ rect) w d).card : ℝ) *
      (directionSize d : ℝ) ≤
      ((lineVertices (RawNibbleTarget.grid n) w d).card : ℝ) * (directionSize d : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) ha_pos.le
  exact hle_cast.trans (by exact_mod_cast hcard_mul.le)

theorem sampling_le_of_P_or_zero :
    ∀ᶠ n : ℕ in atTop, ∀ r st,
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      (∀ z, sampling (sc₀ n) r st z ≤
        (certifiedPlan cutoff0 eta0 n).increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)) ∧
      (∀ z, sampling (sc₀ n) r st z ≤ 1 / 2) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(41 : ℝ) / 10 * eta0)) atTop (𝓝 0) := by
    have h := tendsto_natCast_rpow_neg_atTop (show 0 < (41 : ℝ) / 10 * eta0 by norm_num [eta0])
    simpa only [show -((41 : ℝ) / 10 * eta0) = -(41 : ℝ) / 10 * eta0 by ring] using h
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hlim.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn1 hhalf
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  intro r st hst
  have hinc_nn : 0 ≤ (certifiedPlan cutoff0 eta0 n).increment r := certified_increment_nonneg n r
  have hinc_le : (certifiedPlan cutoff0 eta0 n).increment r ≤ (n : ℝ) ^ (-eta0 / 5) := by
    rw [certifiedPlan_increment_eq]
    exact certifiedSchedule_increment_le cutoff0 eta0 n r hn1
  have h1 : ∀ z, sampling (sc₀ n) r st z ≤
      (certifiedPlan cutoff0 eta0 n).increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) := by
    intro z
    by_cases hzC : z ∈ candidates (sc₀ n) r st
    · have hcomp_lo : (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator (sc₀ n) r st z := by
        rcases hst with ⟨rfl, rfl⟩ | hP
        · have hc : compensator (sc₀ n) 0 initial z = 1 := by
            rw [← schedule_certifiedPlan_eq n]
            simp [compensator, initial, schedule, shortWeight_initial]
          rw [hc]
          exact Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
        · exact compensator_lower_of_P hP z hzC
      have hcomp_pos : 0 < compensator (sc₀ n) r st z :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hcomp_lo
      have hden_lo : (n : ℝ) ^ ((39 : ℝ) / 10 * eta0) ≤
          ((sc₀ n).side : ℝ) * compensator (sc₀ n) r st z := by
        rw [sc₀_side_eq]
        calc
          (n : ℝ) ^ ((39 : ℝ) / 10 * eta0)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) := by
                rw [← Real.rpow_add hn_pos]; congr 1; norm_num [eta0]
          _ = (n : ℝ) * (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) := by rw [Real.rpow_one]
          _ ≤ (n : ℝ) * compensator (sc₀ n) r st z :=
                mul_le_mul_of_nonneg_left hcomp_lo hn_pos.le
      have hinv : (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st z)⁻¹ ≤
          (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) := by
        have hpos_pow : 0 < (n : ℝ) ^ ((39 : ℝ) / 10 * eta0) := Real.rpow_pos_of_pos hn_pos _
        calc
          (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st z)⁻¹
            ≤ ((n : ℝ) ^ ((39 : ℝ) / 10 * eta0))⁻¹ :=
                inv_anti₀ hpos_pow hden_lo
          _ = (n : ℝ) ^ (-((39 : ℝ) / 10 * eta0)) := (Real.rpow_neg hn_pos.le _).symm
          _ = (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) := by congr 1; ring
      unfold sampling
      rw [ite_eq_left hzC, ← certifiedPlan_increment_eq]
      exact (min_le_right _ _).trans (by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv hinc_nn)
    · unfold sampling
      rw [ite_eq_right hzC]
      exact mul_nonneg hinc_nn (Real.rpow_nonneg hn_pos.le _)
  refine ⟨h1, fun z => (h1 z).trans ?_⟩
  calc
    (certifiedPlan cutoff0 eta0 n).increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)
      ≤ (n : ℝ) ^ (-eta0 / 5) * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) :=
          mul_le_mul_of_nonneg_right hinc_le (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-(41 : ℝ) / 10 * eta0) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
    _ ≤ 1 / 2 := hhalf

theorem longSurvival_pos_of_goodPrefix :
    ∀ᶠ n : ℕ in atTop, ∀ r st,
      Reachable (sc₀ n) r 0 initial st →
      GoodPrefix (sc₀ n) (P n) r st →
      ∀ w, 0 < st.longSurvival w := by
  filter_upwards [sampling_le_of_P_or_zero] with n hsamp
  intro r st hreach hgood w
  have hdec : run (sc₀ n) (decode st) r = st :=
    reachable_replay (sc₀ n) r st hreach
  rw [← hdec]
  apply RawNibbleOverlap.longSurvival_pos_on_uncapped_path
  intro j hj z _
  have hst_j : (j = 0 ∧ run (sc₀ n) (decode st) j = initial) ∨
      P n j (run (sc₀ n) (decode st) j) := by
    cases j with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ q => exact Or.inr (hgood q (by omega))
  exact ((hsamp j _ hst_j).2 z).trans_lt (by norm_num)

private theorem discreteLongPairWeight_le_16 {n : ℕ} (hn1 : 1 ≤ n) (haStar : aStar0 n ≤ n)
    (w : Point) (i j : ℕ) :
    discreteLongPairWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) w i j ≤
      16 * (1 + Real.log (n : ℝ)) := by
  let plan := certifiedPlan cutoff0 eta0 n
  have hside : plan.side = n := certifiedPlan_side_eq n
  have hgrid : plan.grid = RawNibbleTarget.grid n := certifiedPlan_grid_eq n
  unfold discreteLongPairWeight
  rw [hside]
  have hterm : ∀ d ∈ (shortDirections n).filter (fun d => aStar0 n < directionSize d),
      ((roundLinePairs plan w d i j).card : ℝ) / (n : ℝ) ^ 2 ≤
        4 / (directionSize d : ℝ) ^ 2 := by
    intro d hd
    obtain ⟨hd_le, hd_prim, hd_pos, _⟩ := shortDirection_data (Finset.mem_filter.mp hd).1
    have hprod : ((roundLinePairs plan w d i j).card : ℝ) ≤
        ((lineVertices (plan.grid ∩ plan.rectangle i) w d).card : ℝ) *
          ((lineVertices (plan.grid ∩ plan.rectangle j) w d).card : ℝ) := by
      exact_mod_cast roundLinePairs_le_product plan w d i j
    have hdi := lineVertices_rect_card_div_le_dir hn1 (plan.rectangle i) w d hd_prim hd_pos hd_le
    have hdj := lineVertices_rect_card_div_le_dir hn1 (plan.rectangle j) w d hd_prim hd_pos hd_le
    rw [← hgrid] at hdi hdj
    calc
      ((roundLinePairs plan w d i j).card : ℝ) / (n : ℝ) ^ 2
        ≤ (((lineVertices (plan.grid ∩ plan.rectangle i) w d).card : ℝ) / (n : ℝ)) *
            (((lineVertices (plan.grid ∩ plan.rectangle j) w d).card : ℝ) / (n : ℝ)) := by
            rw [div_mul_div_comm, ← sq]
            exact div_le_div_of_nonneg_right hprod (by positivity)
      _ ≤ (2 / (directionSize d : ℝ)) * (2 / (directionSize d : ℝ)) :=
            mul_le_mul hdi hdj (by positivity) (by positivity)
      _ = 4 / (directionSize d : ℝ) ^ 2 := by ring
  have hsum_le : (∑ d ∈ (shortDirections n).filter (fun d => aStar0 n < directionSize d),
      ((roundLinePairs plan w d i j).card : ℝ) / (n : ℝ) ^ 2) ≤
      ∑ d ∈ (shortDirections n).filter (fun d => aStar0 n < directionSize d),
        4 / (directionSize d : ℝ) ^ 2 := Finset.sum_le_sum hterm
  refine hsum_le.trans ?_
  have hshell := med_shell_sum_le n (aStar0 n) (fun a => 4 / (a : ℝ) ^ 2) (fun _ _ => by positivity)
  refine hshell.trans ?_
  have hsimp : (∑ a ∈ Finset.Ioc (aStar0 n) n, 4 * (a : ℝ) * (4 / (a : ℝ) ^ 2)) =
      16 * ∑ a ∈ Finset.Ioc (aStar0 n) n, (1 / (a : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha0 : (0 : ℝ) < a := by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp ha).1
    field_simp [ha0.ne']
    ring
  rw [hsimp]
  have hsub : Finset.Ioc (aStar0 n) n ⊆ Finset.Icc 1 n := by
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp ha
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hharm : (∑ a ∈ Finset.Ioc (aStar0 n) n, (1 / (a : ℝ))) ≤ 1 + Real.log (n : ℝ) := by
    have h1 : (∑ a ∈ Finset.Ioc (aStar0 n) n, (1 / (a : ℝ))) ≤
        ∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by positivity)
    have hIcc : (∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ))) = (_root_.harmonic n : ℝ) := by
      rw [_root_.harmonic, Rat.cast_sum]
      refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
      · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_Icc] at ha₁ ha₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha; rw [Finset.mem_Icc] at ha
        have hsub' : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast Nat.sub_add_cancel ha.1
        simp [hsub']
    exact h1.trans (hIcc.le.trans (harmonic_le_one_add_log n))
  exact mul_le_mul_of_nonneg_left hharm (by norm_num)

private theorem discreteLongNeighborhood_le_16 {n t : ℕ} (hn1 : 1 ≤ n) (haStar : aStar0 n ≤ n)
    (w : Point) :
    discreteLongNeighborhood (certifiedPlan cutoff0 eta0 n) (aStar0 n) w t ≤
      16 * B0 * (1 + Real.log (n : ℝ)) := by
  have hgen : ∀ k, discreteLongNeighborhoodAt (certifiedPlan cutoff0 eta0 n) (aStar0 n) w k t ≤
      (∑ j ∈ Finset.range k, (certifiedPlan cutoff0 eta0 n).increment j) *
        (16 * (1 + Real.log (n : ℝ))) := by
    intro k
    induction k with
    | zero => simp [discreteLongNeighborhoodAt_zero]
    | succ k ih =>
      rw [discreteLongNeighborhoodAt_succ, Finset.sum_range_succ, add_mul]
      exact add_le_add ih (mul_le_mul_of_nonneg_left
        (discreteLongPairWeight_le_16 hn1 haStar w k t) (certified_increment_nonneg n k))
  have hsum : ∑ j ∈ Finset.range t, (certifiedPlan cutoff0 eta0 n).increment j ≤ B0 := by
    simpa only [certifiedPlan_increment_eq] using certifiedSchedule_prefix_increment_le_B0 n t hn1
  have h1log : 0 ≤ 1 + Real.log (n : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn1); linarith
  exact (hgen t).trans (by
    calc
      (∑ j ∈ Finset.range t, (certifiedPlan cutoff0 eta0 n).increment j) *
          (16 * (1 + Real.log (n : ℝ)))
        ≤ B0 * (16 * (1 + Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = 16 * B0 * (1 + Real.log (n : ℝ)) := by ring)

/-- Active-vertex upper bound on `candidateActiveWeight` (without requiring `w ∈ rectangle r`),
yielding `longRatio ≥ 1 / 2` on all `w ∈ activeVertices n r`. -/
noncomputable def activeDegConst : ℝ :=
  ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) +
    2 * g3K * dmedCoef + 30 * B0 + 16 * B0 + 2

theorem activeDegConst_nonneg : 0 ≤ activeDegConst := by
  unfold activeDegConst
  have h1 := g3ShortK_nonneg
  have h2 := g3K_nonneg
  have h3 : 0 ≤ dmedCoef := by unfold dmedCoef; linarith [B0_nonneg]
  have h4 := B0_nonneg
  positivity

theorem candidateActiveWeight_le_of_active :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st →
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      ∀ w ∈ activeVertices n r,
        OpenFlipWitness.IsOpen (st.raw : Set Point) w →
        candidateActiveWeight (sc₀ n) r st w ≤ activeDegConst * (1 + Real.log (n : ℝ)) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0] with n hn3 hcut hsetup
  obtain ⟨_, _, _, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have haStar_n : aStar0 n ≤ n := aStar0_le_side hn1
  have hcut_n : cutoff0 ≤ n := hcut.trans haStar_n
  have hgrid := sc₀_grid_eq n
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  intro r _ st hreach hst w hw_act hw_open
  rcases hst with ⟨rfl, rfl⟩ | hP
  · unfold candidateActiveWeight
    have hempty : (candidates (sc₀ n) 0 initial).filter
        (fun z => z ≠ w ∧ (witnesses initial w z).card = 1) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hz
      have : (witnesses initial w z).card = 0 := by simp [witnesses, initial]
      omega
    rw [hempty, Finset.sum_empty]
    exact mul_nonneg activeDegConst_nonneg (by linarith)
  · have hwG : w ∈ RawNibbleTarget.grid n := activeVertices_subset_grid n r hw_act
    have hs_sub : st.raw ⊆ (sc₀ n).grid := reachable_raw_subset_grid (sc₀ n) r 0 initial st (by simp [initial]) hreach
    have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
    let f : Point → ℝ := fun z => 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st z)
    have hf_nn : ∀ z, 0 ≤ f z := fun z =>
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r z) (hlong z)))
    let A_all := (candidates (sc₀ n) r st).filter (fun z => z ≠ w ∧ (witnesses st w z).card = 1)
    let A_sm := A_all.filter (fun z => stepSize w z ≤ aStar0 n)
    let A_lg := A_all.filter (fun z => aStar0 n < stepSize w z)
    have hsplit : candidateActiveWeight (sc₀ n) r st w = (∑ z ∈ A_sm, f z) + (∑ z ∈ A_lg, f z) := by
      change (∑ z ∈ A_all, f z) = _
      rw [← Finset.sum_filter_add_sum_filter_not A_all (fun z => stepSize w z ≤ aStar0 n)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl; ext z; simp [A_lg, not_le]
    have h_lg : (∑ z ∈ A_lg, f z) ≤ 16 * B0 * (1 + Real.log (n : ℝ)) + 1 := by
      have hDlong := P_dlong hP w hw_act
      have hlong_eq : (∑ z ∈ A_lg, f z) = longNeighborhoodWeight (sc₀ n) r st (aStar0 n) w := by
        unfold longNeighborhoodWeight hittingWeight eligible activeLongNeighborhood
        rw [openInRectangle_current]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext z
        simp only [A_lg, A_all, Finset.mem_filter, Finset.mem_inter]
        tauto
      rw [hlong_eq]
      have herr : (n : ℝ) ^ (-(eta0 / 20)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num [eta0])
      linarith [hDlong, discreteLongNeighborhood_le_16 hn1 haStar_n w (t := r), herr]
    have hsm_sub : A_sm ⊆ (shortDirections (aStar0 n)).biUnion (fun d => dirSetAt n r st w d) := by
      intro z hz
      obtain ⟨hz_all, hstep⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzC, hzw, _⟩ := Finset.mem_filter.mp hz_all
      obtain ⟨d, hdMem, hdSize, hdDet⟩ := canonical_dir_of_pair w z hzw
      have hd_prim := (mem_shortDirections_iff.mp hdMem).2.1
      have hd_orient := (mem_shortDirections_iff.mp hdMem).2.2
      have hd_aStar : directionSize d ≤ aStar0 n := by
        rw [hdSize, directionSize_normalizedDirection_eq_stepSize]; exact hstep
      exact Finset.mem_biUnion.mpr ⟨d, mem_shortDirections_iff.mpr ⟨hd_aStar, hd_prim, hd_orient⟩,
        mem_dirSetAt.mpr ⟨hzC, hzw, hdDet⟩⟩
    let g : Point → ℝ := fun z => if (witnesses st w z).card = 1 then f z else 0
    have hg_nn : ∀ z, 0 ≤ g z := fun z => by by_cases h : (witnesses st w z).card = 1 <;> simp [g, h, hf_nn z]
    have hsm_le : (∑ z ∈ A_sm, f z) ≤
        (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => directionSize d ≤ cutoff0),
          ∑ z ∈ (dirSetAt n r st w d).filter (fun z => (witnesses st w z).card = 1), f z) +
        (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
          ∑ z ∈ (dirSetAt n r st w d).filter (fun z => (witnesses st w z).card = 1), f z) := by
      have hA : (∑ z ∈ A_sm, f z) = ∑ z ∈ A_sm, g z := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2
        dsimp only [g]; rw [ite_eq_left hc]
      have hb := (Finset.sum_le_sum_of_subset_of_nonneg hsm_sub fun z _ _ => hg_nn z).trans
        (sum_biUnion_le_of_nonneg _ _ g hg_nn)
      have hrew : (∑ d ∈ shortDirections (aStar0 n), ∑ z ∈ dirSetAt n r st w d, g z) =
          ∑ d ∈ shortDirections (aStar0 n),
            ∑ z ∈ (dirSetAt n r st w d).filter (fun z => (witnesses st w z).card = 1), f z :=
        Finset.sum_congr rfl fun d _ => by rw [Finset.sum_filter]
      have h1 := hA.le.trans (hb.trans hrew.le)
      rw [← Finset.sum_filter_add_sum_filter_not (shortDirections (aStar0 n))
        (fun d => directionSize d ≤ cutoff0)] at h1
      have hflt : (shortDirections (aStar0 n)).filter (fun d => ¬ directionSize d ≤ cutoff0) =
          (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d) := by
        ext d; simp [not_le]
      rwa [hflt] at h1
    have h_sh : (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => directionSize d ≤ cutoff0),
        ∑ z ∈ (dirSetAt n r st w d).filter (fun z => (witnesses st w z).card = 1), f z) ≤
        ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) := by
      let D_short := (shortDirections (aStar0 n)).filter (fun d => directionSize d ≤ cutoff0)
      have hDsub : D_short ⊆ shortDirections cutoff0 := by
        intro d hd
        obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
        obtain ⟨_, hprim, hor⟩ := mem_shortDirections_iff.mp hd1
        exact mem_shortDirections_iff.mpr ⟨hd2, hprim, hor⟩
      have hfl_le : g3ShortFloor n ≤ 2 * Real.exp UShort := by
        unfold g3ShortFloor g3Floor
        have hle1 : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num [eta0])
        nlinarith [Real.exp_pos UShort]
      have ht_sh : ∀ d ∈ D_short,
          (∑ z ∈ (dirSetAt n r st w d).filter (fun z => (witnesses st w z).card = 1), f z) ≤
            2 * g3ShortK + 2 * Real.exp UShort := by
        intro d hd
        have hd_cut := hDsub hd
        have hcard_le1 : (lineVertices (certifiedPlan cutoff0 eta0 n).grid w d ∩ st.raw).card ≤ 1 := by
          have hlt2 := open_lineSupport_card_lt_two (certifiedPlan cutoff0 eta0 n) st.raw r w hw_open d
            (by rwa [certifiedPlan_cutoff])
          have hsub_ls : lineVertices (certifiedPlan cutoff0 eta0 n).grid w d ∩ st.raw ⊆
              lineSupport st.raw w d := by
            intro x hx
            obtain ⟨hxL, hxR⟩ := Finset.mem_inter.mp hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hw_open.1 (h ▸ hxR), hxR⟩,
              (Finset.mem_filter.mp hxL).2⟩
          exact (Finset.card_le_card hsub_ls).trans (Nat.lt_succ_iff.mp hlt2)
        have hcap := hittingWeight_le_of_G3short hcut_n (P_g3short hP) hwG hd_cut hcard_le1
        have hblk : (∑ z ∈ (dirSetAt n r st w d).filter (fun z => (witnesses st w z).card = 1), f z) ≤
            g3ShortK * (((lineVertices (RawNibbleTarget.grid n ∩ (certifiedPlan cutoff0 eta0 n).rectangle r) w d).card : ℝ) / (n : ℝ)) +
              g3ShortFloor n := by
          have hb := block_weight_le_of_cap (hshort r) hlong (by rwa [hgrid, ← hplan_grid])
          rw [hplan_grid, hplan_side, mul_div_assoc] at hb
          exact hb
        have hdiv := lineVertices_rect_card_div_le_two hn1 hcut_n
          ((certifiedPlan cutoff0 eta0 n).rectangle r) w d hd_cut
        linarith [hblk, mul_le_mul_of_nonneg_left hdiv g3ShortK_nonneg, hfl_le]
      calc
        _ ≤ ∑ _d ∈ D_short, (2 * g3ShortK + 2 * Real.exp UShort) := Finset.sum_le_sum ht_sh
        _ = (D_short.card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hDsub)
            (add_nonneg (mul_nonneg zero_le_two g3ShortK_nonneg) (mul_nonneg zero_le_two (Real.exp_nonneg _)))
    have h_md : (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        ∑ z ∈ (dirSetAt n r st w d).filter (fun z => (witnesses st w z).card = 1), f z) ≤
        2 * g3K * (dmedCoef * Real.log (n : ℝ)) + 30 * B0 := by
      let D_med := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
      have hterm : ∀ d ∈ D_med,
          (∑ z ∈ (dirSetAt n r st w d).filter (fun z => (witnesses st w z).card = 1), f z) ≤
            2 * g3K * ((1 / (directionSize d : ℝ)) *
              NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid w d) st) +
            g3Floor n * NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid w d) st := by
        intro d hd
        obtain ⟨hd_le_a, hd_prim, hd_pos, hd_ne⟩ := shortDirection_data (Finset.mem_filter.mp hd).1
        by_cases hne : ((dirSetAt n r st w d).filter (fun z => (witnesses st w z).card = 1)).Nonempty
        · obtain ⟨z, hz⟩ := hne
          obtain ⟨hzD, hzwit⟩ := Finset.mem_filter.mp hz
          obtain ⟨_, hzw, hzdet⟩ := mem_dirSetAt.mp hzD
          have hwit_eq := witnesses_eq_lineVertices_raw hs_sub hd_ne hw_open.1 hzw hzdet
          have hcard_line : (lineVertices (sc₀ n).grid w d ∩ st.raw).card = 1 := by
            rw [← hwit_eq]; exact hzwit
          have hne_line : (lineSupport (sc₀ n).grid w d ∩ st.raw).Nonempty := by
            have heq : lineSupport (sc₀ n).grid w d ∩ st.raw = lineVertices (sc₀ n).grid w d ∩ st.raw := by
              ext x; simp only [lineSupport, lineVertices, Finset.mem_inter, Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨⟨_, hxG⟩, hxD⟩, hxR⟩ => ⟨⟨hxG, hxD⟩, hxR⟩,
                fun ⟨⟨hxG, hxD⟩, hxR⟩ => ⟨⟨⟨fun h => hw_open.1 (h ▸ hxR), hxG⟩, hxD⟩, hxR⟩⟩
            rw [heq]; exact Finset.card_pos.mp (by omega)
          have hhit : NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid w d) st = 1 := by
            unfold NibbleMedSupermartingale.hitInd; rw [ite_eq_left hne_line]
          have hcap := P_g3 hP w hwG d hd (by rw [hplan_grid, ← hgrid]; omega)
          have hblk : (∑ z ∈ (dirSetAt n r st w d).filter (fun z => (witnesses st w z).card = 1), f z) ≤
              g3K * (((lineVertices (RawNibbleTarget.grid n ∩ (certifiedPlan cutoff0 eta0 n).rectangle r) w d).card : ℝ) / (n : ℝ)) +
                g3Floor n := by
            have hb := block_weight_le_of_cap (hshort r) hlong (by rwa [hgrid, ← hplan_grid])
            rw [hplan_grid, hplan_side, mul_div_assoc] at hb
            exact hb
          have hdiv := lineVertices_rect_card_div_le_dir hn1
            ((certifiedPlan cutoff0 eta0 n).rectangle r) w d hd_prim hd_pos (hd_le_a.trans haStar_n)
          rw [hhit, mul_one, mul_one]
          have h2eq : g3K * (2 / (directionSize d : ℝ)) = 2 * g3K * (1 / (directionSize d : ℝ)) := by ring
          linarith [hblk, mul_le_mul_of_nonneg_left hdiv g3K_nonneg, h2eq]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          have hhit_nn : 0 ≤ NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid w d) st := by
            unfold NibbleMedSupermartingale.hitInd; split_ifs <;> norm_num
          exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two g3K_nonneg) (mul_nonneg (by positivity) hhit_nn))
            (mul_nonneg (g3Floor_nonneg n) hhit_nn)
      have hmed_hit : (∑ d ∈ D_med,
          NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid w d) st) ≤ medCap n := by
        have heq : (∑ d ∈ D_med, NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid w d) st) =
            ((D_med.filter (fun d => (lineSupport (sc₀ n).grid w d ∩ st.raw).Nonempty)).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          unfold NibbleMedSupermartingale.hitInd; split_ifs <;> simp
        rw [heq]
        have hsub : D_med.filter (fun d => (lineSupport (sc₀ n).grid w d ∩ st.raw).Nonempty) ⊆
            (shortDirections (aStar0 n)).filter (fun d =>
              cutoff0 < directionSize d ∧ (lineSupport (sc₀ n).grid w d ∩ st.raw).Nonempty) := by
          intro d hd
          obtain ⟨hdM, hne⟩ := Finset.mem_filter.mp hd
          obtain ⟨hdS, hcutd⟩ := Finset.mem_filter.mp hdM
          exact Finset.mem_filter.mpr ⟨hdS, hcutd, hne⟩
        exact (show ((D_med.filter _).card : ℝ) ≤ _ by exact_mod_cast Finset.card_le_card hsub).trans
          (P_g1b hP w hwG)
      have hfl_med : g3Floor n * medCap n ≤ 30 * B0 := by
        unfold g3Floor medCap
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        calc
          (n : ℝ) ^ (-(eta0 / 4)) * (30 * B0 * (n : ℝ) ^ (eta0 / 4))
            = 30 * B0 * ((n : ℝ) ^ (-(eta0 / 4)) * (n : ℝ) ^ (eta0 / 4)) := by ring
          _ = 30 * B0 := by rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
          _ ≤ 30 * B0 := le_rfl
      calc
        _ ≤ ∑ d ∈ D_med, (2 * g3K * ((1 / (directionSize d : ℝ)) *
              NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid w d) st) +
            g3Floor n * NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid w d) st) :=
          Finset.sum_le_sum hterm
        _ = 2 * g3K * (∑ d ∈ D_med, (1 / (directionSize d : ℝ)) *
              NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid w d) st) +
            g3Floor n * (∑ d ∈ D_med,
              NibbleMedSupermartingale.hitInd (lineSupport (sc₀ n).grid w d) st) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * g3K * (dmedCoef * Real.log (n : ℝ)) + g3Floor n * medCap n :=
          add_le_add (mul_le_mul_of_nonneg_left (P_dmed hP w hwG) (mul_nonneg zero_le_two g3K_nonneg))
            (mul_le_mul_of_nonneg_left hmed_hit (g3Floor_nonneg n))
        _ ≤ _ := add_le_add le_rfl hfl_med
    have hcomb := hsplit.le.trans (add_le_add (hsm_le.trans (add_le_add h_sh h_md)) h_lg)
    have hsh_nn : 0 ≤ ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg zero_le_two g3ShortK_nonneg)
        (mul_nonneg zero_le_two (Real.exp_nonneg _)))
    have hmd1_nn : 0 ≤ 2 * g3K * dmedCoef := by
      have : 0 ≤ dmedCoef := by unfold dmedCoef; linarith [B0_nonneg]
      exact mul_nonneg (mul_nonneg zero_le_two g3K_nonneg) this
    have hB0_nn : 0 ≤ B0 := B0_nonneg
    unfold activeDegConst
    nlinarith [hcomb, hlog_nn, h1log, hsh_nn, hmd1_nn, hB0_nn]

theorem longRatio_ge_half_of_active :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st →
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      ∀ w ∈ activeVertices n r,
        OpenFlipWitness.IsOpen (st.raw : Set Point) w →
        1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st w := by
  have hlim : Tendsto (fun n : ℕ =>
      activeDegConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(eta0 / 5))) atTop (𝓝 0) :=
      tendsto_natCast_rpow_neg_atTop (by norm_num [eta0])
    have h1 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 1 * (n : ℝ) ^ (-(eta0 / 5))) atTop (𝓝 0) :=
      tendsto_log_pow_mul_rpow_neg_atTop 1 (by norm_num [eta0])
    have hsum : Tendsto (fun n : ℕ =>
        activeDegConst * ((n : ℝ) ^ (-(eta0 / 5)) +
          (Real.log (n : ℝ)) ^ 1 * (n : ℝ) ^ (-(eta0 / 5)))) atTop (𝓝 0) := by
      simpa using (h0.add h1).const_mul activeDegConst
    refine hsum.congr fun n => ?_
    rw [pow_one, show -eta0 / 5 = -(eta0 / 5) by ring]; ring
  filter_upwards [eventually_ge_atTop (1 : ℕ), candidateActiveWeight_le_of_active,
    sampling_le_of_P_or_zero, hlim.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)]
    with n hn1 hdeg hsamp hsmall
  intro r hr st hreach hst w hw_act hw_open
  have hinc_nn : 0 ≤ (certifiedPlan cutoff0 eta0 n).increment r := certified_increment_nonneg n r
  have hinc_le : (certifiedPlan cutoff0 eta0 n).increment r ≤ (n : ℝ) ^ (-eta0 / 5) := by
    rw [certifiedPlan_increment_eq]
    exact certifiedSchedule_increment_le cutoff0 eta0 n r hn1
  have hshort : ∀ z, 0 ≤ (sc₀ n).shortSurvival r z := fun z => by
    rw [← schedule_certifiedPlan_eq n]; exact schedule_shortSurvival_nonneg _ _ _
  have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
  have hsum_lb : (∑ z ∈ liftGrid (sc₀ n).grid (longBlockers (sc₀ n) r st w),
      sampling (sc₀ n) r st z.val) ≤
      (certifiedPlan cutoff0 eta0 n).increment r * candidateActiveWeight (sc₀ n) r st w := by
    have hsub_g : longBlockers (sc₀ n) r st w ⊆ (sc₀ n).grid := fun z hz =>
      ((mem_candidates_iff _ _ _ _).mp (Finset.mem_filter.mp hz).1).1
    have hlift_eq : (∑ z ∈ liftGrid (sc₀ n).grid (longBlockers (sc₀ n) r st w),
        sampling (sc₀ n) r st z.val) =
        ∑ z ∈ longBlockers (sc₀ n) r st w, sampling (sc₀ n) r st z := by
      refine Finset.sum_bij (fun x _ => x.val) (fun x hx => (mem_liftGrid _ _ x).mp hx)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, hsub_g hx⟩, (mem_liftGrid _ _ _).mpr hx, rfl⟩)
        (fun _ _ => rfl)
    rw [hlift_eq]
    unfold candidateActiveWeight
    rw [Finset.mul_sum]
    have hsub_a : longBlockers (sc₀ n) r st w ⊆
        (candidates (sc₀ n) r st).filter (fun z => z ≠ w ∧ (witnesses st w z).card = 1) := by
      intro z hz
      obtain ⟨hC, hzw, _, hwit⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hC, hzw, hwit⟩
    refine (Finset.sum_le_sum fun z hz => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_a fun z _ _ => by
        exact mul_nonneg hinc_nn (div_nonneg zero_le_one
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort z) (hlong z)))))
    have hzC : z ∈ candidates (sc₀ n) r st := (Finset.mem_filter.mp hz).1
    unfold sampling
    rw [ite_eq_left hzC, ← certifiedPlan_increment_eq]
    exact (min_le_right _ _).trans_eq (by ring)
  have hprod_ge : 1 - (∑ z ∈ liftGrid (sc₀ n).grid (longBlockers (sc₀ n) r st w),
      sampling (sc₀ n) r st z.val) ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st w := by
    unfold longRatio
    rw [schedule_certifiedPlan_eq n]
    have hbern : ∀ (S : Finset (sc₀ n).grid) (p : (sc₀ n).grid → ℝ),
        (∀ x ∈ S, 0 ≤ p x) → (∀ x ∈ S, p x ≤ 1) →
        1 - ∑ x ∈ S, p x ≤ ∏ x ∈ S, (1 - p x) := by
      intro S p hp0 hp1
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have ha0 : 0 ≤ p a := hp0 a (Finset.mem_insert_self a s)
        have ha1 : p a ≤ 1 := hp1 a (Finset.mem_insert_self a s)
        have hs := ih (fun x hx => hp0 x (Finset.mem_insert_of_mem hx))
          (fun x hx => hp1 x (Finset.mem_insert_of_mem hx))
        have hsum_nn : 0 ≤ ∑ x ∈ s, p x := Finset.sum_nonneg fun x hx => hp0 x (Finset.mem_insert_of_mem hx)
        nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha1)]
    exact hbern _ _
      (fun z _ => sampling_nonneg _ _ _ _ (by rw [← certifiedPlan_increment_eq]; exact hinc_nn)
        (hshort z.val) (hlong z.val))
      (fun z _ => ((hsamp r st hst).2 z.val).trans (by norm_num))
  have hdeg_w := hdeg r hr st hreach hst w hw_act hw_open
  have hprod_le : (certifiedPlan cutoff0 eta0 n).increment r * candidateActiveWeight (sc₀ n) r st w ≤ 1 / 2 := by
    calc
      _ ≤ (certifiedPlan cutoff0 eta0 n).increment r * (activeDegConst * (1 + Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hdeg_w hinc_nn
      _ ≤ (n : ℝ) ^ (-eta0 / 5) * (activeDegConst * (1 + Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hinc_le
            (mul_nonneg activeDegConst_nonneg (by
              have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn1); linarith))
      _ = activeDegConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by ring
      _ ≤ 1 / 2 := hsmall
  linarith only [hprod_ge, hsum_lb, hprod_le]

/-- Active-vertex upper bound on `offDiagPairMass` (equals `candidateCodegreeWeight`). -/
noncomputable def activeCodegConst : ℝ :=
  ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 +
    32 * g3K ^ 2 + 52

theorem activeCodegConst_nonneg : 0 ≤ activeCodegConst := by
  unfold activeCodegConst
  have h1 := g3ShortK_nonneg
  have h2 := g3K_nonneg
  positivity

private theorem pairSetAt_subset_biUnion_of_grid {n t : ℕ} {s : State} {w : Point}
    (hwG : w ∈ RawNibbleTarget.grid n) :
    pairSetAt n t s w ⊆
      (shortDirections n).biUnion (fun d => dirSetAt n t s w d ×ˢ dirSetAt n t s w d) := by
  intro p hp
  obtain ⟨hp1c, hwp1, hp2c, _, hp2w, hdet⟩ := mem_pairSetAt.mp hp
  have hwIn : PrimitiveLineHitting.inGrid n w := (RawNibbleTarget.mem_grid_iff n w).mp hwG
  have hp1In : PrimitiveLineHitting.inGrid n p.1 := (RawNibbleTarget.mem_grid_iff n p.1).mp
    (by rw [← sc₀_grid_eq n]; exact ((mem_candidates_iff _ _ _ _).mp hp1c).1)
  have hsizeLt : directionSize (normalizedDirection w p.1) < n :=
    directionSize_normalizedDirection_lt hwIn hp1In hwp1.symm
  obtain ⟨d, hdMem, hdSize, hdDet⟩ := canonical_dir_of_pair w p.1 hwp1.symm
  have hdGcd : Int.gcd d.1 d.2 = 1 := (mem_shortDirections_iff.mp hdMem).2.1
  have hdOrient : 0 < d.1 ∨ d = (0, 1) := (mem_shortDirections_iff.mp hdMem).2.2
  have hd_n : d ∈ shortDirections n :=
    mem_shortDirections_iff.mpr ⟨hdSize.trans_le hsizeLt.le, hdGcd, hdOrient⟩
  have hd_ne : d ≠ (0, 0) := by intro h0; rw [h0] at hdGcd; simp at hdGcd
  have hp2d : detFromLine w d p.2 = 0 :=
    (det_eq_zero_iff_detFromLine_eq_zero hd_ne hwp1.symm hdDet p.2).mp hdet
  exact Finset.mem_biUnion.mpr ⟨d, hd_n, Finset.mem_product.mpr
    ⟨mem_dirSetAt.mpr ⟨hp1c, hwp1.symm, hdDet⟩, mem_dirSetAt.mpr ⟨hp2c, hp2w, hp2d⟩⟩⟩

theorem offDiagPairMass_le_of_active :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st →
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      ∀ w ∈ activeVertices n r,
        OpenFlipWitness.IsOpen (st.raw : Set Point) w →
        offDiagPairMass (sc₀ n) r st w ((sc₀ n).rectangle r) ≤
          activeCodegConst * (1 + Real.log (n : ℝ)) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0] with n hn3 hcut hsetup
  obtain ⟨_, _, _, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have haStar_n : aStar0 n ≤ n := aStar0_le_side hn1
  have hcut_n : cutoff0 ≤ n := hcut.trans haStar_n
  have hgrid := sc₀_grid_eq n
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  intro r hr st hreach hst w hw_act hw_open
  rw [offDiagPairMass_eq_candidateCodegreeWeight]
  have hwG : w ∈ RawNibbleTarget.grid n := activeVertices_subset_grid n r hw_act
  have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
  let f : Point → ℝ := fun z => 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st z)
  have hf_nn : ∀ z, 0 ≤ f z := fun z =>
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r z) (hlong z)))
  let P_fun : Point × Point → ℝ := fun p => if p.1 ≠ p.2 then f p.1 * f p.2 else 0
  have hP_nn : ∀ p, 0 ≤ P_fun p := fun p => by
    by_cases h : p.1 = p.2 <;> simp [P_fun, h, mul_nonneg (hf_nn p.1) (hf_nn p.2)]
  have hpair_eq : candidateCodegreeWeight (sc₀ n) r st w = ∑ p ∈ pairSetAt n r st w, P_fun p := by
    unfold candidateCodegreeWeight pairSetAt
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
    change (∑ z1 ∈ (candidates (sc₀ n) r st).filter (fun z1 => w ≠ z1),
        ∑ z2 ∈ (candidates (sc₀ n) r st).filter (fun z2 => z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0),
          f z1 * f z2) =
      ∑ x ∈ (candidates (sc₀ n) r st).filter (fun z1 => w ≠ z1),
        ∑ y ∈ candidates (sc₀ n) r st, if x ≠ y ∧ y ≠ w ∧ det w x y = 0 then P_fun (x, y) else 0
    refine Finset.sum_congr rfl fun z1 _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z2 _ => ?_
    by_cases h : z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0
    · simp [P_fun, h, f]
    · simp [P_fun, h]
  have hbi : candidateCodegreeWeight (sc₀ n) r st w ≤
      ∑ d ∈ shortDirections n, ∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, P_fun p := by
    rw [hpair_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (pairSetAt_subset_biUnion_of_grid hwG)
      fun _ _ _ => hP_nn _).trans (sum_biUnion_le_of_nonneg _ _ P_fun hP_nn)
  have hblock_sq : ∀ d : Point,
      (∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, P_fun p) ≤
        (hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid w d)) ^ 2 := by
    intro d
    have hsub : dirSetAt n r st w d ⊆ eligible (sc₀ n) r st (lineVertices (sc₀ n).grid w d) := by
      intro z hz
      obtain ⟨hzC, _, hzdet⟩ := mem_dirSetAt.mp hz
      exact Finset.mem_inter.mpr ⟨hzC, Finset.mem_filter.mpr ⟨((mem_candidates_iff _ _ _ _).mp hzC).1, hzdet⟩⟩
    calc
      _ ≤ ∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, f p.1 * f p.2 :=
          Finset.sum_le_sum fun p _ => by
            dsimp only [P_fun]; split_ifs
            · exact le_rfl
            · exact mul_nonneg (hf_nn p.1) (hf_nn p.2)
      _ = (∑ z ∈ dirSetAt n r st w d, f z) ^ 2 := by
          rw [Finset.sum_product, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z1 _ => by rw [Finset.mul_sum]
      _ ≤ (hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid w d)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun z _ => hf_nn z)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hf_nn z) 2
  rcases hst with ⟨rfl, rfl⟩ | hP
  · have h0_term : ∀ d ∈ shortDirections n,
        (∑ p ∈ dirSetAt n 0 initial w d ×ˢ dirSetAt n 0 initial w d, P_fun p) ≤
          4 / (directionSize d : ℝ) ^ 2 := by
      intro d hd
      obtain ⟨hd_le, hd_prim, hd_pos, _⟩ := shortDirection_data hd
      refine (hblock_sq d).trans ?_
      have hhit0 : hittingWeight (sc₀ n) 0 initial (lineVertices (sc₀ n).grid w d) ≤
          2 / (directionSize d : ℝ) := by
        unfold hittingWeight eligible
        have hcomp : ∀ z ∈ candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid w d,
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial z) = 1 / (n : ℝ) := by
          intro z _
          have hc : compensator (sc₀ n) 0 initial z = 1 := by
            rw [← schedule_certifiedPlan_eq n]; simp [compensator, initial, schedule, shortWeight_initial]
          rw [hc, mul_one, sc₀_side_eq]
        rw [Finset.sum_congr rfl hcomp, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hsub : candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid w d ⊆
            lineVertices (RawNibbleTarget.grid n ∩ (sc₀ n).rectangle 0) w d := by
          intro z hz
          obtain ⟨hzC, hzL⟩ := Finset.mem_inter.mp hz
          have hC := (mem_candidates_iff _ _ _ _).mp hzC
          exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hgrid ▸ hC.1, hC.2.1⟩, (Finset.mem_filter.mp hzL).2⟩
        exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg n)).trans
          (lineVertices_rect_card_div_le_dir hn1 ((sc₀ n).rectangle 0) w d hd_prim hd_pos hd_le)
      have hhit_nn : 0 ≤ hittingWeight (sc₀ n) 0 initial (lineVertices (sc₀ n).grid w d) :=
        Finset.sum_nonneg fun z _ => hf_nn z
      exact (pow_le_pow_left₀ hhit_nn hhit0 2).trans_eq (by ring)
    have h0_sum : candidateCodegreeWeight (sc₀ n) 0 initial w ≤ 16 * (1 + Real.log (n : ℝ)) := by
      refine hbi.trans ((Finset.sum_le_sum h0_term).trans ?_)
      have heq0 : shortDirections n = (shortDirections n).filter (fun d => 0 < directionSize d) := by
        ext d; simp only [Finset.mem_filter, iff_self_and]
        intro hd; exact (shortDirection_data hd).2.2.1
      rw [heq0]
      have hshell := med_shell_sum_le n 0 (fun a => 4 / (a : ℝ) ^ 2) (fun _ _ => by positivity)
      refine hshell.trans ?_
      have hsimp : (∑ a ∈ Finset.Ioc 0 n, 4 * (a : ℝ) * (4 / (a : ℝ) ^ 2)) =
          16 * ∑ a ∈ Finset.Ioc 0 n, (1 / (a : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha0 : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Ioc.mp ha).1
        field_simp [ha0.ne']; ring
      rw [hsimp]
      have hIoc : (∑ a ∈ Finset.Ioc 0 n, (1 / (a : ℝ))) = (_root_.harmonic n : ℝ) := by
        rw [_root_.harmonic, Rat.cast_sum]
        refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_Ioc] at ha; rw [Finset.mem_range]; omega
        · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_Ioc] at ha₁ ha₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro a ha; rw [Finset.mem_Ioc] at ha
          have hsub' : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast Nat.sub_add_cancel ha.1
          simp [hsub']
      rw [hIoc]
      exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by norm_num)
    have h16 : 16 ≤ activeCodegConst := by
      unfold activeCodegConst
      have h1 : 0 ≤ ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 := by positivity
      have h2 : 0 ≤ 32 * g3K ^ 2 := by positivity
      linarith
    exact h0_sum.trans (mul_le_mul_of_nonneg_right h16 (by linarith))
  · let D_short := (shortDirections n).filter (fun d => directionSize d ≤ cutoff0)
    let D_med := (shortDirections n).filter (fun d => cutoff0 < directionSize d ∧ directionSize d ≤ aStar0 n)
    let D_lg := (shortDirections n).filter (fun d => aStar0 n < directionSize d)
    have hsplit_d : (∑ d ∈ shortDirections n, ∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, P_fun p) =
        (∑ d ∈ D_short, ∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, P_fun p) +
        (∑ d ∈ D_med, ∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, P_fun p) +
        (∑ d ∈ D_lg, ∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, P_fun p) := by
      rw [← Finset.sum_filter_add_sum_filter_not (shortDirections n) (fun d => directionSize d ≤ aStar0 n)]
      have hDlg : (shortDirections n).filter (fun d => ¬ directionSize d ≤ aStar0 n) = D_lg := by
        ext d; simp [D_lg, not_le]
      rw [hDlg]; congr 1
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun d => directionSize d ≤ cutoff0)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d; simp only [D_short, Finset.mem_filter]
        exact ⟨fun ⟨⟨h, _⟩, h2⟩ => ⟨h, h2⟩, fun ⟨h, h2⟩ => ⟨⟨h, h2.trans hcut⟩, h2⟩⟩
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d; simp only [D_med, Finset.mem_filter, not_le]; tauto
    have h_sh : (∑ d ∈ D_short, ∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, P_fun p) ≤
        ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 := by
      have hDsub : D_short ⊆ shortDirections cutoff0 := by
        intro d hd
        obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
        obtain ⟨_, hprim, hor⟩ := mem_shortDirections_iff.mp hd1
        exact mem_shortDirections_iff.mpr ⟨hd2, hprim, hor⟩
      have hfl_le : g3ShortFloor n ≤ 2 * Real.exp UShort := by
        unfold g3ShortFloor g3Floor
        have hle1 : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num [eta0])
        nlinarith [Real.exp_pos UShort]
      have ht_sh : ∀ d ∈ D_short,
          (∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, P_fun p) ≤
            (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 := by
        intro d hd
        have hd_cut := hDsub hd
        have hcard_le1 : (lineVertices (certifiedPlan cutoff0 eta0 n).grid w d ∩ st.raw).card ≤ 1 := by
          have hlt2 := open_lineSupport_card_lt_two (certifiedPlan cutoff0 eta0 n) st.raw r w hw_open d
            (by rwa [certifiedPlan_cutoff])
          have hsub_ls : lineVertices (certifiedPlan cutoff0 eta0 n).grid w d ∩ st.raw ⊆
              lineSupport st.raw w d := by
            intro x hx; obtain ⟨hxL, hxR⟩ := Finset.mem_inter.mp hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hw_open.1 (h ▸ hxR), hxR⟩,
              (Finset.mem_filter.mp hxL).2⟩
          exact (Finset.card_le_card hsub_ls).trans (Nat.lt_succ_iff.mp hlt2)
        have hcap := hittingWeight_le_of_G3short hcut_n (P_g3short hP) hwG hd_cut hcard_le1
        have hdiv := lineVertices_rect_card_div_le_two hn1 hcut_n
          ((certifiedPlan cutoff0 eta0 n).rectangle r) w d hd_cut
        have hhit_le : hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid w d) ≤
            2 * g3ShortK + 2 * Real.exp UShort := by
          have hc : hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid w d) ≤
              g3ShortK * (((lineVertices (RawNibbleTarget.grid n ∩ (certifiedPlan cutoff0 eta0 n).rectangle r) w d).card : ℝ) / (n : ℝ)) +
                g3ShortFloor n := by
            rw [hgrid]
            rw [hplan_grid, hplan_side, mul_div_assoc] at hcap
            exact hcap
          linarith [hc, mul_le_mul_of_nonneg_left hdiv g3ShortK_nonneg, hfl_le]
        exact (hblock_sq d).trans (pow_le_pow_left₀ (Finset.sum_nonneg fun z _ => hf_nn z) hhit_le 2)
      calc
        _ ≤ ∑ _d ∈ D_short, (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 := Finset.sum_le_sum ht_sh
        _ = (D_short.card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hDsub) (sq_nonneg _)
    have h_md : (∑ d ∈ D_med, ∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, P_fun p) ≤
        32 * g3K ^ 2 * (1 + Real.log (n : ℝ)) + 32 := by
      let D_med' := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
      have hDsub : D_med ⊆ D_med' := by
        intro d hd
        obtain ⟨hd1, h1, h2⟩ := Finset.mem_filter.mp hd
        obtain ⟨_, hprim, hor⟩ := mem_shortDirections_iff.mp hd1
        exact Finset.mem_filter.mpr ⟨mem_shortDirections_iff.mpr ⟨h2, hprim, hor⟩, h1⟩
      have ht_md : ∀ d ∈ D_med,
          (∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, P_fun p) ≤
            8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2 + 2 * (g3Floor n) ^ 2 := by
        intro d hd
        have hd' := hDsub hd
        obtain ⟨hd_le_a, hd_prim, hd_pos, hd_ne⟩ := shortDirection_data (Finset.mem_filter.mp hd').1
        have hcard_le1 : (lineVertices (certifiedPlan cutoff0 eta0 n).grid w d ∩ st.raw).card ≤ 1 := by
          by_contra! hbad
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hbad)
          obtain ⟨haL, haR⟩ := Finset.mem_inter.mp ha
          obtain ⟨hbL, hbR⟩ := Finset.mem_inter.mp hb
          have hwa : a ≠ w := fun h => hw_open.1 (h ▸ haR)
          have hdet : det w a b = 0 :=
            (det_eq_zero_iff_detFromLine_eq_zero hd_ne hwa (Finset.mem_filter.mp haL).2 b).mpr
              (Finset.mem_filter.mp hbL).2
          exact hw_open.2 a haR b hbR hab hdet
        have hcap := P_g3 hP w hwG d hd' hcard_le1
        have hdiv := lineVertices_rect_card_div_le_dir hn1
          ((certifiedPlan cutoff0 eta0 n).rectangle r) w d hd_prim hd_pos (hd_le_a.trans haStar_n)
        have hhit_le : hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid w d) ≤
            2 * g3K / (directionSize d : ℝ) + g3Floor n := by
          have hc : hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid w d) ≤
              g3K * (((lineVertices (RawNibbleTarget.grid n ∩ (certifiedPlan cutoff0 eta0 n).rectangle r) w d).card : ℝ) / (n : ℝ)) +
                g3Floor n := by
            rw [hgrid]
            rw [hplan_grid, hplan_side, mul_div_assoc] at hcap
            exact hcap
          have h1 := mul_le_mul_of_nonneg_left hdiv g3K_nonneg
          have h2 : g3K * (2 / (directionSize d : ℝ)) = 2 * g3K / (directionSize d : ℝ) := by ring
          linarith [hc, h1, h2]
        have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun z _ => hf_nn z) hhit_le 2
        have hab : (2 * g3K / (directionSize d : ℝ) + g3Floor n) ^ 2 ≤
            8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2 + 2 * (g3Floor n) ^ 2 := by
          have hnn : 0 ≤ (2 * g3K / (directionSize d : ℝ) - g3Floor n) ^ 2 := sq_nonneg _
          have hring : (2 * g3K / (directionSize d : ℝ) + g3Floor n) ^ 2 +
              (2 * g3K / (directionSize d : ℝ) - g3Floor n) ^ 2 =
              8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2 + 2 * (g3Floor n) ^ 2 := by ring
          linarith
        exact (hblock_sq d).trans (hsq.trans hab)
      have hsum1 : (∑ d ∈ D_med, ∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, P_fun p) ≤
          (∑ d ∈ D_med', 8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2) +
            (∑ _d ∈ D_med', 2 * (g3Floor n) ^ 2) := by
        calc
          _ ≤ ∑ d ∈ D_med, (8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2 + 2 * (g3Floor n) ^ 2) :=
              Finset.sum_le_sum ht_md
          _ ≤ ∑ d ∈ D_med', (8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2 + 2 * (g3Floor n) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hDsub fun _ _ _ => by positivity
          _ = _ := Finset.sum_add_distrib
      have hmain : (∑ d ∈ D_med', 8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2) ≤
          32 * g3K ^ 2 * (1 + Real.log (n : ℝ)) := by
        have hsh := med_shell_sum_le (aStar0 n) cutoff0 (fun a => 8 * g3K ^ 2 / (a : ℝ) ^ 2)
          (fun _ _ => by positivity)
        refine hsh.trans ?_
        have hsimp : (∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), 4 * (a : ℝ) * (8 * g3K ^ 2 / (a : ℝ) ^ 2)) =
            32 * g3K ^ 2 * ∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), (1 / (a : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha0 : (0 : ℝ) < a := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp ha).1
          field_simp [ha0.ne']; ring
        rw [hsimp]
        have hsub : Finset.Ioc cutoff0 (aStar0 n) ⊆ Finset.Icc 1 n := fun a ha => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp ha
          exact Finset.mem_Icc.mpr ⟨by omega, h2.trans haStar_n⟩
        have hharm : (∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), (1 / (a : ℝ))) ≤ 1 + Real.log (n : ℝ) := by
          have h1 : (∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), (1 / (a : ℝ))) ≤
              ∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by positivity)
          have hIcc : (∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ))) = (_root_.harmonic n : ℝ) := by
            rw [_root_.harmonic, Rat.cast_sum]
            refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
            · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_Icc] at ha₁ ha₂; omega
            · intro k hk; rw [Finset.mem_range] at hk
              exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro a ha; rw [Finset.mem_Icc] at ha
              have hsub' : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast Nat.sub_add_cancel ha.1
              simp [hsub']
          exact h1.trans (hIcc.le.trans (harmonic_le_one_add_log n))
        exact mul_le_mul_of_nonneg_left hharm (by positivity)
      have hfl_m : (∑ _d ∈ D_med', 2 * (g3Floor n) ^ 2) ≤ 32 := by
        have hsh := med_shell_sum_le (aStar0 n) cutoff0 (fun _ => 2 * (g3Floor n) ^ 2)
          (fun _ _ => by positivity)
        refine hsh.trans ?_
        have hsum_a : (∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), 4 * (a : ℝ) * (2 * (g3Floor n) ^ 2)) ≤
            8 * ((aStar0 n : ℝ) * g3Floor n) ^ 2 := by
          calc
            _ ≤ ∑ _a ∈ Finset.Ioc cutoff0 (aStar0 n), 4 * (aStar0 n : ℝ) * (2 * (g3Floor n) ^ 2) :=
                Finset.sum_le_sum fun a ha => by
                  have hle : (a : ℝ) ≤ (aStar0 n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp ha).2
                  gcongr
            _ = ((Finset.Ioc cutoff0 (aStar0 n)).card : ℝ) * (4 * (aStar0 n : ℝ) * (2 * (g3Floor n) ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (aStar0 n : ℝ) * (4 * (aStar0 n : ℝ) * (2 * (g3Floor n) ^ 2)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Finset.Ioc cutoff0 (aStar0 n)).card ≤ aStar0 n by
                  rw [Nat.card_Ioc]; omega)) (by positivity)
            _ = _ := by ring
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hmul : (aStar0 n : ℝ) * g3Floor n ≤ 2 := by
          unfold g3Floor
          calc
            (aStar0 n : ℝ) * (n : ℝ) ^ (-(eta0 / 4))
              ≤ (2 * (n : ℝ) ^ (eta0 / 4)) * (n : ℝ) ^ (-(eta0 / 4)) :=
                  mul_le_mul_of_nonneg_right (aStar0_le_two_rpow hn1) (Real.rpow_nonneg hn_pos.le _)
            _ = 2 := by rw [mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        have hsq' : ((aStar0 n : ℝ) * g3Floor n) ^ 2 ≤ 4 := by
          have := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (g3Floor_nonneg n)) hmul 2
          linarith
        linarith [hsum_a, hsq']
      linarith [hsum1, hmain, hfl_m]
    have h_lg : (∑ d ∈ D_lg, ∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, P_fun p) ≤
        16 * (1 + Real.log (n : ℝ)) + 1 := by
      let plan := certifiedPlan cutoff0 eta0 n
      have htwo : (∑ d ∈ D_lg, ∑ p ∈ dirSetAt n r st w d ×ˢ dirSetAt n r st w d, P_fun p) ≤
          twoHorizonLongWeight plan (aStar0 n) r r r st w r r := by
        rw [twoHorizonLongWeight_first_terminal plan (aStar0 n) r r st w r r]
        unfold D_lg dirSetAt
        rw [hplan_side, schedule_certifiedPlan_eq n]
        refine Finset.sum_le_sum fun d _ => ?_
        have hsub : lineSupport (candidates (sc₀ n) r st) w d ⊆
            lineVertices (plan.grid ∩ plan.rectangle r) w d := by
          intro z hz
          have hmem := mem_dirSetAt.mp hz
          have hC := (mem_candidates_iff _ _ _ _).mp hmem.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hplan_grid ▸ hgrid ▸ hC.1,
            certifiedPlan_rectangle_eq n r ▸ hC.2.1⟩, hmem.2.2⟩
        have hsub_p : (lineSupport (candidates (sc₀ n) r st) w d ×ˢ
            lineSupport (candidates (sc₀ n) r st) w d).filter (fun p => p.1 ≠ p.2) ⊆
            (roundLinePairs plan w d r r).filter
              (fun p => OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                OpenFlipWitness.IsOpen (st.raw : Set Point) p.2) := by
          intro p hp
          obtain ⟨hp12, hne⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
          have ho1 : OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 :=
            ((mem_candidates_iff _ _ _ _).mp (mem_dirSetAt.mp hp1).1).2.2
          have ho2 : OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 :=
            ((mem_candidates_iff _ _ _ _).mp (mem_dirSetAt.mp hp2).1).2.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub hp1, hsub hp2⟩,
            (mem_dirSetAt.mp hp1).2.1, (mem_dirSetAt.mp hp2).2.1, hne⟩, ho1, ho2⟩
        rw [← Finset.sum_filter]
        refine (Finset.sum_le_sum fun p hp => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun p _ _ =>
            div_nonneg (by
              unfold vertexHarmonic
              exact Finset.prod_nonneg fun d' _ => by
                unfold shortLineHarmonic
                dsimp only
                have hu := clock_nonneg (load plan p.2 d' r)
                cases h : (lineSupport st.raw p.2 d').card with
                | zero => exact zero_le_one.trans (harmonic_zero_ge_one hu le_rfl)
                | succ k =>
                  cases k with
                  | zero => rw [harmonic_one _ _ hu]; exact div_nonneg (by linarith) (by linarith)
                  | succ _ => simp [NoThreeInLine.HarmonicLine.harmonic, survival])
              (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (hshort r p.1) (hlong p.1)))
                (mul_nonneg (hshort r p.2) (hlong p.2))))
        obtain ⟨hp12, hne⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
        have ho2 : OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 :=
          ((mem_candidates_iff _ _ _ _).mp (mem_dirSetAt.mp hp2).1).2.2
        dsimp only [P_fun, f]
        rw [vertexHarmonic_terminal plan st.raw r p.2 ho2, sc₀_side_eq]
        ring_nf; exact le_rfl
      have hq := (abs_sub_le_iff.mp (P_qlong hP w hw_act r r r le_rfl le_rfl le_rfl hr hr hr)).1
      have herr : (n : ℝ) ^ (-(eta0 / 18)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num [eta0])
      linarith [htwo, hq, discreteLongPairWeight_le_16 hn1 haStar_n w r r, herr]
    have hcomb := hbi.trans (hsplit_d.le.trans (add_le_add (add_le_add h_sh h_md) h_lg))
    unfold activeCodegConst
    have hsh_nn : 0 ≤ ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 := by positivity
    nlinarith [hcomb, hlog_nn, h1log, hsh_nn]

/-! #### Step drift and Gronwall absorption -/

noncomputable def shortSecConst : ℝ :=
  let D := ((shortDirections cutoff0).card : ℝ)
  (1 + UShort) ^ (shortDirections cutoff0).card *
    (certifiedVertexCap * (1 + activeCodegConst) +
      D * shortFactorCap ^ ((shortDirections cutoff0).card + 1) *
        (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3)))

theorem shortSecConst_nonneg : 0 ≤ shortSecConst := by
  unfold shortSecConst certifiedVertexCap
  have hU := UShort_nonneg
  have hcap := zero_le_one.trans one_le_shortFactorCap
  have hgap := cShortGap_pos
  have hcg := activeCodegConst_nonneg
  refine mul_nonneg (pow_nonneg (by linarith) _) (add_nonneg ?_ ?_)
  · exact mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hcap _)) (by linarith)
  · refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hcap _)) ?_
    positivity

/-- **Part 1 Core (Step Drift)**: On `GoodPrefix (sc₀ n) (P n) r st` with
`|(lineVertices plan.grid v d) ∩ st.raw| ≤ 1`, the one-step conditional drift of
`shortLineObservable` is bounded by the Gronwall main term plus an `O((1 + log n) n^(-eta0/5))`
secondary term, both proportional to `plan.increment r * shortLineObservable`. -/
theorem shortLineObservable_step_drift_le_gronwall :
    ∀ᶠ n : ℕ in atTop, ∀ (m r : ℕ), r < m → m ≤ R₀ n →
      ∀ st, Reachable (sc₀ n) r 0 initial st →
      GoodPrefix (sc₀ n) (P n) r st →
      ∀ v ∈ RawNibbleTarget.grid n, ∀ d ∈ shortDirections cutoff0,
        let plan := certifiedPlan cutoff0 eta0 n
        (lineVertices plan.grid v d ∩ st.raw).card ≤ 1 →
        |expect (roundProbs (sc₀ n) r st)
            (fun bits => shortLineObservable plan (r + 1) m (transition (sc₀ n) r st bits) v d) -
            shortLineObservable plan r m st v d| ≤
          ((1 / 4) * g3ShortGronwallConst * plan.increment r * g3ShortErrCoeff n r +
            shortSecConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)) *
            shortLineObservable plan r m st v d := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    sampling_le_of_P_or_zero, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active, offDiagPairMass_le_of_active] with
    n hn3 hcut hsamp hlong_pos hlongR hoff
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hcut_n : cutoff0 ≤ n := hcut.trans (aStar0_le_side hn1)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  intro m r hrm hmR st hreach hgood v hv d hd plan hcard
  have hrR : r < R₀ n := lt_of_lt_of_le hrm hmR
  have hst : (r = 0 ∧ st = initial) ∨ P n r st := by
    cases r with
    | zero =>
      left
      exact ⟨rfl, (reachable_replay (sc₀ n) 0 st hreach).symm⟩
    | succ q =>
      right
      have hdec := reachable_replay (sc₀ n) (q + 1) st hreach
      have hp := hgood q (Nat.lt_succ_self q)
      rwa [hdec] at hp
  have hs_sub : st.raw ⊆ plan.grid := by
    rw [certifiedPlan_grid_eq, ← sc₀_grid_eq]
    exact reachable_raw_subset_grid (sc₀ n) r 0 initial st (by simp [initial]) hreach
  have hlong_p : ∀ w, 0 < st.longSurvival w := hlong_pos r st hreach hgood
  have hinc_nn : 0 ≤ plan.increment r := certified_increment_nonneg n r
  have hinc_le : plan.increment r ≤ (n : ℝ) ^ (-eta0 / 5) := by
    rw [certifiedPlan_increment_eq]
    exact certifiedSchedule_increment_le cutoff0 eta0 n r hn1
  have hpow_le : (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) ≤ (n : ℝ) ^ (-eta0 / 5) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
  let pmax : ℝ := plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)
  have hpmax_nn : 0 ≤ pmax := mul_nonneg hinc_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hcap_p : ∀ z : (sc₀ n).grid, sampling (sc₀ n) r st z.val ≤ pmax :=
    fun z => (hsamp r st hst).1 z.val
  have hcap_half : ∀ z : (sc₀ n).grid, sampling (sc₀ n) r st z.val ≤ 1 / 2 :=
    fun z => (hsamp r st hst).2 z.val
  let δ_val : ℝ := 2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r + pmax
  have hδ_bound : ∀ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
      IsOpenExceptLine v d (st.raw : Set Point) w →
      ∀ d' ∈ (shortDirections cutoff0).erase d,
        |shortSampleMass plan r st w d' - shortLoadStep plan r w d' /
          Bench.Tier1ODE.psi (clock (load plan w d' r))| ≤ δ_val := by
    intro w hw ho d' hd'
    have hd'_mem := Finset.mem_of_mem_erase hd'
    have hwL : w ∈ lineVertices plan.grid v d := by
      simp only [lineVertices, Finset.mem_filter, Finset.mem_inter] at hw ⊢
      exact ⟨hw.1.1, hw.2⟩
    have hwOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) w :=
      (isOpen_iff_isOpenExceptLine hs_sub hcard hwL).mpr ho
    have hwG : w ∈ RawNibbleTarget.grid n := by
      rw [← certifiedPlan_grid_eq n]; exact (Finset.mem_filter.mp hwL).1
    have hmax_le2 : max (((lineVertices (plan.grid ∩ plan.rectangle r) w d').card : ℝ) / plan.side)
        (g3Floor n) ≤ 2 := by
      refine max_le ?_ ((Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])).trans (by norm_num))
      rw [certifiedPlan_grid_eq, certifiedPlan_side_eq]
      exact lineVertices_rect_card_div_le_two hn1 hcut_n (plan.rectangle r) w d' hd'_mem
    rcases hst with ⟨rfl, rfl⟩ | hP
    · have h0_direct : |shortSampleMass plan 0 initial w d' -
          shortLoadStep plan 0 w d' / Bench.Tier1ODE.psi (clock (load plan w d' 0))| ≤ pmax := by
        have hpsi0 : Bench.Tier1ODE.psi (clock (load plan w d' 0)) = 1 := by
          simp [load, clock_zero, Bench.Tier1ODE.psi]
        have hhit0 : hittingWeight (sc₀ n) 0 initial (lineVertices plan.grid w d') =
            ((lineVertices (plan.grid ∩ plan.rectangle 0) w d').card : ℝ) / plan.side := by
          unfold hittingWeight eligible
          have helig : candidates (sc₀ n) 0 initial ∩ lineVertices plan.grid w d' =
              lineVertices (plan.grid ∩ plan.rectangle 0) w d' := by
            ext x
            simp only [plan, Finset.mem_inter, mem_candidates_iff, lineVertices, Finset.mem_filter,
              sc₀_grid_eq, certifiedPlan_grid_eq, certifiedPlan_rectangle_eq]
            have ho0 : OpenFlipWitness.IsOpen (initial.raw : Set Point) x :=
              ⟨by simp [initial], fun a ha _ _ _ _ => by simp [initial] at ha⟩
            tauto
          rw [helig]
          have hcomp : ∀ x ∈ lineVertices (plan.grid ∩ plan.rectangle 0) w d',
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial x) = 1 / (plan.side : ℝ) := by
            intro x _
            have hc : compensator (sc₀ n) 0 initial x = 1 := by
              rw [← schedule_certifiedPlan_eq n]; simp [compensator, initial, schedule, shortWeight_initial]
            rw [hc, mul_one, sc₀_side_eq, certifiedPlan_side_eq]
          rw [Finset.sum_congr rfl hcomp, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hmass : shortSampleMass plan 0 initial w d' =
            plan.increment 0 * hittingWeight (sc₀ n) 0 initial (lineVertices plan.grid w d') -
              (if w ∈ candidates (sc₀ n) 0 initial then sampling (sc₀ n) 0 initial w else 0) :=
          shortSampleMass_eq_increment_mul_hittingWeight_sub hn1 initial w d' hcap_half
        rw [hmass, hhit0, hpsi0, div_one]
        have heq : plan.increment 0 *
            (((lineVertices (plan.grid ∩ plan.rectangle 0) w d').card : ℝ) / plan.side) =
            shortLoadStep plan 0 w d' := by unfold shortLoadStep; ring
        rw [heq, sub_sub_cancel_left, abs_neg]
        split_ifs with hwC
        · have hs_nn : 0 ≤ sampling (sc₀ n) 0 initial w :=
            sampling_nonneg _ _ _ _ (by rw [← certifiedPlan_increment_eq]; exact hinc_nn)
              (by rw [← schedule_certifiedPlan_eq n]; exact schedule_shortSurvival_nonneg _ _ _) (by simp [initial])
          rw [abs_of_nonneg hs_nn]
          exact (hsamp 0 initial (Or.inl ⟨rfl, rfl⟩)).1 w
        · rw [abs_zero]; exact hpmax_nn
      exact h0_direct.trans (le_add_of_nonneg_left (by
        exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _)) hinc_nn)
          (g3ShortErrCoeff_nonneg n 0)))
    · have hg3 := shortSampleMass_abs_sub_le_of_G3short hcut_n (P_g3short hP) hwG hd'_mem hwOpen (hlong_p w).le hcap_half
      dsimp only at hg3
      have h1 : Real.exp UShort * plan.increment r * g3ShortErrCoeff n r *
          max (((lineVertices (plan.grid ∩ plan.rectangle r) w d').card : ℝ) / plan.side) (g3Floor n) ≤
          2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r := by
        have hnn : 0 ≤ Real.exp UShort * plan.increment r * g3ShortErrCoeff n r :=
          mul_nonneg (mul_nonneg (Real.exp_nonneg _) hinc_nn) (g3ShortErrCoeff_nonneg n r)
        have := mul_le_mul_of_nonneg_left hmax_le2 hnn
        linarith
      have h2 : (if w ∈ candidates (sc₀ n) r st then sampling (sc₀ n) r st w else 0) ≤ pmax := by
        split_ifs
        · exact (hsamp r st (Or.inr hP)).1 w
        · exact hpmax_nn
      exact hg3.trans (add_le_add h1 h2)
  have hw_act_of_mem : ∀ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d, w ∈ activeVertices n r := by
    intro w hw
    have hw_rect : w ∈ plan.rectangle m := (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
    have hm_sub : plan.rectangle m ⊆ activeVertices n m := by
      rw [certifiedPlan_rectangle_eq]
      exact rectangle_subset_activeVertices n m
    exact activeVertices_anti (Nat.le_of_lt hrm) (hm_sub hw_rect)
  have hR_all : ∀ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
      IsOpenExceptLine v d (st.raw : Set Point) w → 1 / 2 ≤ longRatio plan r st w := by
    intro w hw ho
    have hwL : w ∈ lineVertices plan.grid v d := by
      simp only [lineVertices, Finset.mem_filter, Finset.mem_inter] at hw ⊢
      exact ⟨hw.1.1, hw.2⟩
    have hwOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) w :=
      (isOpen_iff_isOpenExceptLine hs_sub hcard hwL).mpr ho
    exact hlongR r hrR st hreach hst w (hw_act_of_mem w hw) hwOpen
  have hstep := shortLineObservable_step_drift_le hcut_n (by omega : r + 1 ≤ m) st v d hd hlong_p hR_all
    (fun _ _ => δ_val) hδ_bound
  dsimp only at hstep
  rw [schedule_certifiedPlan_eq n] at hstep
  let E_main : ℝ :=
    ((shortDirections cutoff0).card : ℝ) * shortFactorCap ^ ((shortDirections cutoff0).card + 1) *
      (2 + UShort) * (2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r)
  let E_sec : ℝ :=
    (certifiedVertexCap * (1 + activeCodegConst) +
      ((shortDirections cutoff0).card : ℝ) * shortFactorCap ^ ((shortDirections cutoff0).card + 1) *
        (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3))) *
      plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)
  have hnum_le : ∀ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
      IsOpenExceptLine v d (st.raw : Set Point) w →
      certifiedVertexCap * exceptionalDrawMean (sc₀ n) r st w +
        certifiedShortProductExceptError n r st w d (fun _ => δ_val) ≤ E_main + E_sec := by
    intro w hw ho
    have hwL : w ∈ lineVertices plan.grid v d := by
      simp only [lineVertices, Finset.mem_filter, Finset.mem_inter] at hw ⊢
      exact ⟨hw.1.1, hw.2⟩
    have hwOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) w :=
      (isOpen_iff_isOpenExceptLine hs_sub hcard hwL).mpr ho
    have hex : exceptionalDrawMean (sc₀ n) r st w ≤
        (1 + activeCodegConst) * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
      have h1 := exceptionalDrawMean_le plan r st w hpmax_nn
        (by rw [schedule_certifiedPlan_eq]; exact hcap_p) hinc_nn (fun z => (hlong_p z).le)
      rw [schedule_certifiedPlan_eq n, certifiedPlan_rectangle_eq n r] at h1
      have hoff_w := hoff r hrR st hreach hst w (hw_act_of_mem w hw) hwOpen
      have hp_le : pmax ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
        have hnn : 0 ≤ plan.increment r * (n : ℝ) ^ (-eta0 / 5) :=
          mul_nonneg hinc_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        calc
          pmax ≤ plan.increment r * (n : ℝ) ^ (-eta0 / 5) := mul_le_mul_of_nonneg_left hpow_le hinc_nn
          _ ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by nlinarith
      have hq_le : plan.increment r ^ 2 * offDiagPairMass (sc₀ n) r st w ((sc₀ n).rectangle r) ≤
          activeCodegConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
        calc
          plan.increment r ^ 2 * offDiagPairMass (sc₀ n) r st w ((sc₀ n).rectangle r)
            ≤ plan.increment r ^ 2 * (activeCodegConst * (1 + Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hoff_w (sq_nonneg _)
          _ = (plan.increment r * plan.increment r) * (activeCodegConst * (1 + Real.log (n : ℝ))) := by rw [sq]
          _ ≤ (plan.increment r * (n : ℝ) ^ (-eta0 / 5)) * (activeCodegConst * (1 + Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinc_le hinc_nn)
                  (mul_nonneg activeCodegConst_nonneg (by linarith))
          _ = _ := by ring
      linarith [h1, hp_le, hq_le]
    have hprod_err : certifiedShortProductExceptError n r st w d (fun _ => δ_val) ≤
        E_main +
        ((shortDirections cutoff0).card : ℝ) * shortFactorCap ^ ((shortDirections cutoff0).card + 1) *
          (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3)) *
          plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
      unfold certifiedShortProductExceptError
      have hterm : ∀ d' ∈ (shortDirections cutoff0).erase d,
          shortFactorError plan r st w d' δ_val ≤
            shortFactorCap *
              ((2 + UShort) * (2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r) +
                (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3)) *
                  plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)) := by
        intro d' hd'
        have hd'_mem := Finset.mem_of_mem_erase hd'
        obtain ⟨hsize', hprim', hor'⟩ := mem_shortDirections_iff.mp hd'_mem
        unfold shortFactorError
        refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans one_le_shortFactorCap)
        have hvu : clock (load plan w d' (r + 1)) - clock (load plan w d' r) ≤ UShort := by
          have hU := certifiedPlan_clock_le_U (t := r + 1) hcut_n w d' hsize' hprim' hor'
          have h0 := clock_nonneg (load plan w d' r)
          linarith
        have hload_step : shortLoadStep plan r w d' ≤ 2 * plan.increment r := by
          unfold shortLoadStep
          have hdiv := lineVertices_rect_card_div_le_two hn1 hcut_n (plan.rectangle r) w d' hd'_mem
          have hpg : plan.grid = RawNibbleTarget.grid n := certifiedPlan_grid_eq n
          have hps : plan.side = n := certifiedPlan_side_eq n
          rw [hpg, hps, mul_div_assoc]
          exact (mul_le_mul_of_nonneg_left hdiv hinc_nn).trans_eq (by ring)
        have hload_nn : 0 ≤ shortLoadStep plan r w d' := by
          unfold shortLoadStep; positivity
        have hload_sq : shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3 ≤
            (4 / cShortGap ^ 3) * plan.increment r * (n : ℝ) ^ (-eta0 / 5) := by
          have hsq : shortLoadStep plan r w d' ^ 2 ≤ 4 * plan.increment r ^ 2 := by
            have := pow_le_pow_left₀ hload_nn hload_step 2; linarith
          have hsq2 : 4 * plan.increment r ^ 2 ≤ 4 * plan.increment r * (n : ℝ) ^ (-eta0 / 5) := by
            rw [sq]; nlinarith [mul_le_mul_of_nonneg_left hinc_le hinc_nn]
          have hpos : 0 < cShortGap ^ 3 := pow_pos cShortGap_pos 3
          calc
            shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3
              ≤ (4 * plan.increment r * (n : ℝ) ^ (-eta0 / 5)) / cShortGap ^ 3 :=
                  div_le_div_of_nonneg_right (hsq.trans hsq2) hpos.le
            _ = _ := by ring
        have hsm_le : shortSampleMass plan r st w d' ≤ (4 * Real.exp UShort + 1) * plan.increment r := by
          have hδw := hδ_bound w hw ho d' hd'
          have hpsi_lo : Real.exp (-UShort) ≤ Bench.Tier1ODE.psi (clock (load plan w d' r)) := by
            have hU := certifiedPlan_clock_le_U (t := r) hcut_n w d' hsize' hprim' hor'
            have hc0 := clock_nonneg (load plan w d' r)
            calc
              Real.exp (-UShort) ≤ Real.exp (-(clock (load plan w d' r))) :=
                Real.exp_le_exp.mpr (neg_le_neg hU)
              _ ≤ Bench.Tier1ODE.psi (clock (load plan w d' r)) := by
                unfold Bench.Tier1ODE.psi
                simpa only [one_mul] using mul_le_mul_of_nonneg_right
                  (show (1 : ℝ) ≤ 1 + clock (load plan w d' r) by linarith) (Real.exp_nonneg _)
          have hpsi_pos : 0 < Bench.Tier1ODE.psi (clock (load plan w d' r)) :=
            (Real.exp_pos _).trans_le hpsi_lo
          have hinv : (Bench.Tier1ODE.psi (clock (load plan w d' r)))⁻¹ ≤ Real.exp UShort := by
            rw [inv_le_comm₀ hpsi_pos (Real.exp_pos UShort)]; simpa [Real.exp_neg] using hpsi_lo
          have hdiv_le : shortLoadStep plan r w d' / Bench.Tier1ODE.psi (clock (load plan w d' r)) ≤
              2 * Real.exp UShort * plan.increment r := by
            rw [div_eq_mul_inv]
            calc
              shortLoadStep plan r w d' * (Bench.Tier1ODE.psi (clock (load plan w d' r)))⁻¹
                ≤ (2 * plan.increment r) * Real.exp UShort :=
                    mul_le_mul hload_step hinv (inv_nonneg.mpr hpsi_pos.le) (by linarith)
              _ = _ := by ring
          have hδ_le : δ_val ≤ (2 * Real.exp UShort + 1) * plan.increment r := by
            have hg1 : g3ShortErrCoeff n r ≤ 1 := g3ShortErrCoeff_le_one n r
            have hp1 : pmax ≤ plan.increment r := by
              have hpow1 : (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
              simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow1 hinc_nn
            dsimp only [δ_val]
            have hnn : 0 ≤ 2 * Real.exp UShort * plan.increment r := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hg1 hnn, hp1]
          linarith [(abs_le.mp hδw).2, hdiv_le, hδ_le]
        have hsm_nn : 0 ≤ shortSampleMass plan r st w d' := by
          unfold shortSampleMass
          exact Finset.sum_nonneg fun z _ => roundProbs_nonneg _ _ _
            (by rw [schedule_certifiedPlan_eq, ← certifiedPlan_increment_eq]; exact hinc_nn)
            (fun x => schedule_shortSurvival_nonneg plan r x) (fun x => (hlong_p x).le) z
        have hsm_sq : 2 * shortSampleMass plan r st w d' ^ 2 ≤
            2 * (4 * Real.exp UShort + 1) ^ 2 * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
          have hsq := pow_le_pow_left₀ hsm_nn hsm_le 2
          have h1 : 2 * shortSampleMass plan r st w d' ^ 2 ≤
              2 * (4 * Real.exp UShort + 1) ^ 2 * plan.increment r ^ 2 := by
            rw [mul_pow] at hsq; linarith
          have h2 : plan.increment r ^ 2 ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
            rw [sq]
            have hstep1 := mul_le_mul_of_nonneg_left hinc_le hinc_nn
            have hnn : 0 ≤ plan.increment r * (n : ℝ) ^ (-eta0 / 5) :=
              mul_nonneg hinc_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _)
            nlinarith
          exact h1.trans (by
            have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (4 * Real.exp UShort + 1) ^ 2 by positivity)
            linarith)
        have hδ_pos : 0 ≤ δ_val + shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3 := by
          have h1 : 0 ≤ δ_val := add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _)) hinc_nn) (g3ShortErrCoeff_nonneg n r)) hpmax_nn
          have h2 : 0 ≤ shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg cShortGap_pos.le 3)
          linarith
        have hfac : (2 + (clock (load plan w d' (r + 1)) - clock (load plan w d' r))) *
            (δ_val + shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3) ≤
            (2 + UShort) * (2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
              (1 + 4 / cShortGap ^ 3) * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)) := by
          have h1 := mul_le_mul_of_nonneg_right (show 2 + (clock (load plan w d' (r + 1)) - clock (load plan w d' r)) ≤ 2 + UShort by linarith) hδ_pos
          have hp_le : pmax ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
            have hnn : 0 ≤ plan.increment r * (n : ℝ) ^ (-eta0 / 5) :=
              mul_nonneg hinc_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _)
            calc
              pmax ≤ plan.increment r * (n : ℝ) ^ (-eta0 / 5) := mul_le_mul_of_nonneg_left hpow_le hinc_nn
              _ ≤ _ := by nlinarith
          have hls_le : shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3 ≤
              (4 / cShortGap ^ 3) * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
            have hnn : 0 ≤ (4 / cShortGap ^ 3) * plan.increment r * (n : ℝ) ^ (-eta0 / 5) := by
              have := cShortGap_pos; positivity
            nlinarith [hload_sq]
          have hsum_in : δ_val + shortLoadStep plan r w d' ^ 2 / cShortGap ^ 3 ≤
              2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r +
                (1 + 4 / cShortGap ^ 3) * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
            dsimp only [δ_val]; linarith
          exact h1.trans (mul_le_mul_of_nonneg_left hsum_in (by linarith [UShort_nonneg]))
        linarith [hsm_sq, hfac]
      have hsum_e := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_e
      have hcard_er : (((shortDirections cutoff0).erase d).card : ℝ) ≤ ((shortDirections cutoff0).card : ℝ) := by
        exact_mod_cast Finset.card_erase_le
      have hrhs_nn : 0 ≤ shortFactorCap *
          ((2 + UShort) * (2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r) +
            (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3)) *
              plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)) := by
        have h1 := one_le_shortFactorCap
        have h2 := UShort_nonneg
        have h3 := g3ShortErrCoeff_nonneg n r
        have h4 := cShortGap_pos
        positivity
      have hmul := mul_le_mul_of_nonneg_left
        (hsum_e.trans (mul_le_mul_of_nonneg_right hcard_er hrhs_nn))
        (pow_nonneg (zero_le_one.trans one_le_shortFactorCap) (shortDirections cutoff0).card)
      refine hmul.trans_eq ?_
      dsimp only [E_main]
      have hid : ∀ (k : ℕ) (D q u x y z w t : ℝ),
          q ^ k * (D * (q * (u * x + y * z * w * t))) =
            D * q ^ (k + 1) * u * x + D * q ^ (k + 1) * y * z * w * t := by
        intro k D q u x y z w t
        rw [pow_succ q k]; ring
      exact hid (shortDirections cutoff0).card
        ((shortDirections cutoff0).card : ℝ) shortFactorCap
        (2 + UShort) (2 * Real.exp UShort * plan.increment r * g3ShortErrCoeff n r)
        (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3))
        (plan.increment r) (1 + Real.log (n : ℝ)) ((n : ℝ) ^ (-eta0 / 5))
    have hcap_nn : 0 ≤ certifiedVertexCap := by
      unfold certifiedVertexCap
      exact mul_nonneg zero_le_two (pow_nonneg (zero_le_one.trans one_le_shortFactorCap) _)
    have h1 := mul_le_mul_of_nonneg_left hex hcap_nn
    have hsec_split : E_sec =
        certifiedVertexCap * ((1 + activeCodegConst) * plan.increment r * (1 + Real.log (n : ℝ)) *
          (n : ℝ) ^ (-eta0 / 5)) +
        ((shortDirections cutoff0).card : ℝ) * shortFactorCap ^ ((shortDirections cutoff0).card + 1) *
          (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3)) *
          plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
      dsimp only [E_sec]
      generalize shortFactorCap ^ ((shortDirections cutoff0).card + 1) = p1
      ring
    rw [hsec_split]
    exact (add_le_add h1 hprod_err).trans_eq (by rw [← add_assoc, add_comm _ E_main, add_assoc])
  have hsum_obs : (Bench.Tier1ODE.psi (clock (load plan v d r)) / (plan.side : ℝ)) *
      (∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
        if IsOpenExceptLine v d (st.raw : Set Point) w then
          (certifiedVertexCap * exceptionalDrawMean (sc₀ n) r st w +
            certifiedShortProductExceptError n r st w d (fun _ => δ_val)) / compensator (sc₀ n) r st w
        else 0) ≤
      ((E_main + E_sec) * (1 + UShort) ^ (shortDirections cutoff0).card) *
        shortLineObservable plan r m st v d := by
    have hpref_nn : 0 ≤ Bench.Tier1ODE.psi (clock (load plan v d r)) / (plan.side : ℝ) :=
      div_nonneg (psi_pos (clock_nonneg _)).le (Nat.cast_nonneg _)
    have hE_nn : 0 ≤ E_main + E_sec := by
      have hcap0 : 0 ≤ shortFactorCap := zero_le_one.trans one_le_shortFactorCap
      have hU := UShort_nonneg
      have h3 := g3ShortErrCoeff_nonneg n r
      have h4 := cShortGap_pos
      have h5 := activeCodegConst_nonneg
      have h6 : 0 ≤ certifiedVertexCap := by
        unfold certifiedVertexCap; exact mul_nonneg zero_le_two (pow_nonneg hcap0 _)
      have hp1 : 0 ≤ shortFactorCap ^ ((shortDirections cutoff0).card + 1) := pow_nonneg hcap0 _
      have hEm : 0 ≤ E_main := by
        dsimp only [E_main]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp1) (by linarith))
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _)) hinc_nn) h3)
      have hEs : 0 ≤ E_sec := by
        dsimp only [E_sec]
        refine mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg ?_ ?_) hinc_nn) (by linarith))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        · exact mul_nonneg h6 (by linarith)
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp1) (by positivity)
      exact add_nonneg hEm hEs
    have hinner : (∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
        if IsOpenExceptLine v d (st.raw : Set Point) w then
          (certifiedVertexCap * exceptionalDrawMean (sc₀ n) r st w +
            certifiedShortProductExceptError n r st w d (fun _ => δ_val)) / compensator (sc₀ n) r st w
        else 0) ≤
        ((E_main + E_sec) * (1 + UShort) ^ (shortDirections cutoff0).card) *
          ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
            if IsOpenExceptLine v d (st.raw : Set Point) w then
              vertexHarmonicExcept plan st.raw r m w d / compensator (sc₀ n) r st w
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      by_cases ho : IsOpenExceptLine v d (st.raw : Set Point) w
      · rw [ite_eq_left ho, ite_eq_left ho]
        have hcomp_pos : 0 < compensator (sc₀ n) r st w := by
          rw [← schedule_certifiedPlan_eq n]; unfold compensator; rw [schedule_shortSurvival_eq]
          exact mul_pos (shortWeight_pos plan r w) (hlong_p w)
        have hvw : detFromLine v d w = 0 := (Finset.mem_filter.mp hw).2
        have hlt2 : ∀ d' ∈ (shortDirections cutoff0).erase d, (lineSupport st.raw w d').card < 2 :=
          fun d' hd' => lineSupport_card_lt_two_of_isOpenExceptLine plan st.raw
            (by rwa [certifiedPlan_cutoff]) ho hvw (by rwa [certifiedPlan_cutoff])
        have hlo := (certified_vertexHarmonicExcept_bounds hcut_n (Nat.le_of_lt hrm) st w d hlt2).1
        have h1_le : 1 ≤ (1 + UShort) ^ (shortDirections cutoff0).card *
            vertexHarmonicExcept plan st.raw r m w d := by
          unfold certifiedHarmonicLower at hlo
          have hpos_p : 0 < (1 + UShort) ^ (shortDirections cutoff0).card :=
            pow_pos (by linarith [UShort_nonneg]) _
          have := mul_le_mul_of_nonneg_left hlo hpos_p.le
          rwa [mul_inv_cancel₀ hpos_p.ne'] at this
        have hnum := hnum_le w hw ho
        calc
          (certifiedVertexCap * exceptionalDrawMean (sc₀ n) r st w +
              certifiedShortProductExceptError n r st w d (fun _ => δ_val)) / compensator (sc₀ n) r st w
            ≤ (E_main + E_sec) / compensator (sc₀ n) r st w :=
                div_le_div_of_nonneg_right hnum hcomp_pos.le
          _ ≤ ((E_main + E_sec) * ((1 + UShort) ^ (shortDirections cutoff0).card *
                vertexHarmonicExcept plan st.raw r m w d)) / compensator (sc₀ n) r st w :=
                div_le_div_of_nonneg_right (le_mul_of_one_le_right hE_nn h1_le) hcomp_pos.le
          _ = _ := by rw [← mul_assoc, mul_div_assoc]
      · simp [ho]
    calc
      _ ≤ (Bench.Tier1ODE.psi (clock (load plan v d r)) / (plan.side : ℝ)) *
            (((E_main + E_sec) * (1 + UShort) ^ (shortDirections cutoff0).card) *
              ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
                if IsOpenExceptLine v d (st.raw : Set Point) w then
                  vertexHarmonicExcept plan st.raw r m w d / compensator (sc₀ n) r st w
                else 0) := mul_le_mul_of_nonneg_left hinner hpref_nn
      _ = _ := by
          unfold shortLineObservable
          rw [schedule_certifiedPlan_eq n, mul_left_comm]
  refine hstep.trans (hsum_obs.trans ?_)
  have hobs_nn : 0 ≤ shortLineObservable plan r m st v d :=
    shortLineObservable_nonneg hcut_n r m st v d (Nat.le_of_lt hrm)
      (fun w => (hlong_p w).le)
  refine mul_le_mul_of_nonneg_right ?_ hobs_nn
  have hmain_eq : E_main * (1 + UShort) ^ (shortDirections cutoff0).card =
      (1 / 8) * g3ShortGronwallConst * plan.increment r * g3ShortErrCoeff n r := by
    dsimp only [E_main]
    unfold g3ShortGronwallConst shortFactorCap
    have hid : ∀ (D pF u e inc err pU : ℝ),
        D * pF * u * (e * inc * err) * pU =
          (1 / 8) * (8 * D * pF * u * e * pU) * inc * err :=
      fun _ _ _ _ _ _ _ => by ring
    exact hid ((shortDirections cutoff0).card : ℝ)
      (((1 + UShort) * Real.exp UShort) ^ ((shortDirections cutoff0).card + 1))
      (2 + UShort) (2 * Real.exp UShort) (plan.increment r) (g3ShortErrCoeff n r)
      ((1 + UShort) ^ (shortDirections cutoff0).card)
  have hsec_eq : E_sec * (1 + UShort) ^ (shortDirections cutoff0).card =
      shortSecConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
    dsimp only [E_sec]
    unfold shortSecConst
    have hid : ∀ (C pU inc l p : ℝ),
        C * inc * l * p * pU = (pU * C) * inc * l * p :=
      fun _ _ _ _ _ => by ring
    exact hid _ ((1 + UShort) ^ (shortDirections cutoff0).card)
      (plan.increment r) (1 + Real.log (n : ℝ)) ((n : ℝ) ^ (-eta0 / 5))
  have hmain_nn : 0 ≤ g3ShortGronwallConst * plan.increment r * g3ShortErrCoeff n r :=
    mul_nonneg (mul_nonneg g3ShortGronwallConst_nonneg hinc_nn) (g3ShortErrCoeff_nonneg n r)
  rw [add_mul, hmain_eq, hsec_eq]
  refine add_le_add ?_ le_rfl
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (show (1 / 8 : ℝ) ≤ 1 / 4 by norm_num) hmain_nn

/-- **Part 1 Finale (Gronwall Absorption)**: Whenever `obs r ≤ 2 * M_ref` for all `r < m`
(with `m ≤ R₀ n`), summing the step-drift upper bounds absorbs the total accumulated
conditional drift into `(1 / 2) * g3ShortErrCoeff n m * M_ref`. -/
theorem accumulated_shortLine_drift_le_half :
    ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ), m ≤ R₀ n →
      ∀ (M_ref : ℝ), 0 ≤ M_ref →
      ∀ (drift : ℕ → ℝ),
        (∀ r < m, |drift r| ≤
          ((1 / 4) * g3ShortGronwallConst * (certifiedPlan cutoff0 eta0 n).increment r *
              g3ShortErrCoeff n r +
            shortSecConst * (certifiedPlan cutoff0 eta0 n).increment r *
              (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)) * (2 * M_ref)) →
        (∑ r ∈ Finset.range m, |drift r|) ≤ (1 / 2) * g3ShortErrCoeff n m * M_ref := by
  have hsec_lim : Tendsto (fun n : ℕ =>
      2 * shortSecConst * B0 * (1 + Real.log (n : ℝ)) *
        (n : ℝ) ^ (-(eta0 / 20))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(eta0 / 20))) atTop (𝓝 0) :=
      tendsto_natCast_rpow_neg_atTop (by norm_num [eta0])
    have h1 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 1 * (n : ℝ) ^ (-(eta0 / 20))) atTop (𝓝 0) :=
      tendsto_log_pow_mul_rpow_neg_atTop 1 (by norm_num [eta0])
    have hs := (h0.add h1).const_mul (2 * shortSecConst * B0)
    rw [add_zero, mul_zero] at hs
    refine hs.congr fun n => ?_
    rw [pow_one]; ring
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_g3ShortErrCoeff_eq,
    hsec_lim.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with
    n hn1 herr_eq hsec_half
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  intro m _ M_ref hM drift hdrift
  have hsum1 : (∑ r ∈ Finset.range m, |drift r|) ≤
      (1 / 2) * M_ref * (∑ r ∈ Finset.range m,
        g3ShortGronwallConst * (certifiedPlan cutoff0 eta0 n).increment r * g3ShortErrCoeff n r) +
      (2 * shortSecConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) * M_ref) *
        (∑ r ∈ Finset.range m, (certifiedPlan cutoff0 eta0 n).increment r) := by
    calc
      (∑ r ∈ Finset.range m, |drift r|)
        ≤ ∑ r ∈ Finset.range m,
            (((1 / 4) * g3ShortGronwallConst * (certifiedPlan cutoff0 eta0 n).increment r *
                g3ShortErrCoeff n r +
              shortSecConst * (certifiedPlan cutoff0 eta0 n).increment r *
                (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)) * (2 * M_ref)) :=
          Finset.sum_le_sum fun r hr => hdrift r (Finset.mem_range.mp hr)
      _ = (∑ r ∈ Finset.range m,
            (1 / 2) * M_ref *
              (g3ShortGronwallConst * (certifiedPlan cutoff0 eta0 n).increment r * g3ShortErrCoeff n r)) +
          (∑ r ∈ Finset.range m,
            (2 * shortSecConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) * M_ref) *
              (certifiedPlan cutoff0 eta0 n).increment r) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hgron : (∑ r ∈ Finset.range m,
      g3ShortGronwallConst * (certifiedPlan cutoff0 eta0 n).increment r * g3ShortErrCoeff n r) ≤
      g3ShortErrCoeff n m - (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) := by
    have hrew : (∑ r ∈ Finset.range m,
        g3ShortGronwallConst * (certifiedPlan cutoff0 eta0 n).increment r * g3ShortErrCoeff n r) =
        (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) *
          ∑ r ∈ Finset.range m,
            g3ShortGronwallConst * (certifiedPlan cutoff0 eta0 n).increment r *
              Real.exp (g3ShortGronwallConst *
                ∑ j ∈ Finset.range r, (certifiedPlan cutoff0 eta0 n).increment j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [herr_eq r]; ring
    rw [hrew, herr_eq m]
    have htel := gronwall_exp_sum_le g3ShortGronwallConst_nonneg
      (fun j => (certifiedPlan cutoff0 eta0 n).increment j) (certified_increment_nonneg n) m
    calc
      _ ≤ (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) *
            (Real.exp (g3ShortGronwallConst *
              ∑ j ∈ Finset.range m, (certifiedPlan cutoff0 eta0 n).increment j) - 1) :=
          mul_le_mul_of_nonneg_left htel (Real.rpow_nonneg hn_pos.le _)
      _ = _ := by ring
  have hB0 : ∑ r ∈ Finset.range m, (certifiedPlan cutoff0 eta0 n).increment r ≤ B0 := by
    simpa only [certifiedPlan_increment_eq] using certifiedSchedule_prefix_increment_le_B0 n m hn1
  have hsec_bound : (2 * shortSecConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) * M_ref) *
      (∑ r ∈ Finset.range m, (certifiedPlan cutoff0 eta0 n).increment r) ≤
      (1 / 2) * (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * M_ref := by
    have hcoef_nn : 0 ≤ 2 * shortSecConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) * M_ref := by
      have := shortSecConst_nonneg
      have := Real.log_nonneg hnR
      positivity
    calc
      _ ≤ (2 * shortSecConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) * M_ref) * B0 :=
          mul_le_mul_of_nonneg_left hB0 hcoef_nn
      _ = (2 * shortSecConst * B0 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 20))) *
            ((n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * M_ref) := by
          have hpow : (n : ℝ) ^ (-eta0 / 5) =
              (n : ℝ) ^ (-(eta0 / 20)) * (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          rw [hpow]; ring
      _ ≤ (1 / 2) * ((n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * M_ref) :=
          mul_le_mul_of_nonneg_right hsec_half (mul_nonneg (Real.rpow_nonneg hn_pos.le _) hM)
      _ = _ := by ring
  have h1 := mul_le_mul_of_nonneg_left hgron (by positivity : 0 ≤ (1 / 2) * M_ref)
  linarith [hsum1, h1, hsec_bound]

end DriftAndGronwall

end NibbleG3shortFreedman
