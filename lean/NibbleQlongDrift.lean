import NibbleG3shortFreedman
import NibbleG4OverlapDrift

/-! Part 1 (`DriftAndGronwall`) of the unconditional `Comp.qlong` closure:
    1. Packages `longPairObservable` = `twoHorizonLongWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) r t h₂ st v i j`,
       its initial bound `≤ 16 * (1 + log n)`, and `longRatio_ne_zero_of_sampling_le_half`.
    2. Bounds the `pairDriftCost` geometric caps on `GoodPrefix`:
       - long-line `hittingWeight` via `G2line` (`P_g2line`),
       - off-line overlap cardinality via `Yov` (`P_yov`) + `Cq` (`P_cq`) + short-short intersections,
       - short-product drift via `shortSampleMass_abs_sub_le_of_P`.
    3. Delivers the one-step conditional drift bound `longPairObservable_step_drift_le` and
       the accumulated drift bound `accumulated_longPair_drift_le_quarter`. -/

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
open NibbleAsymptoticRates NibbleReplayHistory NibbleG1aEventOne
open NibbleOverlapFactors
open NibbleCertifiedG4MedClosure NibbleG1G2OverlapClosure NibbleYovG2LineClosure
open NibbleLongHarmonicObservables NibbleClockHorizonClosure NibbleShortSurvivalClosure
open NibblePhiBounds NibbleMedDirectionBudget
open NibbleG4RoundDrift NibbleG4PredictableStep NibbleG4CertifiedRoundDrift
open NibbleG4OverlapDrift NibbleG4FreedmanRates NibbleFreedmanFirstFailure
open NibbleGammaSystem NibbleGammaPairBounds NibbleReplayBridge NibbleRoundDriftProbability
open NibbleGammaEventOne NibbleClockHorizonClosure NibbleDirectionIndependence
open NibbleP1DirectionSplit NibbleRound0Codegree
open NibbleCertifiedActiveCountClosure NibbleG3shortClosure NibbleG3shortFreedman
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleQlongDrift

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

private theorem certifiedPlan_cutoff (n : ℕ) : (certifiedPlan cutoff0 eta0 n).cutoff = cutoff0 := rfl

private theorem certifiedVertexCap_nonneg : 0 ≤ certifiedVertexCap := by
  unfold certifiedVertexCap
  exact mul_nonneg zero_le_two (pow_nonneg (zero_le_one.trans one_le_shortFactorCap) _)

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst

section LongPairObservableAndHelpers

/-- The two-horizon long-line pair observable tracked across rounds `r ≤ t` for `Qlong n t`. -/
noncomputable def longPairObservable (n t : ℕ) (v : Point) (i j h₂ : ℕ)
    (r : ℕ) (st : State) : ℝ :=
  twoHorizonLongWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) r t h₂ st v i j

theorem longPairObservable_initial (n t : ℕ) (v : Point) (i j h₂ : ℕ) :
    longPairObservable n t v i j h₂ 0 initial =
      discreteLongPairWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) v i j :=
  twoHorizonLongWeight_initial _ _ _ _ _ _ _

theorem longPairObservable_nonneg {n t : ℕ} (hn : cutoff0 ≤ n) {r : ℕ} (hrt : r ≤ t)
    {h₂ : ℕ} (hth : t ≤ h₂) (st : State) (v : Point) (i j : ℕ)
    (hlong : ∀ w, 0 ≤ st.longSurvival w) :
    0 ≤ longPairObservable n t v i j h₂ r st := by
  unfold longPairObservable twoHorizonLongWeight
  refine Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun p hp => ?_
  have hopen := (Finset.mem_filter.mp hp).2
  have hb1 := (certified_vertexHarmonic_bounds hn hrt st p.1 hopen.1).1
  have hb2 := (certified_vertexHarmonic_bounds hn (hrt.trans hth) st p.2 hopen.2).1
  have hv1 : 0 ≤ vertexHarmonic (certifiedPlan cutoff0 eta0 n) st.raw r t p.1 :=
    certifiedHarmonicLower_pos.le.trans hb1
  have hv2 : 0 ≤ vertexHarmonic (certifiedPlan cutoff0 eta0 n) st.raw r h₂ p.2 :=
    certifiedHarmonicLower_pos.le.trans hb2
  have hs1 : 0 ≤ (schedule (certifiedPlan cutoff0 eta0 n)).shortSurvival r p.1 :=
    schedule_shortSurvival_nonneg _ _ _
  have hs2 : 0 ≤ (schedule (certifiedPlan cutoff0 eta0 n)).shortSurvival r p.2 :=
    schedule_shortSurvival_nonneg _ _ _
  have hden : 0 ≤ ((certifiedPlan cutoff0 eta0 n).side : ℝ) ^ 2 *
      compensator (schedule (certifiedPlan cutoff0 eta0 n)) r st p.1 *
      compensator (schedule (certifiedPlan cutoff0 eta0 n)) r st p.2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hs1 (hlong p.1))) (mul_nonneg hs2 (hlong p.2))
  exact div_nonneg (mul_nonneg hv1 hv2) hden

theorem discreteLongPairWeight_le_16_qlong {n : ℕ} (hn1 : 1 ≤ n) (haStar : aStar0 n ≤ n)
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

theorem longRatio_ne_zero_of_sampling_le_half {n r : ℕ} {st : State}
    (hsamp : ∀ z : (sc₀ n).grid, sampling (sc₀ n) r st z.val ≤ 1 / 2) :
    ∀ z : Point, longRatio (certifiedPlan cutoff0 eta0 n) r st z ≠ 0 := by
  intro z
  unfold longRatio survivalProduct
  rw [schedule_certifiedPlan_eq n]
  refine Finset.prod_ne_zero_iff.mpr fun u _ => ?_
  have hle : sampling (sc₀ n) r st u.val ≤ 1 / 2 := hsamp u
  linarith

theorem roundLinePairs_mem_activeVertices {n r t i j : ℕ} (hr : r ≤ t) (hti : t ≤ i) (htj : t ≤ j)
    {v d : Point} {p : Point × Point}
    (hp : p ∈ roundLinePairs (certifiedPlan cutoff0 eta0 n) v d i j) :
    p.1 ∈ activeVertices n r ∧ p.2 ∈ activeVertices n r ∧
      p.1 ∈ RawNibbleTarget.grid n ∧ p.2 ∈ RawNibbleTarget.grid n ∧ p.1 ≠ p.2 := by
  obtain ⟨hp12, _, _, hne⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
  have hp1_inter := (Finset.mem_filter.mp hp1).1
  have hp2_inter := (Finset.mem_filter.mp hp2).1
  obtain ⟨hp1G, hp1R⟩ := Finset.mem_inter.mp hp1_inter
  obtain ⟨hp2G, hp2R⟩ := Finset.mem_inter.mp hp2_inter
  rw [certifiedPlan_grid_eq] at hp1G hp2G
  rw [certifiedPlan_rectangle_eq] at hp1R hp2R
  have hact1 : p.1 ∈ activeVertices n r :=
    activeVertices_anti (hr.trans hti) (rectangle_subset_activeVertices n i hp1R)
  have hact2 : p.2 ∈ activeVertices n r :=
    activeVertices_anti (hr.trans htj) (rectangle_subset_activeVertices n j hp2R)
  exact ⟨hact1, hact2, hp1G, hp2G, hne⟩

/-- Active-vertex variant of `NibbleG4CertifiedRoundDrift.certified_twoHorizon_relative_drift_le`:
only requires `1 / 2 ≤ longRatio` on open vertices in `activeVertices n t`, plus `longRatio ≠ 0` everywhere. -/
theorem certified_twoHorizon_relative_drift_le_active {n t h₁ h₂ : ℕ} (hn : cutoff0 ≤ n)
    (ht₁ : t + 1 ≤ h₁) (ht₂ : t + 1 ≤ h₂) (A : ℕ) (st : State)
    (center : Point) (i j : ℕ) (δ : Point → Point → ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hlong : ∀ z, 0 < st.longSurvival z)
    (hR_ne : ∀ z, longRatio (certifiedPlan cutoff0 eta0 n) t st z ≠ 0)
    (hR_act : ∀ z, z ∈ activeVertices n t → OpenFlipWitness.IsOpen (st.raw : Set Point) z →
      1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) t st z)
    (hSub : let plan := certifiedPlan cutoff0 eta0 n
      ∀ d ∈ (shortDirections plan.side).filter (fun d => A < directionSize d),
        ∀ p ∈ roundLinePairs plan center d i j,
          p.1 ∈ activeVertices n t ∧ p.2 ∈ activeVertices n t)
    (hδ : ∀ z, z ∈ activeVertices n t → OpenFlipWitness.IsOpen (st.raw : Set Point) z →
      ∀ d ∈ shortDirections cutoff0,
        let plan := certifiedPlan cutoff0 eta0 n
        |shortSampleMass plan t st z d - shortLoadStep plan t z d / psi (clock (load plan z d t))| ≤ δ z d)
    (hCost : let plan := certifiedPlan cutoff0 eta0 n
      ∀ d ∈ (shortDirections plan.side).filter (fun d => A < directionSize d),
        ∀ p ∈ roundLinePairs plan center d i j,
          OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 → OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 →
          pairDriftCost plan t st p.1 p.2 certifiedVertexCap
            (certifiedShortProductError n t st p.1 (δ p.1))
            (certifiedShortProductError n t st p.2 (δ p.2)) ≤ μ) :
    let plan := certifiedPlan cutoff0 eta0 n
    |expectationFrom (schedule plan) (fun out => twoHorizonLongWeight plan A (t + 1) h₁ h₂ out center i j)
        1 t st - twoHorizonLongWeight plan A t h₁ h₂ st center i j| ≤
      (μ / certifiedHarmonicLower ^ 2) * twoHorizonLongWeight plan A t h₁ h₂ st center i j := by
  classical
  intro plan
  let sc := schedule plan
  let D := (shortDirections plan.side).filter (fun d => A < directionSize d)
  let P := fun d => (roundLinePairs plan center d i j).filter fun p =>
    OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧ OpenFlipWitness.IsOpen (st.raw : Set Point) p.2
  let E (z : Point) := certifiedShortProductError n t st z (δ z)
  let pLaw := roundProbs sc t st
  let A' (p : Point × Point) (bits : sc.grid → Bool) :=
    actualVertex plan t h₁ st p.1 bits * actualVertex plan t h₂ st p.2 bits
  let H' (p : Point × Point) := vertexHarmonic plan st.raw t h₁ p.1 * vertexHarmonic plan st.raw t h₂ p.2
  let w' (p : Point × Point) := pairDenominator plan t st p.1 p.2
  have hside : 0 < plan.side := by
    rw [certifiedPlan_side_eq]
    exact (show 0 < cutoff0 by norm_num [cutoff0]).trans_le hn
  have hinc : 0 ≤ plan.increment t := certified_increment_nonneg n t
  have hden_pos : ∀ x y, 0 < pairDenominator plan t st x y := fun x y =>
    mul_pos (mul_pos (pow_pos (by exact_mod_cast hside : (0 : ℝ) < plan.side) 2)
      (mul_pos (by rw [schedule_shortSurvival_eq]; exact shortWeight_pos plan t x) (hlong x)))
      (mul_pos (by rw [schedule_shortSurvival_eq]; exact shortWeight_pos plan t y) (hlong y))
  have hactual : ∀ x y (bits : sc.grid → Bool),
      (if OpenFlipWitness.IsOpen ((transition sc t st bits).raw : Set Point) x ∧
          OpenFlipWitness.IsOpen ((transition sc t st bits).raw : Set Point) y then
        vertexHarmonic plan (transition sc t st bits).raw (t + 1) h₁ x *
          vertexHarmonic plan (transition sc t st bits).raw (t + 1) h₂ y /
          pairDenominator plan (t + 1) (transition sc t st bits) x y else 0) =
        actualVertex plan t h₁ st x bits * actualVertex plan t h₂ st y bits /
          pairDenominator plan t st x y := by
    intro x y bits
    let out := transition sc t st bits
    have hxpos : 0 < compensator sc t st x :=
      mul_pos (by rw [schedule_shortSurvival_eq]; exact shortWeight_pos plan t x) (hlong x)
    have hypos : 0 < compensator sc t st y :=
      mul_pos (by rw [schedule_shortSurvival_eq]; exact shortWeight_pos plan t y) (hlong y)
    have hz (z : Point) : compensator sc (t + 1) out z ≠ 0 := by
      have hOut : out.longSurvival z = st.longSurvival z * longRatio plan t st z :=
        transition_longSurvival_eq_mul_survivalProduct sc t st bits z
      unfold compensator
      rw [hOut]
      exact mul_ne_zero (by rw [schedule_shortSurvival_eq]; exact (shortWeight_pos plan (t + 1) z).ne')
        (mul_ne_zero (hlong z).ne' (hR_ne z))
    have hn' : (plan.side : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hside)
    have ha (z : Point) (h : ℕ) : actualVertex plan t h st z bits =
        if OpenFlipWitness.IsOpen (out.raw : Set Point) z then vertexHarmonic plan out.raw (t + 1) h z *
          (compensator sc t st z / compensator sc (t + 1) out z) else 0 := rfl
    rw [ha x h₁, ha y h₂]
    by_cases hx : OpenFlipWitness.IsOpen (out.raw : Set Point) x
    · by_cases hy : OpenFlipWitness.IsOpen (out.raw : Set Point) y
      · rw [ite_eq_left (show OpenFlipWitness.IsOpen ((transition sc t st bits).raw : Set Point) x ∧
            OpenFlipWitness.IsOpen ((transition sc t st bits).raw : Set Point) y from ⟨hx, hy⟩),
          ite_eq_left hx, ite_eq_left hy]
        unfold pairDenominator
        have hid : ∀ (a b s c1 c2 d1 d2 : ℝ), s ≠ 0 → c1 ≠ 0 → c2 ≠ 0 → d1 ≠ 0 → d2 ≠ 0 →
            a * b / (s ^ 2 * d1 * d2) =
              a * (c1 / d1) * (b * (c2 / d2)) / (s ^ 2 * c1 * c2) := by
          intro a b s c1 c2 d1 d2 hs hc1 hc2 hd1 hd2
          field_simp [hs, hc1, hc2, hd1, hd2]
        exact hid (vertexHarmonic plan out.raw (t + 1) h₁ x)
          (vertexHarmonic plan out.raw (t + 1) h₂ y)
          (plan.side : ℝ) (compensator sc t st x) (compensator sc t st y)
          (compensator sc (t + 1) out x) (compensator sc (t + 1) out y)
          hn' hxpos.ne' hypos.ne' (hz x) (hz y)
      · rw [ite_eq_right (show ¬(OpenFlipWitness.IsOpen ((transition sc t st bits).raw : Set Point) x ∧
            OpenFlipWitness.IsOpen ((transition sc t st bits).raw : Set Point) y) from fun h => hy h.2),
          ite_eq_right hy, mul_zero, zero_div]
    · rw [ite_eq_right (show ¬(OpenFlipWitness.IsOpen ((transition sc t st bits).raw : Set Point) x ∧
          OpenFlipWitness.IsOpen ((transition sc t st bits).raw : Set Point) y) from fun h => hx h.1),
        ite_eq_right hx, zero_mul, zero_div]
  have hRound : expectationFrom sc (fun s => twoHorizonLongWeight plan A (t + 1) h₁ h₂ s center i j) 1 t st =
      ∑ d ∈ D, ∑ p ∈ P d, expect pLaw (A' p) / w' p := by
    have he (bits : sc.grid → Bool) :
        twoHorizonLongWeight plan A (t + 1) h₁ h₂ (transition sc t st bits) center i j =
          ∑ d ∈ D, ∑ p ∈ P d, A' p bits / w' p := by
      rw [show transition sc t st bits = advance sc t st (liftBits sc.grid bits) from rfl,
        twoHorizonLongWeight_advance_eq_sum]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p _ => ?_
      exact hactual p.1 p.2 bits
    change expect pLaw (fun bits =>
      twoHorizonLongWeight plan A (t + 1) h₁ h₂ (transition sc t st bits) center i j) = _
    simp only [he, expect_sum, div_eq_mul_inv, expect_mul_const]
  have hOldEq : twoHorizonLongWeight plan A t h₁ h₂ st center i j =
      ∑ d ∈ D, ∑ p ∈ P d, H' p / w' p := rfl
  have hstep_sum :
      |expectationFrom sc (fun s => twoHorizonLongWeight plan A (t + 1) h₁ h₂ s center i j) 1 t st -
        twoHorizonLongWeight plan A t h₁ h₂ st center i j| ≤
        ∑ d ∈ D, ∑ p ∈ P d, pairDriftCost plan t st p.1 p.2 certifiedVertexCap (E p.1) (E p.2) / w' p := by
    rw [hRound, hOldEq, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← sub_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    obtain ⟨hpMem, hx, hy⟩ := Finset.mem_filter.mp hp
    have hact12 := hSub d hd p hpMem
    have hw : 0 < w' p := hden_pos p.1 p.2
    rw [abs_div, abs_of_pos hw]
    refine div_le_div_of_nonneg_right ?_ hw.le
    have hsp1 := certified_shortProduct_drift_le hn ht₁ st p.1 hx (fun w => (hlong w).le) (δ p.1) (hδ p.1 hact12.1 hx)
    have hsp2 := certified_shortProduct_drift_le hn ht₂ st p.2 hy (fun w => (hlong w).le) (δ p.2) (hδ p.2 hact12.2 hy)
    exact pair_actual_drift_le plan t h₁ h₂ st p.1 p.2 hinc hlong (hR_ne p.1) (hR_ne p.2) hx hy
      (fun bits => certified_vertexProxy_range hn ht₁ st p.1 (hR_act p.1 hact12.1 hx) bits)
      (fun bits => certified_vertexProxy_range hn ht₂ st p.2 (hR_act p.2 hact12.2 hy) bits)
      ⟨certifiedHarmonicLower_pos.le.trans (certified_vertexHarmonic_bounds hn (by omega : t ≤ h₂) st p.2 hy).1,
        (certified_vertexHarmonic_bounds hn (by omega : t ≤ h₂) st p.2 hy).2⟩
      (by rw [certifiedPlan_cutoff n]; exact hsp1)
      (by rw [certifiedPlan_cutoff n]; exact hsp2)
  refine hstep_sum.trans ?_
  let a := μ / certifiedHarmonicLower ^ 2
  change (∑ d ∈ D, ∑ p ∈ P d,
    pairDriftCost plan t st p.1 p.2 certifiedVertexCap (E p.1) (E p.2) / w' p) ≤
      a * ∑ d ∈ D, ∑ p ∈ P d, H' p / w' p
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hpMem, hx, hy⟩ := Finset.mem_filter.mp hp
  have h₁' := (certified_vertexHarmonic_bounds hn (by omega : t ≤ h₁) st p.1 hx).1
  have h₂' := (certified_vertexHarmonic_bounds hn (by omega : t ≤ h₂) st p.2 hy).1
  have hprod : certifiedHarmonicLower ^ 2 ≤ H' p := by
    change certifiedHarmonicLower ^ 2 ≤
      vertexHarmonic plan st.raw t h₁ p.1 * vertexHarmonic plan st.raw t h₂ p.2
    rw [pow_two]
    exact mul_le_mul h₁' h₂' certifiedHarmonicLower_pos.le (certifiedHarmonicLower_pos.le.trans h₁')
  have ha : 0 ≤ a := div_nonneg hμ (sq_nonneg _)
  have hEq : a * certifiedHarmonicLower ^ 2 = μ :=
    div_mul_cancel₀ _ (pow_ne_zero _ certifiedHarmonicLower_pos.ne')
  have hB : pairDriftCost plan t st p.1 p.2 certifiedVertexCap (E p.1) (E p.2) ≤ a * H' p := by
    calc
      _ ≤ μ := hCost d hd p hpMem hx hy
      _ = a * certifiedHarmonicLower ^ 2 := hEq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod ha
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hB (hden_pos p.1 p.2).le

end LongPairObservableAndHelpers

section GeometricOverlapAndLineCaps

/-- Long-line hittingWeight cap for `(p.1, p.2)` in `roundLinePairs` on `P n r st`. -/
theorem longLine_hittingWeight_le_of_P {n r : ℕ} (hn1 : 1 ≤ n) {st : State} (hP : P n r st)
    {v d : Point} (hd : d ∈ (shortDirections (certifiedPlan cutoff0 eta0 n).side).filter
      (fun d => aStar0 n < directionSize d))
    {i j : ℕ} {p : Point × Point}
    (hp : p ∈ roundLinePairs (certifiedPlan cutoff0 eta0 n) v d i j) :
    hittingWeight (sc₀ n) r st ((sc₀ n).grid.filter fun z => det p.1 p.2 z = 0) ≤
      (n : ℝ) ^ (-(eta0 / 8)) := by
  obtain ⟨hp12, hp1v, hp2v, hpne⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
  have hp1_inter := (Finset.mem_filter.mp hp1).1
  have hp2_inter := (Finset.mem_filter.mp hp2).1
  have hp1G : p.1 ∈ RawNibbleTarget.grid n := by
    rw [← certifiedPlan_grid_eq n]; exact (Finset.mem_inter.mp hp1_inter).1
  have hp2G : p.2 ∈ RawNibbleTarget.grid n := by
    rw [← certifiedPlan_grid_eq n]; exact (Finset.mem_inter.mp hp2_inter).1
  have hp1_det : detFromLine v d p.1 = 0 := (Finset.mem_filter.mp hp1).2
  have hp2_det : detFromLine v d p.2 = 0 := (Finset.mem_filter.mp hp2).2
  have hd_mem := (Finset.mem_filter.mp hd).1
  rw [certifiedPlan_side_eq n] at hd_mem
  have hd_long : aStar0 n < directionSize d := (Finset.mem_filter.mp hd).2
  obtain ⟨_, hd_prim, hd_pos, _⟩ := shortDirection_data hd_mem
  have hdv : det v (pointAt v d 1) p.1 = 0 := by
    rw [← detFromLine_eq_det_pointAt_one]; exact hp1_det
  have hdv2 : det v (pointAt v d 1) p.2 = 0 := by
    rw [← detFromLine_eq_det_pointAt_one]; exact hp2_det
  have hv_ne : v ≠ pointAt v d 1 := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp [pointAt] at h1 h2
    have hd0 : d = (0, 0) := Prod.ext (by omega) (by omega)
    rw [hd0] at hd_pos
    simp [directionSize] at hd_pos
  have hss_eq : stepSize p.1 p.2 = directionSize d := by
    have hcol : detFromLine p.1 d p.2 = 0 := by
      have hdet_v : det p.1 p.2 v = 0 := by
        have := (det_collinear_trans hv_ne hpne hdv hdv2).2 (det_self_left _ _)
        unfold det at this ⊢; linear_combination this
      have hdet_1 : det p.1 p.2 (pointAt v d 1) = 0 := by
        have := (det_collinear_trans hv_ne hpne hdv hdv2).2 (det_self_right _ _)
        unfold det at this ⊢; linear_combination this
      have hsub : detFromLine p.1 d p.2 = 0 := by
        unfold det at hdet_v hdet_1; unfold detFromLine; simp only [pointAt] at hdet_1; linear_combination hdet_v - hdet_1
      exact hsub
    have hp1_ne_pt : p.1 ≠ pointAt p.1 d 1 := by
      intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp [pointAt] at h1 h2
      have hd0 : d = (0, 0) := Prod.ext (by omega) (by omega)
      rw [hd0] at hd_pos
      simp [directionSize] at hd_pos
    have hsz : stepSize p.1 (pointAt p.1 d 1) = directionSize d := by
      simp [stepSize, displacementGCD, pointAt, hd_prim]
    rw [← hsz]
    refine NibbleGammaSystem.stepSize_eq_of_det_zero hpne hp1_ne_pt ?_
    have h1 : det p.1 (pointAt p.1 d 1) p.2 = 0 := by
      rw [← detFromLine_eq_det_pointAt_one]; exact hcol
    unfold det at h1 ⊢; linear_combination -h1
  have hss_gt : aStar0 n < stepSize p.1 p.2 := by rw [hss_eq]; exact hd_long
  have hmem_chk : p ∈ NibbleConcreteG2Closure.g2Checks n :=
    Finset.mem_product.mpr ⟨hp1G, hp2G⟩
  have hcap := P_g2line hP p hmem_chk hss_gt
  have hline_eq : ((sc₀ n).grid.filter fun z => det p.1 p.2 z = 0) =
      NibbleConcreteG2Closure.g2Line n p := by
    ext z
    simp only [NibbleConcreteG2Closure.g2Line, Finset.mem_filter, sc₀_grid_eq]
  rw [hline_eq]
  exact hcap

private lemma det_eq_zero_of_two_detFromLine {v d a b : Point} (hd : d ≠ (0, 0))
    (ha : detFromLine v d a = 0) (hb : detFromLine v d b = 0) :
    det a b v = 0 := by
  unfold detFromLine at ha hb
  unfold det
  have h1 : d.1 * ((b.1 - a.1) * (v.2 - a.2) - (b.2 - a.2) * (v.1 - a.1)) = 0 := by
    linear_combination (a.1 - v.1) * hb - (b.1 - v.1) * ha
  have h2 : d.2 * ((b.1 - a.1) * (v.2 - a.2) - (b.2 - a.2) * (v.1 - a.1)) = 0 := by
    linear_combination (a.2 - v.2) * hb - (b.2 - v.2) * ha
  rcases mul_eq_zero.mp h1 with hdx | h0
  · rcases mul_eq_zero.mp h2 with hdy | h0
    · exact absurd (Prod.ext hdx hdy) hd
    · exact h0
  · exact h0

private lemma det_trans_of_ne {a b c d : Point} (hab : a ≠ b)
    (hc : det a b c = 0) (hd : det a b d = 0) :
    det c d a = 0 := by
  have hd_ne : ((b.1 - a.1, b.2 - a.2) : Point) ≠ (0, 0) := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    exact hab (Prod.ext (by omega) (by omega))
  exact det_eq_zero_of_two_detFromLine hd_ne hc hd

/-- Off-line overlap cardinality cap for `(x, y)` in `g2Checks n` with `x ≠ y` on `P n r st` or `r = 0`. -/
theorem offLineOverlap_card_le_of_P_or_zero {n r : ℕ} {st : State}
    (hst : (r = 0 ∧ st = initial) ∨ P n r st)
    (hs_sub : st.raw ⊆ (sc₀ n).grid)
    {x y : Point} (hxG : x ∈ RawNibbleTarget.grid n) (hyG : y ∈ RawNibbleTarget.grid n)
    (hne : x ≠ y) :
    ((offLineOverlap (certifiedPlan cutoff0 eta0 n) r st x y).card : ℝ) ≤
      (n : ℝ) ^ (eta0 / 2) +
        2 * ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 10) +
        ((shortDirections cutoff0).card : ℝ) ^ 2 := by
  let plan := certifiedPlan cutoff0 eta0 n
  let sc := schedule plan
  have hsc_eq : sc = sc₀ n := schedule_certifiedPlan_eq n
  have hgrid : sc.grid = RawNibbleTarget.grid n := by rw [hsc_eq, sc₀_grid_eq]
  have hplan_grid : plan.grid = RawNibbleTarget.grid n := certifiedPlan_grid_eq n
  let Sx := liftGrid sc.grid (longBlockers sc r st x)
  let Sy := liftGrid sc.grid (longBlockers sc r st y)
  let Tx := (shortDirections plan.cutoff).biUnion (candidateLineSupport plan r st x)
  let Ty := (shortDirections plan.cutoff).biUnion (candidateLineSupport plan r st y)
  have hsub : offLineOverlap plan r st x y ⊆
      ((Sx ∩ Sy).filter (fun z => det x y z.val ≠ 0)) ∪
      ((Sx ∩ Ty).filter (fun z => det x y z.val ≠ 0)) ∪
      ((Tx ∩ Sy).filter (fun z => det x y z.val ≠ 0)) ∪
      ((Tx ∩ Ty).filter (fun z => det x y z.val ≠ 0)) := by
    intro z hz
    obtain ⟨hz12, hzdet⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz12
    rcases Finset.mem_union.mp hz1 with hxL | hxS <;>
      rcases Finset.mem_union.mp hz2 with hyL | hyS
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxL, hyL⟩, hzdet⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxL, hyS⟩, hzdet⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxS, hyL⟩, hzdet⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxS, hyS⟩, hzdet⟩)
  have hcard_union : ((offLineOverlap plan r st x y).card : ℝ) ≤
      (((Sx ∩ Sy).filter (fun z => det x y z.val ≠ 0)).card : ℝ) +
      (((Sx ∩ Ty).filter (fun z => det x y z.val ≠ 0)).card : ℝ) +
      (((Tx ∩ Sy).filter (fun z => det x y z.val ≠ 0)).card : ℝ) +
      (((Tx ∩ Ty).filter (fun z => det x y z.val ≠ 0)).card : ℝ) := by
    have h1 : (offLineOverlap plan r st x y).card ≤
        ((Sx ∩ Sy).filter (fun z => det x y z.val ≠ 0)).card +
        ((Sx ∩ Ty).filter (fun z => det x y z.val ≠ 0)).card +
        ((Tx ∩ Sy).filter (fun z => det x y z.val ≠ 0)).card +
        ((Tx ∩ Ty).filter (fun z => det x y z.val ≠ 0)).card := by
      refine (Finset.card_le_card hsub).trans ?_
      exact (Finset.card_union_le _ _).trans (add_le_add
        ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl)) le_rfl)
    exact_mod_cast h1
  have hlong_long : (((Sx ∩ Sy).filter (fun z => det x y z.val ≠ 0)).card : ℝ) ≤
      (n : ℝ) ^ (eta0 / 2) := by
    rcases hst with ⟨_, rfl⟩ | hP
    · have hempty : Sx = ∅ := by
        ext z
        simp only [Sx, mem_liftGrid, longBlockers, witnesses, initial, Finset.notMem_empty,
          Finset.filter_empty, Finset.card_empty, iff_false]
        intro hz
        have := (Finset.mem_filter.mp hz).2.2.2
        omega
      rw [hempty, Finset.empty_inter, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    · have hsub_ov := offLine_longBlockers_subset_rawOverlap sc r st x y
      have hle : (((Sx ∩ Sy).filter (fun z => det x y z.val ≠ 0)).card : ℝ) ≤
          ((rawOverlap sc st x y).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_ov
      have hyov := P_yov hP (x, y) (Finset.mem_product.mpr ⟨hxG, hyG⟩) hne
      change ((rawOverlap (sc₀ n) st x y).card : ℝ) ≤ (n : ℝ) ^ (eta0 / 2) at hyov
      rw [← hsc_eq] at hyov
      exact hle.trans hyov
  have hshort_short : (((Tx ∩ Ty).filter (fun z => det x y z.val ≠ 0)).card : ℝ) ≤
      ((shortDirections cutoff0).card : ℝ) ^ 2 := by
    have hcut_eq : plan.cutoff = cutoff0 := certifiedPlan_cutoff n
    have hsub_bi : (Tx ∩ Ty).filter (fun z => det x y z.val ≠ 0) ⊆
        (shortDirections cutoff0 ×ˢ shortDirections cutoff0).biUnion fun dd =>
          (candidateLineSupport plan r st x dd.1 ∩ candidateLineSupport plan r st y dd.2).filter
            (fun z => det x y z.val ≠ 0) := by
      intro z hz
      obtain ⟨hz12, hzdet⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz12
      obtain ⟨d1, hd1, hzd1⟩ := Finset.mem_biUnion.mp hz1
      obtain ⟨d2, hd2, hzd2⟩ := Finset.mem_biUnion.mp hz2
      rw [hcut_eq] at hd1 hd2
      exact Finset.mem_biUnion.mpr ⟨(d1, d2), Finset.mem_product.mpr ⟨hd1, hd2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hzd1, hzd2⟩, hzdet⟩⟩
    have hpair_le : ∀ dd ∈ shortDirections cutoff0 ×ˢ shortDirections cutoff0,
        (((candidateLineSupport plan r st x dd.1 ∩ candidateLineSupport plan r st y dd.2).filter
          (fun z => det x y z.val ≠ 0)).card : ℝ) ≤ 1 := by
      intro dd hdd
      obtain ⟨hdd1, hdd2⟩ := Finset.mem_product.mp hdd
      have hd1_ne : dd.1 ≠ (0, 0) := (shortDirection_data hdd1).2.2.2
      have hd2_ne : dd.2 ≠ (0, 0) := (shortDirection_data hdd2).2.2.2
      suffices h1 : ((candidateLineSupport plan r st x dd.1 ∩ candidateLineSupport plan r st y dd.2).filter
          (fun z => det x y z.val ≠ 0)).card ≤ 1 by exact_mod_cast h1
      refine Finset.card_le_one_iff.mpr fun {z1 z2} hz1 hz2 => ?_
      by_contra hz12
      obtain ⟨hz1_inter, hz1_det⟩ := Finset.mem_filter.mp hz1
      obtain ⟨hz2_inter, _⟩ := Finset.mem_filter.mp hz2
      obtain ⟨hz1x, hz1y⟩ := Finset.mem_inter.mp hz1_inter
      obtain ⟨hz2x, hz2y⟩ := Finset.mem_inter.mp hz2_inter
      have hz1_detx : detFromLine x dd.1 z1.val = 0 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz1x).2).2
      have hz2_detx : detFromLine x dd.1 z2.val = 0 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz2x).2).2
      have hz1_dety : detFromLine y dd.2 z1.val = 0 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz1y).2).2
      have hz2_dety : detFromLine y dd.2 z2.val = 0 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz2y).2).2
      have hval_ne : z1.val ≠ z2.val := fun h => hz12 (Subtype.ext h)
      have hdet_x : det z1.val z2.val x = 0 :=
        det_eq_zero_of_two_detFromLine hd1_ne hz1_detx hz2_detx
      have hdet_y : det z1.val z2.val y = 0 :=
        det_eq_zero_of_two_detFromLine hd2_ne hz1_dety hz2_dety
      have hdet_xy : det x y z1.val = 0 :=
        det_trans_of_ne hval_ne hdet_x hdet_y
      exact hz1_det hdet_xy
    have hcard_bi : (((Tx ∩ Ty).filter (fun z => det x y z.val ≠ 0)).card : ℝ) ≤
        ∑ dd ∈ shortDirections cutoff0 ×ˢ shortDirections cutoff0,
          (((candidateLineSupport plan r st x dd.1 ∩ candidateLineSupport plan r st y dd.2).filter
            (fun z => det x y z.val ≠ 0)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
    refine hcard_bi.trans ((Finset.sum_le_sum hpair_le).trans ?_)
    rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one, Nat.cast_mul, sq]
  have hlong_short : ∀ a b : Point, a ∈ RawNibbleTarget.grid n → b ∈ RawNibbleTarget.grid n → a ≠ b →
      (((liftGrid sc.grid (longBlockers sc r st a) ∩
        (shortDirections plan.cutoff).biUnion (candidateLineSupport plan r st b)).filter
          (fun z => det a b z.val ≠ 0)).card : ℝ) ≤
        ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 10) := by
    intro a b haG hbG hab
    rcases hst with ⟨_, rfl⟩ | hP
    · have hempty : liftGrid sc.grid (longBlockers sc r initial a) = ∅ := by
        ext z
        simp only [mem_liftGrid, longBlockers, witnesses, initial, Finset.notMem_empty,
          Finset.filter_empty, Finset.card_empty, iff_false]
        intro hz
        have := (Finset.mem_filter.mp hz).2.2.2
        omega
      rw [hempty, Finset.empty_inter, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · have hcut_eq : plan.cutoff = cutoff0 := certifiedPlan_cutoff n
      have hsub_bi : (liftGrid sc.grid (longBlockers sc r st a) ∩
          (shortDirections plan.cutoff).biUnion (candidateLineSupport plan r st b)).filter
            (fun z => det a b z.val ≠ 0) ⊆
          (shortDirections cutoff0).biUnion fun d' =>
            (liftGrid sc.grid (longBlockers sc r st a) ∩ candidateLineSupport plan r st b d').filter
              (fun z => det a b z.val ≠ 0) := by
        intro z hz
        obtain ⟨hz12, hzdet⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz12
        obtain ⟨d', hd', hzd'⟩ := Finset.mem_biUnion.mp hz2
        rw [hcut_eq] at hd'
        exact Finset.mem_biUnion.mpr ⟨d', hd',
          Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hz1, hzd'⟩, hzdet⟩⟩
      have hd_le : ∀ d' ∈ shortDirections cutoff0,
          (((liftGrid sc.grid (longBlockers sc r st a) ∩ candidateLineSupport plan r st b d').filter
            (fun z => det a b z.val ≠ 0)).card : ℝ) ≤ (n : ℝ) ^ (eta0 / 10) := by
        intro d' hd'
        have hd'_ne : d' ≠ (0, 0) := (shortDirection_data hd').2.2.2
        let Fd := (liftGrid sc.grid (longBlockers sc r st a) ∩ candidateLineSupport plan r st b d').filter
          (fun z => det a b z.val ≠ 0)
        by_cases hne_Fd : Fd.Nonempty
        · obtain ⟨z0, hz0⟩ := hne_Fd
          obtain ⟨hz0_inter, hz0_det⟩ := Finset.mem_filter.mp hz0
          obtain ⟨_, hz0_cand⟩ := Finset.mem_inter.mp hz0_inter
          have hz0_line : z0.val ∈ lineVertices (sc₀ n).grid b d' := by
            have h2 : detFromLine b d' z0.val = 0 :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hz0_cand).2).2
            exact Finset.mem_filter.mpr ⟨hsc_eq ▸ z0.property, h2⟩
          have ha_off : det b (pointAt b d' 1) a ≠ 0 := by
            intro hdet0
            have h1 : detFromLine b d' a = 0 := by rw [detFromLine_eq_det_pointAt_one]; exact hdet0
            have h2 : detFromLine b d' z0.val = 0 := (Finset.mem_filter.mp hz0_line).2
            have hdet_az0b : det a z0.val b = 0 :=
              det_eq_zero_of_two_detFromLine hd'_ne h1 h2
            have hdet_abz : det a b z0.val = 0 := by
              unfold det at hdet_az0b ⊢; linear_combination -hdet_az0b
            exact hz0_det hdet_abz
          have hne_trace : (lineTrace (sc₀ n).grid b (pointAt b d' 1)).Nonempty := by
            refine ⟨z0.val, ?_⟩
            rw [← lineVertices_eq_lineTrace_pointAt_one]
            exact hz0_line
          have hb_ne_pt : b ≠ pointAt b d' 1 := by
            intro h
            rw [← h] at ha_off
            exact ha_off (by unfold det; ring)
          have ha_sc : a ∈ (sc₀ n).grid := by rw [sc₀_grid_eq]; exact haG
          obtain ⟨c1, _, c2, _, hchk, htr_eq⟩ :=
            exists_codedCheck_of_nonempty_lineTrace (sc₀ n).grid ha_sc hb_ne_pt ha_off hne_trace
          have hcq := P_cq hP (a, c1, c2) hchk
          rw [htr_eq, ← lineVertices_eq_lineTrace_pointAt_one] at hcq
          have hinj : Fd.card ≤
              (hittingVertices (sc₀ n).grid a (lineVertices (sc₀ n).grid b d') ∩ st.raw).card := by
            have hex_wit : ∀ z ∈ Fd, ∃ u ∈ st.raw, u ≠ a ∧ det a z.val u = 0 := by
              intro z hz
              obtain ⟨hz_inter, _⟩ := Finset.mem_filter.mp hz
              obtain ⟨hz_long, _⟩ := Finset.mem_inter.mp hz_inter
              have hcard_w := (Finset.mem_filter.mp ((mem_liftGrid _ _ _).mp hz_long)).2.2.2
              obtain ⟨u, hu⟩ : (witnesses st a z.val).Nonempty := Finset.card_pos.mp (by omega)
              obtain ⟨hu_raw, hua, hudet⟩ := Finset.mem_filter.mp hu
              exact ⟨u, hu_raw, hua, hudet⟩
            choose f hf_raw hf_ne hf_det using fun (z : sc.grid) (hz : z ∈ Fd) => hex_wit z hz
            refine Finset.card_le_card_of_injOn (fun z => if hz : z ∈ Fd then f z hz else a) ?_ ?_
            · intro z hz
              have hz' : z ∈ Fd := hz
              dsimp only
              rw [dite_eq_left hz']
              obtain ⟨hz_inter, _⟩ := Finset.mem_filter.mp hz'
              obtain ⟨_, hz_cand⟩ := Finset.mem_inter.mp hz_inter
              have hz_line : z.val ∈ lineVertices (sc₀ n).grid b d' := by
                have h2 : detFromLine b d' z.val = 0 :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hz_cand).2).2
                exact Finset.mem_filter.mpr ⟨hsc_eq ▸ z.property, h2⟩
              have hu_grid : f z hz' ∈ (sc₀ n).grid := hs_sub (hf_raw z hz')
              refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hu_grid, hf_ne z hz',
                ⟨z.val, hz_line, ?_⟩⟩, hf_raw z hz'⟩
              have hdet0 := hf_det z hz'
              unfold det at hdet0 ⊢
              linear_combination -hdet0
            · intro z1 hz1 z2 hz2 heq
              have hz1' : z1 ∈ Fd := hz1
              have hz2' : z2 ∈ Fd := hz2
              dsimp only at heq
              rw [dite_eq_left hz1', dite_eq_left hz2'] at heq
              have h1 := hf_det z1 hz1'
              have h2 := hf_det z2 hz2'
              have hua : a ≠ f z2 hz2' := (hf_ne z2 hz2').symm
              rw [heq] at h1
              have hdet_a : det z1.val z2.val a = 0 :=
                det_trans_of_ne hua
                  (by unfold det at h1 ⊢; linear_combination -h1)
                  (by unfold det at h2 ⊢; linear_combination -h2)
              obtain ⟨hz1_inter, hz1_det⟩ := Finset.mem_filter.mp hz1'
              obtain ⟨_, hz1_cand⟩ := Finset.mem_inter.mp hz1_inter
              obtain ⟨hz2_inter, _⟩ := Finset.mem_filter.mp hz2'
              obtain ⟨_, hz2_cand⟩ := Finset.mem_inter.mp hz2_inter
              have hz1_d : detFromLine b d' z1.val = 0 :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hz1_cand).2).2
              have hz2_d : detFromLine b d' z2.val = 0 :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hz2_cand).2).2
              have hdet_b : det z1.val z2.val b = 0 :=
                det_eq_zero_of_two_detFromLine hd'_ne hz1_d hz2_d
              by_contra hne_z
              have hval_ne : z1.val ≠ z2.val := fun h => hne_z (Subtype.ext h)
              have hzab : det a b z1.val = 0 :=
                det_trans_of_ne hval_ne hdet_a hdet_b
              exact hz1_det hzab
          exact (Nat.cast_le.mpr hinj).trans hcq
        · change (Fd.card : ℝ) ≤ (n : ℝ) ^ (eta0 / 10)
          rw [Finset.not_nonempty_iff_eq_empty.mp hne_Fd, Finset.card_empty, Nat.cast_zero]
          exact Real.rpow_nonneg (Nat.cast_nonneg n) _
      have hcard_bi : (((liftGrid sc.grid (longBlockers sc r st a) ∩
          (shortDirections plan.cutoff).biUnion (candidateLineSupport plan r st b)).filter
            (fun z => det a b z.val ≠ 0)).card : ℝ) ≤
          ∑ d' ∈ shortDirections cutoff0,
            (((liftGrid sc.grid (longBlockers sc r st a) ∩ candidateLineSupport plan r st b d').filter
              (fun z => det a b z.val ≠ 0)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
      refine hcard_bi.trans ((Finset.sum_le_sum hd_le).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
  have h1 := hlong_short x y hxG hyG hne
  have h2 := hlong_short y x hyG hxG hne.symm
  have hsym : ((Tx ∩ Sy).filter (fun z => det x y z.val ≠ 0)).card =
      ((Sy ∩ Tx).filter (fun z => det y x z.val ≠ 0)).card := by
    refine Finset.card_bij (fun z _ => z) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz12, hzdet⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz12
      refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hz2, hz1⟩, ?_⟩
      intro h0; apply hzdet; unfold det at h0 ⊢; linear_combination -h0
    · intro _ _ _ _ h; exact h
    · intro z hz
      obtain ⟨hz12, hzdet⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz12
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hz2, hz1⟩, ?_⟩, rfl⟩
      intro h0; apply hzdet; unfold det at h0 ⊢; linear_combination -h0
  have h2' : (((Tx ∩ Sy).filter (fun z => det x y z.val ≠ 0)).card : ℝ) ≤
      ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 10) := by
    rw [hsym]; exact h2
  linarith

end GeometricOverlapAndLineCaps

section StepDriftAndGronwall

private theorem longLine_hittingWeight_initial_le_two {n : ℕ} (hn1 : 1 ≤ n)
    {v d : Point} (hd : d ∈ shortDirections (certifiedPlan cutoff0 eta0 n).side)
    {i j : ℕ} {p : Point × Point}
    (hp : p ∈ roundLinePairs (certifiedPlan cutoff0 eta0 n) v d i j) :
    hittingWeight (sc₀ n) 0 initial ((sc₀ n).grid.filter fun z => det p.1 p.2 z = 0) ≤ 2 := by
  obtain ⟨hp12, _, _, hpne⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
  have hp1_det : detFromLine v d p.1 = 0 := (Finset.mem_filter.mp hp1).2
  have hp2_det : detFromLine v d p.2 = 0 := (Finset.mem_filter.mp hp2).2
  rw [certifiedPlan_side_eq n] at hd
  obtain ⟨hd_le, hd_prim, hd_pos, _⟩ := shortDirection_data hd
  have hdv1 : det v (pointAt v d 1) p.1 = 0 := by
    rw [← detFromLine_eq_det_pointAt_one]; exact hp1_det
  have hdv2 : det v (pointAt v d 1) p.2 = 0 := by
    rw [← detFromLine_eq_det_pointAt_one]; exact hp2_det
  have hv_ne : v ≠ pointAt v d 1 := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp [pointAt] at h1 h2
    have hd0 : d = (0, 0) := Prod.ext (by omega) (by omega)
    rw [hd0] at hd_pos
    simp [directionSize] at hd_pos
  have hcol : detFromLine p.1 d p.2 = 0 := by
    have hdet_v : det p.1 p.2 v = 0 := by
      have := (det_collinear_trans hv_ne hpne hdv1 hdv2).2 (det_self_left _ _)
      unfold det at this ⊢; linear_combination this
    have hdet_1 : det p.1 p.2 (pointAt v d 1) = 0 := by
      have := (det_collinear_trans hv_ne hpne hdv1 hdv2).2 (det_self_right _ _)
      unfold det at this ⊢; linear_combination this
    unfold det at hdet_v hdet_1; unfold detFromLine; simp only [pointAt] at hdet_1; linear_combination hdet_v - hdet_1
  have hp1_ne_pt : p.1 ≠ pointAt p.1 d 1 := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp [pointAt] at h1 h2
    have hd0 : d = (0, 0) := Prod.ext (by omega) (by omega)
    rw [hd0] at hd_pos
    simp [directionSize] at hd_pos
  have hsub_line : ((sc₀ n).grid.filter fun z => det p.1 p.2 z = 0) ⊆
      lineVertices (RawNibbleTarget.grid n) p.1 d := by
    intro z hz
    obtain ⟨hzG, hzdet⟩ := Finset.mem_filter.mp hz
    rw [sc₀_grid_eq] at hzG
    refine Finset.mem_filter.mpr ⟨hzG, ?_⟩
    have hcol_det : det p.1 p.2 (pointAt p.1 d 1) = 0 := by
      have h1 : det p.1 (pointAt p.1 d 1) p.2 = 0 := by
        rw [← detFromLine_eq_det_pointAt_one]; exact hcol
      unfold det at h1 ⊢; linear_combination -h1
    have hz_pt : det p.1 (pointAt p.1 d 1) z = 0 :=
      (det_collinear_trans hpne hp1_ne_pt (det_self_left _ _) hcol_det).2 hzdet
    rwa [detFromLine_eq_det_pointAt_one]
  have hcard_mul : (lineVertices (RawNibbleTarget.grid n) p.1 d).card * directionSize d < 2 * n := by
    have h1 := PrimitiveLineHitting.line_grid_card_mul_step_lt p.1 d n
      (lineVertices (RawNibbleTarget.grid n) p.1 d) hd_prim
      (by simpa [PrimitiveLineHarmonic.step, directionSize] using hd_pos)
      (fun q hq => (RawNibbleTarget.mem_grid_iff n q).mp (Finset.mem_filter.mp hq).1)
      (fun q hq => (Finset.mem_filter.mp hq).2)
    have h1' : ((lineVertices (RawNibbleTarget.grid n) p.1 d).card : ℤ) * (directionSize d : ℤ) <
        (n : ℤ) + (directionSize d : ℤ) := by
      simpa [PrimitiveLineHarmonic.step, directionSize] using h1
    omega
  have hcard_le : ((sc₀ n).grid.filter fun z => det p.1 p.2 z = 0).card ≤ 2 * n := by
    have h1 := Finset.card_le_card hsub_line
    have h2 : (lineVertices (RawNibbleTarget.grid n) p.1 d).card ≤
        (lineVertices (RawNibbleTarget.grid n) p.1 d).card * directionSize d :=
      Nat.le_mul_of_pos_right _ hd_pos
    omega
  unfold hittingWeight
  have hterm : ∀ z ∈ eligible (sc₀ n) 0 initial ((sc₀ n).grid.filter fun z => det p.1 p.2 z = 0),
      1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial z) = 1 / (n : ℝ) := by
    intro z _
    have hc : compensator (sc₀ n) 0 initial z = 1 := by
      rw [show sc₀ n = schedule (certifiedPlan cutoff0 eta0 n) from (schedule_certifiedPlan_eq n).symm]
      exact NibbleClockWeights.schedule_compensator_initial (certifiedPlan cutoff0 eta0 n) z
    rw [hc, mul_one, sc₀_side_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_le_iff₀ hn_pos]
  have hcard_el : (eligible (sc₀ n) 0 initial ((sc₀ n).grid.filter fun z => det p.1 p.2 z = 0)).card ≤
      2 * n :=
    (Finset.card_le_card Finset.inter_subset_right).trans hcard_le
  exact_mod_cast (by linarith : ((eligible (sc₀ n) 0 initial
    ((sc₀ n).grid.filter fun z => det p.1 p.2 z = 0)).card : ℤ) ≤ 2 * (n : ℤ))

/-- Atomic constant for the geometric/overlap part of the one-step `qlong` drift bound. -/
noncomputable def qlongAConst : ℝ :=
  1 + activeCodegConst + 1 +
    (2 + 2 * ((shortDirections cutoff0).card : ℝ) + ((shortDirections cutoff0).card : ℝ) ^ 2)

theorem qlongAConst_nonneg : 0 ≤ qlongAConst := by
  unfold qlongAConst
  exact add_nonneg (add_nonneg (add_nonneg zero_le_one activeCodegConst_nonneg) zero_le_one)
    (add_nonneg (add_nonneg zero_le_two (mul_nonneg zero_le_two (Nat.cast_nonneg _))) (sq_nonneg _))

/-- Atomic constant for the short-product error part of the one-step `qlong` drift bound. -/
noncomputable def qlongBConst : ℝ :=
  ((shortDirections cutoff0).card : ℝ) * shortFactorCap ^ (shortDirections cutoff0).card *
    shortFactorCap *
    (2 * (4 * Real.exp UShort + 3) ^ 2 +
      (2 + UShort) * (2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) + 1 + 4 / cShortGap ^ 3))

theorem qlongBConst_nonneg : 0 ≤ qlongBConst := by
  unfold qlongBConst
  have hcap0 : 0 ≤ shortFactorCap := zero_le_one.trans one_le_shortFactorCap
  have hpow : 0 ≤ shortFactorCap ^ (shortDirections cutoff0).card := pow_nonneg hcap0 _
  refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hpow) hcap0) ?_
  exact add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
    (mul_nonneg (add_nonneg zero_le_two UShort_nonneg)
      (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (add_nonneg (Real.exp_nonneg _) zero_le_one))
        (Real.exp_nonneg _)) zero_le_one)
        (div_nonneg (by norm_num) (pow_nonneg cShortGap_pos.le 3))))

attribute [local irreducible] qlongAConst qlongBConst

/-- Constant factor in the one-step conditional drift bound for `longPairObservable`. -/
noncomputable def qlongStepConst : ℝ :=
  (certifiedVertexCap ^ 2 * (2 * qlongAConst) + 2 * certifiedVertexCap * qlongBConst) /
    certifiedHarmonicLower ^ 2

theorem qlongStepConst_nonneg : 0 ≤ qlongStepConst := by
  unfold qlongStepConst
  have hnum : 0 ≤ certifiedVertexCap ^ 2 * (2 * qlongAConst) + 2 * certifiedVertexCap * qlongBConst :=
    add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg zero_le_two qlongAConst_nonneg))
      (mul_nonneg (mul_nonneg zero_le_two certifiedVertexCap_nonneg) qlongBConst_nonneg)
  exact div_nonneg hnum (sq_nonneg _)

attribute [local irreducible] qlongStepConst

/-- One-step conditional drift bound for `longPairObservable` on `Reachable` + `GoodPrefix` states. -/
theorem longPairObservable_step_drift_le :
    ∀ᶠ n : ℕ in atTop, ∀ (t h₂ r : ℕ), r < t → t ≤ h₂ → h₂ < R₀ n →
      ∀ st, Reachable (sc₀ n) r 0 initial st →
      GoodPrefix (sc₀ n) (P n) r st →
      ∀ v : Point, ∀ i j : ℕ, t ≤ i → t ≤ j → i < R₀ n → j < R₀ n →
        |expect (roundProbs (sc₀ n) r st)
            (fun bits => longPairObservable n t v i j h₂ (r + 1) (transition (sc₀ n) r st bits)) -
          longPairObservable n t v i j h₂ r st| ≤
          (qlongStepConst * (certifiedPlan cutoff0 eta0 n).increment r *
              (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) +
            (if r = 0 then (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) *
              (n : ℝ) ^ (-eta0 / 5) else 0)) *
            longPairObservable n t v i j h₂ r st := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    sampling_le_of_P_or_zero, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active, offDiagPairMass_le_of_active,
    eventually_g3ShortErrCoeff_eq] with
    n hn3 hcut hsamp hlong_pos hlongR hoff herr_eq
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hcut_n : cutoff0 ≤ n := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  intro t h₂ r hrt hth₂ hh₂R st hreach hgood v i j hti htj hiR hjR
  have htR : t < R₀ n := lt_of_le_of_lt hth₂ hh₂R
  have hrR : r < R₀ n := hrt.trans htR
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
  have hs_sub : st.raw ⊆ (sc₀ n).grid :=
    reachable_raw_subset_grid (sc₀ n) r 0 initial st (by simp [initial]) hreach
  have hlong_p : ∀ w, 0 < st.longSurvival w := hlong_pos r st hreach hgood
  let plan := certifiedPlan cutoff0 eta0 n
  have hinc_nn : 0 ≤ plan.increment r := certified_increment_nonneg n r
  have hinc_le : plan.increment r ≤ (n : ℝ) ^ (-eta0 / 5) := by
    rw [certifiedPlan_increment_eq]
    exact certifiedSchedule_increment_le cutoff0 eta0 n r hn1
  have hcap_p : ∀ z : (sc₀ n).grid, sampling (sc₀ n) r st z.val ≤
      plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) :=
    fun z => (hsamp r st hst).1 z.val
  have hcap_half : ∀ z : (sc₀ n).grid, sampling (sc₀ n) r st z.val ≤ 1 / 2 :=
    fun z => (hsamp r st hst).2 z.val
  have hR_ne : ∀ z, longRatio plan r st z ≠ 0 :=
    longRatio_ne_zero_of_sampling_le_half hcap_half
  have hR_act : ∀ z, z ∈ activeVertices n r → OpenFlipWitness.IsOpen (st.raw : Set Point) z →
      1 / 2 ≤ longRatio plan r st z :=
    fun z hz ho => hlongR r hrR st hreach hst z hz ho
  have hSub : ∀ d ∈ (shortDirections plan.side).filter (fun d => aStar0 n < directionSize d),
      ∀ p ∈ roundLinePairs plan v d i j,
        p.1 ∈ activeVertices n r ∧ p.2 ∈ activeVertices n r := by
    intro d _ p hp
    have := roundLinePairs_mem_activeVertices (Nat.le_of_lt hrt) hti htj hp
    exact ⟨this.1, this.2.1⟩
  let pmax : ℝ := plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)
  have hpmax_nn : 0 ≤ pmax := mul_nonneg hinc_nn (Real.rpow_nonneg hn_pos.le _)
  let δ_val : ℝ := 2 * (Real.exp UShort + 1) * plan.increment r * g3ShortErrCoeff n r + pmax
  have hδ_bound : ∀ z, z ∈ activeVertices n r → OpenFlipWitness.IsOpen (st.raw : Set Point) z →
      ∀ d ∈ shortDirections cutoff0,
        |shortSampleMass plan r st z d -
          shortLoadStep plan r z d / Bench.Tier1ODE.psi (clock (load plan z d r))| ≤ δ_val := by
    intro z hzAct hzOpen d hd
    have hmax_le2 : max (((lineVertices (plan.grid ∩ plan.rectangle r) z d).card : ℝ) / plan.side)
        (g3Floor n) ≤ 2 := by
      refine max_le ?_ ((Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])).trans (by norm_num))
      rw [certifiedPlan_grid_eq, certifiedPlan_side_eq]
      exact lineVertices_rect_card_div_le_two hn1 hcut_n (plan.rectangle r) z d hd
    rcases hst with ⟨rfl, rfl⟩ | hP
    · have h0_direct : |shortSampleMass plan 0 initial z d -
          shortLoadStep plan 0 z d / Bench.Tier1ODE.psi (clock (load plan z d 0))| ≤ pmax := by
        have hpsi0 : Bench.Tier1ODE.psi (clock (load plan z d 0)) = 1 := by
          simp [load, clock_zero, Bench.Tier1ODE.psi]
        have hhit0 : hittingWeight (sc₀ n) 0 initial (lineVertices plan.grid z d) =
            ((lineVertices (plan.grid ∩ plan.rectangle 0) z d).card : ℝ) / plan.side := by
          unfold hittingWeight eligible
          have helig : candidates (sc₀ n) 0 initial ∩ lineVertices plan.grid z d =
              lineVertices (plan.grid ∩ plan.rectangle 0) z d := by
            ext x
            simp only [plan, Finset.mem_inter, mem_candidates_iff, lineVertices, Finset.mem_filter,
              sc₀_grid_eq, certifiedPlan_grid_eq, certifiedPlan_rectangle_eq]
            have ho0 : OpenFlipWitness.IsOpen (initial.raw : Set Point) x :=
              ⟨by simp [initial], fun a ha _ _ _ _ => by simp [initial] at ha⟩
            tauto
          rw [helig]
          have hcomp : ∀ x ∈ lineVertices (plan.grid ∩ plan.rectangle 0) z d,
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial x) = 1 / (plan.side : ℝ) := by
            intro x _
            have hc : compensator (sc₀ n) 0 initial x = 1 := by
              rw [show sc₀ n = schedule (certifiedPlan cutoff0 eta0 n) from (schedule_certifiedPlan_eq n).symm]
              exact NibbleClockWeights.schedule_compensator_initial (certifiedPlan cutoff0 eta0 n) x
            rw [hc, mul_one, sc₀_side_eq, certifiedPlan_side_eq]
          rw [Finset.sum_congr rfl hcomp, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hmass : shortSampleMass plan 0 initial z d =
            plan.increment 0 * hittingWeight (sc₀ n) 0 initial (lineVertices plan.grid z d) -
              (if z ∈ candidates (sc₀ n) 0 initial then sampling (sc₀ n) 0 initial z else 0) :=
          shortSampleMass_eq_increment_mul_hittingWeight_sub hn1 initial z d hcap_half
        rw [hmass, hhit0, hpsi0, div_one]
        have heq : plan.increment 0 *
            (((lineVertices (plan.grid ∩ plan.rectangle 0) z d).card : ℝ) / plan.side) =
            shortLoadStep plan 0 z d := by unfold shortLoadStep; ring
        rw [heq, sub_sub_cancel_left, abs_neg]
        split_ifs with hzC
        · have hs_nn : 0 ≤ sampling (sc₀ n) 0 initial z :=
            sampling_nonneg _ _ _ _ (by rw [← certifiedPlan_increment_eq]; exact hinc_nn)
              (by
                rw [show sc₀ n = schedule (certifiedPlan cutoff0 eta0 n) from (schedule_certifiedPlan_eq n).symm]
                exact schedule_shortSurvival_nonneg _ _ _) (by simp [initial])
          rw [abs_of_nonneg hs_nn]
          exact (hsamp 0 initial (Or.inl ⟨rfl, rfl⟩)).1 z
        · rw [abs_zero]; exact hpmax_nn
      exact h0_direct.trans (le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity : 0 ≤ Real.exp UShort + 1)) hinc_nn)
          (g3ShortErrCoeff_nonneg n 0)))
    · have hzG : z ∈ RawNibbleTarget.grid n := activeVertices_subset_grid n r hzAct
      have hg3 := shortSampleMass_abs_sub_le_of_P hcut_n hP hzG hd hzOpen (hlong_p z).le hcap_half
      dsimp only at hg3
      have h1 : (Real.exp UShort + 1) * plan.increment r * g3ShortErrCoeff n r *
          max (((lineVertices (plan.grid ∩ plan.rectangle r) z d).card : ℝ) / plan.side) (g3Floor n) ≤
          2 * (Real.exp UShort + 1) * plan.increment r * g3ShortErrCoeff n r := by
        have hnn : 0 ≤ (Real.exp UShort + 1) * plan.increment r * g3ShortErrCoeff n r :=
          mul_nonneg (mul_nonneg (by positivity) hinc_nn) (g3ShortErrCoeff_nonneg n r)
        have hm := mul_le_mul_of_nonneg_left hmax_le2 hnn
        linarith only [hm]
      exact hg3.trans (h1.trans (le_add_of_nonneg_right hpmax_nn))
  have herr_r_le : g3ShortErrCoeff n r ≤
      Real.exp (g3ShortGronwallConst * B0) * (n : ℝ) ^ (-(eta0 / 8)) := by
    rw [herr_eq r]
    have hB0 : ∑ j ∈ Finset.range r, plan.increment j ≤ B0 := by
      simpa only [plan, certifiedPlan_increment_eq] using
        NibbleMedLineGamma.certifiedSchedule_prefix_increment_le_B0 n r hn1
    have hexp : Real.exp (g3ShortGronwallConst * ∑ j ∈ Finset.range r, plan.increment j) ≤
        Real.exp (g3ShortGronwallConst * B0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB0 NibbleG3shortClosure.g3ShortGronwallConst_nonneg)
    have hpow : (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) ≤ (n : ℝ) ^ (-(eta0 / 8)) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
    calc
      (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) *
          Real.exp (g3ShortGronwallConst * ∑ j ∈ Finset.range r, plan.increment j)
        ≤ (n : ℝ) ^ (-(eta0 / 8)) * Real.exp (g3ShortGronwallConst * B0) :=
          mul_le_mul hpow hexp (Real.exp_nonneg _) (Real.rpow_nonneg hn_pos.le _)
      _ = Real.exp (g3ShortGronwallConst * B0) * (n : ℝ) ^ (-(eta0 / 8)) := by ring
  have hp_le : pmax ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
    have hpow : (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) ≤ (n : ℝ) ^ (-(eta0 / 8)) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
    have hnn : 0 ≤ plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) :=
      mul_nonneg hinc_nn (Real.rpow_nonneg hn_pos.le _)
    calc
      pmax ≤ plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := mul_le_mul_of_nonneg_left hpow hinc_nn
      _ ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by nlinarith only [h1log, hnn]
  have hE_bound : ∀ z, z ∈ activeVertices n r → OpenFlipWitness.IsOpen (st.raw : Set Point) z →
      certifiedShortProductError n r st z (fun _ => δ_val) ≤
        qlongBConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
    intro z hzAct hzOpen
    unfold certifiedShortProductError
    have hterm : ∀ d' ∈ shortDirections cutoff0,
        shortFactorError plan r st z d' δ_val ≤
          shortFactorCap *
            ((2 * (4 * Real.exp UShort + 3) ^ 2 +
              (2 + UShort) * (2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) + 1 + 4 / cShortGap ^ 3)) *
              plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) := by
      intro d' hd'
      obtain ⟨hsize', hprim', hor'⟩ := mem_shortDirections_iff.mp hd'
      unfold shortFactorError
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans one_le_shortFactorCap)
      have hvu : clock (load plan z d' (r + 1)) - clock (load plan z d' r) ≤ UShort := by
        have hU := certifiedPlan_clock_le_U (t := r + 1) hcut_n z d' hsize' hprim' hor'
        have h0 := clock_nonneg (load plan z d' r)
        linarith only [hU, h0]
      have hload_step : shortLoadStep plan r z d' ≤ 2 * plan.increment r := by
        unfold shortLoadStep
        have hdiv := lineVertices_rect_card_div_le_two hn1 hcut_n (plan.rectangle r) z d' hd'
        rw [certifiedPlan_grid_eq, certifiedPlan_side_eq, mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left hdiv hinc_nn).trans_eq (by ring)
      have hload_nn : 0 ≤ shortLoadStep plan r z d' := by
        unfold shortLoadStep
        exact div_nonneg (mul_nonneg hinc_nn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have hpow_inc : (n : ℝ) ^ (-eta0 / 5) ≤ (n : ℝ) ^ (-(eta0 / 8)) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
      have hload_sq : shortLoadStep plan r z d' ^ 2 / cShortGap ^ 3 ≤
          (4 / cShortGap ^ 3) * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
        have hsq : shortLoadStep plan r z d' ^ 2 ≤ 4 * plan.increment r ^ 2 := by
          have hsq0 := pow_le_pow_left₀ hload_nn hload_step 2
          rw [mul_pow] at hsq0
          linarith only [hsq0]
        have hsq2 : 4 * plan.increment r ^ 2 ≤ 4 * plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := by
          rw [sq]
          have hm := mul_le_mul_of_nonneg_left (hinc_le.trans hpow_inc) hinc_nn
          linarith only [hm]
        have hpos : 0 < cShortGap ^ 3 := pow_pos cShortGap_pos 3
        have hnn : 0 ≤ (4 / cShortGap ^ 3) * plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := by positivity
        calc
          shortLoadStep plan r z d' ^ 2 / cShortGap ^ 3
            ≤ (4 * plan.increment r * (n : ℝ) ^ (-(eta0 / 8))) / cShortGap ^ 3 :=
                div_le_div_of_nonneg_right (hsq.trans hsq2) hpos.le
          _ = (4 / cShortGap ^ 3) * plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := by ring
          _ ≤ _ := by nlinarith only [h1log, hnn]
      have hsm_le : shortSampleMass plan r st z d' ≤ (4 * Real.exp UShort + 3) * plan.increment r := by
        have hδz := hδ_bound z hzAct hzOpen d' hd'
        have hpsi_lo : Real.exp (-UShort) ≤ Bench.Tier1ODE.psi (clock (load plan z d' r)) := by
          have hU := certifiedPlan_clock_le_U (t := r) hcut_n z d' hsize' hprim' hor'
          calc
            Real.exp (-UShort) ≤ Real.exp (-(clock (load plan z d' r))) :=
              Real.exp_le_exp.mpr (neg_le_neg hU)
            _ ≤ Bench.Tier1ODE.psi (clock (load plan z d' r)) := by
              unfold Bench.Tier1ODE.psi
              simpa only [one_mul] using mul_le_mul_of_nonneg_right
                (show (1 : ℝ) ≤ 1 + clock (load plan z d' r) by linarith [clock_nonneg (load plan z d' r)])
                (Real.exp_nonneg _)
        have hpsi_pos : 0 < Bench.Tier1ODE.psi (clock (load plan z d' r)) :=
          (Real.exp_pos _).trans_le hpsi_lo
        have hinv : (Bench.Tier1ODE.psi (clock (load plan z d' r)))⁻¹ ≤ Real.exp UShort := by
          rw [inv_le_comm₀ hpsi_pos (Real.exp_pos UShort)]; simpa [Real.exp_neg] using hpsi_lo
        have hdiv_le : shortLoadStep plan r z d' / Bench.Tier1ODE.psi (clock (load plan z d' r)) ≤
            2 * Real.exp UShort * plan.increment r := by
          rw [div_eq_mul_inv]
          calc
            shortLoadStep plan r z d' * (Bench.Tier1ODE.psi (clock (load plan z d' r)))⁻¹
              ≤ (2 * plan.increment r) * Real.exp UShort :=
                  mul_le_mul hload_step hinv (inv_nonneg.mpr hpsi_pos.le) (by linarith only [hinc_nn])
            _ = _ := by ring
        have hδ_le : δ_val ≤ (2 * Real.exp UShort + 3) * plan.increment r := by
          have hg1 : g3ShortErrCoeff n r ≤ 1 := g3ShortErrCoeff_le_one n r
          have hp1 : pmax ≤ plan.increment r := by
            have hpow1 : (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow1 hinc_nn
          dsimp only [δ_val]
          have hnn : 0 ≤ 2 * (Real.exp UShort + 1) * plan.increment r := by positivity
          have hm1 := mul_le_mul_of_nonneg_left hg1 hnn
          linarith only [hm1, hp1]
        linarith only [(abs_le.mp hδz).2, hdiv_le, hδ_le]
      have hsm_nn : 0 ≤ shortSampleMass plan r st z d' := by
        unfold shortSampleMass
        exact Finset.sum_nonneg fun w _ => roundProbs_nonneg _ _ _
          (by rw [schedule_certifiedPlan_eq, ← certifiedPlan_increment_eq]; exact hinc_nn)
          (fun x => schedule_shortSurvival_nonneg plan r x) (fun x => (hlong_p x).le) w
      have hsm_sq : 2 * shortSampleMass plan r st z d' ^ 2 ≤
          2 * (4 * Real.exp UShort + 3) ^ 2 * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
        have hsq := pow_le_pow_left₀ hsm_nn hsm_le 2
        have h1 : 2 * shortSampleMass plan r st z d' ^ 2 ≤
            2 * (4 * Real.exp UShort + 3) ^ 2 * plan.increment r ^ 2 := by
          rw [mul_pow] at hsq; linarith only [hsq]
        have h2 : plan.increment r ^ 2 ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
          rw [sq]
          have hstep1 := mul_le_mul_of_nonneg_left (hinc_le.trans hpow_inc) hinc_nn
          have hnn : 0 ≤ plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) :=
            mul_nonneg hinc_nn (Real.rpow_nonneg hn_pos.le _)
          nlinarith only [hstep1, h1log, hnn]
        exact h1.trans (by
          have hm2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (4 * Real.exp UShort + 3) ^ 2 by positivity)
          linarith only [hm2])
      have hδ_pos : 0 ≤ δ_val + shortLoadStep plan r z d' ^ 2 / cShortGap ^ 3 := by
        have h1 : 0 ≤ δ_val := add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity)) hinc_nn) (g3ShortErrCoeff_nonneg n r))
          hpmax_nn
        have h2 : 0 ≤ shortLoadStep plan r z d' ^ 2 / cShortGap ^ 3 :=
          div_nonneg (sq_nonneg _) (pow_nonneg cShortGap_pos.le 3)
        exact add_nonneg h1 h2
      have hδ_err : δ_val ≤ (2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) + 1) *
          plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
        have h1 : 2 * (Real.exp UShort + 1) * plan.increment r * g3ShortErrCoeff n r ≤
            2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) *
              plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
          have hnn : 0 ≤ 2 * (Real.exp UShort + 1) * plan.increment r :=
            mul_nonneg (mul_nonneg zero_le_two (add_nonneg (Real.exp_nonneg _) zero_le_one)) hinc_nn
          have hm := mul_le_mul_of_nonneg_left herr_r_le hnn
          have hnn2 : 0 ≤ 2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) *
              plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
              (add_nonneg (Real.exp_nonneg _) zero_le_one)) (Real.exp_nonneg _)) hinc_nn)
              (Real.rpow_nonneg hn_pos.le _)
          calc
            2 * (Real.exp UShort + 1) * plan.increment r * g3ShortErrCoeff n r
              ≤ 2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) *
                  plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := by linarith only [hm]
            _ ≤ _ := by nlinarith only [h1log, hnn2]
        dsimp only [δ_val]; linarith only [h1, hp_le]
      have hfac : (2 + (clock (load plan z d' (r + 1)) - clock (load plan z d' r))) *
          (δ_val + shortLoadStep plan r z d' ^ 2 / cShortGap ^ 3) ≤
          (2 + UShort) * (2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) + 1 + 4 / cShortGap ^ 3) *
            plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
        have h1 := mul_le_mul_of_nonneg_right
          (show 2 + (clock (load plan z d' (r + 1)) - clock (load plan z d' r)) ≤ 2 + UShort by linarith only [hvu]) hδ_pos
        have h2 : δ_val + shortLoadStep plan r z d' ^ 2 / cShortGap ^ 3 ≤
            (2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) + 1 + 4 / cShortGap ^ 3) *
              plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by linarith only [hδ_err, hload_sq]
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by linarith only [UShort_nonneg])).trans_eq (by ring))
      linarith only [hsm_sq, hfac]
    have hsum_e := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_e
    have hid_e : ∀ (pF c s K inc l p : ℝ),
        pF * (c * (s * (K * inc * l * p))) = (c * pF * s * K) * inc * l * p :=
      fun _ _ _ _ _ _ _ => by ring
    have hmul := mul_le_mul_of_nonneg_left hsum_e
      (pow_nonneg (zero_le_one.trans one_le_shortFactorCap) (shortDirections cutoff0).card)
    unfold qlongBConst
    exact hmul.trans_eq (hid_e _ _ _ _ _ _ _)
  let μ_step : ℝ :=
    certifiedHarmonicLower ^ 2 *
      (qlongStepConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) +
        (if r = 0 then (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) * (n : ℝ) ^ (-eta0 / 5) else 0))
  have hμ_nn : 0 ≤ μ_step := by
    refine mul_nonneg (sq_nonneg _) (add_nonneg ?_ ?_)
    · exact mul_nonneg (mul_nonneg (mul_nonneg qlongStepConst_nonneg hinc_nn) (by linarith only [h1log]))
        (Real.rpow_nonneg hn_pos.le _)
    · split_ifs
      · exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
          (Real.rpow_nonneg hn_pos.le _)
      · exact le_rfl
  have hCost : ∀ d ∈ (shortDirections plan.side).filter (fun d => aStar0 n < directionSize d),
      ∀ p ∈ roundLinePairs plan v d i j,
        OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 → OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 →
        pairDriftCost plan r st p.1 p.2 certifiedVertexCap
          (certifiedShortProductError n r st p.1 (fun _ => δ_val))
          (certifiedShortProductError n r st p.2 (fun _ => δ_val)) ≤ μ_step := by
    intro d hd p hp hp1Open hp2Open
    obtain ⟨hp1Act, hp2Act, hp1G, hp2G, hpne⟩ := roundLinePairs_mem_activeVertices (Nat.le_of_lt hrt) hti htj hp
    have hvc : 0 ≤ certifiedVertexCap := certifiedVertexCap_nonneg
    have hQx : offDiagPairMass (schedule plan) r st p.1 (plan.rectangle r) ≤
        activeCodegConst * (1 + Real.log (n : ℝ)) := by
      rw [schedule_certifiedPlan_eq, certifiedPlan_rectangle_eq]
      exact hoff r hrR st hreach hst p.1 hp1Act hp1Open
    have hQy : offDiagPairMass (schedule plan) r st p.2 (plan.rectangle r) ≤
        activeCodegConst * (1 + Real.log (n : ℝ)) := by
      rw [schedule_certifiedPlan_eq, certifiedPlan_rectangle_eq]
      exact hoff r hrR st hreach hst p.2 hp2Act hp2Open
    let T_cap : ℝ := if r = 0 then 2 else (n : ℝ) ^ (-(eta0 / 8))
    have hT : hittingWeight (schedule plan) r st ((schedule plan).grid.filter fun z => det p.1 p.2 z = 0) ≤ T_cap := by
      rw [schedule_certifiedPlan_eq]
      rcases hst with ⟨rfl, rfl⟩ | hP
      · dsimp only [T_cap]; simp only [↓reduceIte]
        have hd_mem := (Finset.mem_filter.mp hd).1
        exact longLine_hittingWeight_initial_le_two hn1 hd_mem hp
      · by_cases hr0 : r = 0
        · subst hr0; dsimp only [T_cap]; simp only [↓reduceIte]
          have h1 := longLine_hittingWeight_le_of_P hn1 hP hd hp
          have h2 : (n : ℝ) ^ (-(eta0 / 8)) ≤ 2 :=
            (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])).trans (by norm_num)
          exact h1.trans h2
        · dsimp only [T_cap]; simp only [hr0, ↓reduceIte]
          exact longLine_hittingWeight_le_of_P hn1 hP hd hp
    have hm : ((offLineOverlap plan r st p.1 p.2).card : ℝ) ≤
        (n : ℝ) ^ (eta0 / 2) + 2 * ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 10) +
          ((shortDirections cutoff0).card : ℝ) ^ 2 :=
      offLineOverlap_card_le_of_P_or_zero hst hs_sub hp1G hp2G hpne
    let m_nat : ℕ := Nat.ceil ((n : ℝ) ^ (eta0 / 2) +
      2 * ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 10) +
      ((shortDirections cutoff0).card : ℝ) ^ 2)
    have hm_nat : (offLineOverlap plan r st p.1 p.2).card ≤ m_nat := by
      exact Nat.le_of_not_lt fun h => by
        have h1 : (m_nat : ℝ) < ((offLineOverlap plan r st p.1 p.2).card : ℝ) := by exact_mod_cast h
        have h2 := Nat.le_ceil ((n : ℝ) ^ (eta0 / 2) +
          2 * ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 10) +
          ((shortDirections cutoff0).card : ℝ) ^ 2)
        linarith only [hm, h1, h2]
    have hm_real : (m_nat : ℝ) ≤ (n : ℝ) ^ (eta0 / 2) +
        2 * ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 10) +
        ((shortDirections cutoff0).card : ℝ) ^ 2 + 1 := by
      have hnn : 0 ≤ (n : ℝ) ^ (eta0 / 2) +
          2 * ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 10) +
          ((shortDirections cutoff0).card : ℝ) ^ 2 :=
        add_nonneg (add_nonneg (Real.rpow_nonneg hn_pos.le _)
          (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Real.rpow_nonneg hn_pos.le _)))
          (sq_nonneg _)
      exact (Nat.ceil_lt_add_one hnn).le
    have hE1 := hE_bound p.1 hp1Act hp1Open
    have hE2 := hE_bound p.2 hp2Act hp2Open
    have hbase := pairDriftCost_le_of_geometric_caps plan r st p.1 p.2 hvc hpmax_nn hinc_nn
      (fun z => (hlong_p z).le) (by rw [schedule_certifiedPlan_eq]; exact hcap_p)
      hQx hQy hT hm_nat hE1 hE2
    refine hbase.trans ?_
    have hq_le : plan.increment r ^ 2 * (activeCodegConst * (1 + Real.log (n : ℝ))) ≤
        activeCodegConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
      have hpow_inc : (n : ℝ) ^ (-eta0 / 5) ≤ (n : ℝ) ^ (-(eta0 / 8)) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
      calc
        plan.increment r ^ 2 * (activeCodegConst * (1 + Real.log (n : ℝ)))
          = (plan.increment r * plan.increment r) * (activeCodegConst * (1 + Real.log (n : ℝ))) := by rw [sq]
        _ ≤ (plan.increment r * (n : ℝ) ^ (-(eta0 / 8))) * (activeCodegConst * (1 + Real.log (n : ℝ))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hinc_le.trans hpow_inc) hinc_nn)
                (mul_nonneg activeCodegConst_nonneg (by linarith only [h1log]))
        _ = _ := by ring
    have hT_le : plan.increment r * T_cap ≤
        plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) +
          (if r = 0 then 2 * (n : ℝ) ^ (-eta0 / 5) else 0) := by
      by_cases hr0 : r = 0
      · subst hr0; dsimp only [T_cap]; simp only [↓reduceIte]
        have h1 : plan.increment 0 * 2 ≤ 2 * (n : ℝ) ^ (-eta0 / 5) := by linarith only [hinc_le]
        have hnn : 0 ≤ plan.increment 0 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by positivity
        linarith only [h1, hnn]
      · dsimp only [T_cap]; simp only [hr0, ↓reduceIte, add_zero]
        have hnn : 0 ≤ plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := by positivity
        nlinarith only [h1log, hnn]
    have hm_le : (m_nat : ℝ) * pmax ≤
        (2 + 2 * ((shortDirections cutoff0).card : ℝ) + ((shortDirections cutoff0).card : ℝ) ^ 2) *
          plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
      have h1 : (n : ℝ) ^ (eta0 / 2) * pmax ≤
          plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
        have hpow : (n : ℝ) ^ (eta0 / 2) * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) ≤ (n : ℝ) ^ (-(eta0 / 8)) := by
          rw [← Real.rpow_add hn_pos]
          exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
        have hnn : 0 ≤ plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := by positivity
        calc
          (n : ℝ) ^ (eta0 / 2) * pmax
            = plan.increment r * ((n : ℝ) ^ (eta0 / 2) * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)) := by
                dsimp only [pmax]; ring
          _ ≤ plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := mul_le_mul_of_nonneg_left hpow hinc_nn
          _ ≤ _ := by nlinarith only [h1log, hnn]
      have h2 : (n : ℝ) ^ (eta0 / 10) * pmax ≤
          plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
        have hpow : (n : ℝ) ^ (eta0 / 10) * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) ≤ (n : ℝ) ^ (-(eta0 / 8)) := by
          rw [← Real.rpow_add hn_pos]
          exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
        have hnn : 0 ≤ plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := by positivity
        calc
          (n : ℝ) ^ (eta0 / 10) * pmax
            = plan.increment r * ((n : ℝ) ^ (eta0 / 10) * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)) := by
                dsimp only [pmax]; ring
          _ ≤ plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := mul_le_mul_of_nonneg_left hpow hinc_nn
          _ ≤ _ := by nlinarith only [h1log, hnn]
      have hmul := mul_le_mul_of_nonneg_right hm_real hpmax_nn
      calc
        (m_nat : ℝ) * pmax
          ≤ ((n : ℝ) ^ (eta0 / 2) + 2 * ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 10) +
              (((shortDirections cutoff0).card : ℝ) ^ 2 + 1)) * pmax := by linarith only [hmul]
        _ = (n : ℝ) ^ (eta0 / 2) * pmax +
              2 * ((shortDirections cutoff0).card : ℝ) * ((n : ℝ) ^ (eta0 / 10) * pmax) +
              (((shortDirections cutoff0).card : ℝ) ^ 2 + 1) * pmax := by ring
        _ ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) +
              2 * ((shortDirections cutoff0).card : ℝ) *
                (plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) +
              (((shortDirections cutoff0).card : ℝ) ^ 2 + 1) *
                (plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) := by
              refine add_le_add (add_le_add h1
                (mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (Nat.cast_nonneg _))))
                (mul_le_mul_of_nonneg_left hp_le (add_nonneg (sq_nonneg _) zero_le_one))
        _ = _ := by ring
    have hE_eq : 2 * certifiedVertexCap *
        (qlongBConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) +
        certifiedVertexCap ^ 2 *
          (2 * (qlongAConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) +
            2 * (if r = 0 then 2 * (n : ℝ) ^ (-eta0 / 5) else 0)) = μ_step := by
      dsimp only [μ_step]
      unfold qlongStepConst
      have hid : ∀ (A B inc l p err0 h0 : ℝ), h0 ≠ 0 →
          2 * certifiedVertexCap * (B * inc * l * p) +
            certifiedVertexCap ^ 2 * (2 * (A * inc * l * p) + 2 * (2 * err0)) =
          h0 ^ 2 * (((certifiedVertexCap ^ 2 * (2 * A) + 2 * certifiedVertexCap * B) / h0 ^ 2) *
            inc * l * p + (4 * certifiedVertexCap ^ 2 / h0 ^ 2) * err0) := by
        intro A B inc l p err0 h0 h0_ne
        field_simp [h0_ne]
        ring
      have hif : (if r = 0 then 2 * (n : ℝ) ^ (-eta0 / 5) else 0) =
          2 * (if r = 0 then (n : ℝ) ^ (-eta0 / 5) else 0) := by split_ifs <;> ring
      have hif2 : (if r = 0 then (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) * (n : ℝ) ^ (-eta0 / 5) else 0) =
          (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) * (if r = 0 then (n : ℝ) ^ (-eta0 / 5) else 0) := by
        split_ifs <;> ring
      rw [hif, hif2]
      exact hid qlongAConst qlongBConst
        (plan.increment r) (1 + Real.log (n : ℝ)) ((n : ℝ) ^ (-(eta0 / 8)))
        (if r = 0 then (n : ℝ) ^ (-eta0 / 5) else 0)
        certifiedHarmonicLower certifiedHarmonicLower_pos.ne'
    have hsum_main : certifiedVertexCap ^ 2 *
        (2 * (pmax + plan.increment r ^ 2 * (activeCodegConst * (1 + Real.log (n : ℝ)))) +
          2 * (plan.increment r * T_cap + (m_nat : ℝ) * pmax)) +
        2 * certifiedVertexCap *
          (qlongBConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) ≤ μ_step := by
      have hpart1 : pmax + plan.increment r ^ 2 * (activeCodegConst * (1 + Real.log (n : ℝ))) +
          (plan.increment r * T_cap + (m_nat : ℝ) * pmax) ≤
          qlongAConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) +
          (if r = 0 then 2 * (n : ℝ) ^ (-eta0 / 5) else 0) := by
        have hsum4 := add_le_add (add_le_add hp_le hq_le) (add_le_add hT_le hm_le)
        unfold qlongAConst
        refine hsum4.trans_eq ?_
        generalize ((shortDirections cutoff0).card : ℝ) = D
        ring
      have hpart2 : 2 * (pmax + plan.increment r ^ 2 * (activeCodegConst * (1 + Real.log (n : ℝ)))) +
          2 * (plan.increment r * T_cap + (m_nat : ℝ) * pmax) ≤
          2 * (qlongAConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) +
            2 * (if r = 0 then 2 * (n : ℝ) ^ (-eta0 / 5) else 0) := by
        have hm2 := mul_le_mul_of_nonneg_left hpart1 zero_le_two
        refine (by ring : 2 * (pmax + plan.increment r ^ 2 * (activeCodegConst * (1 + Real.log (n : ℝ)))) +
            2 * (plan.increment r * T_cap + (m_nat : ℝ) * pmax) =
            2 * (pmax + plan.increment r ^ 2 * (activeCodegConst * (1 + Real.log (n : ℝ))) +
              (plan.increment r * T_cap + (m_nat : ℝ) * pmax))) ▸ hm2.trans_eq (by ring)
      have hsq := mul_le_mul_of_nonneg_left hpart2 (sq_nonneg certifiedVertexCap)
      calc
        _ ≤ certifiedVertexCap ^ 2 *
              (2 * (qlongAConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) +
                2 * (if r = 0 then 2 * (n : ℝ) ^ (-eta0 / 5) else 0)) +
            2 * certifiedVertexCap *
              (qlongBConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) :=
          add_le_add hsq le_rfl
        _ = μ_step := by rw [add_comm]; exact hE_eq
    exact hsum_main
  have hdrift := certified_twoHorizon_relative_drift_le_active hcut_n (by omega : r + 1 ≤ t)
    (by omega : r + 1 ≤ h₂) (aStar0 n) st v i j (fun _ _ => δ_val) μ_step hμ_nn
    hlong_p hR_ne hR_act hSub hδ_bound hCost
  dsimp only at hdrift
  rw [schedule_certifiedPlan_eq n] at hdrift
  have hdrift' :
      |expect (roundProbs (sc₀ n) r st)
          (fun bits => longPairObservable n t v i j h₂ (r + 1) (transition (sc₀ n) r st bits)) -
        longPairObservable n t v i j h₂ r st| ≤
      (μ_step / certifiedHarmonicLower ^ 2) * longPairObservable n t v i j h₂ r st := hdrift
  refine hdrift'.trans_eq ?_
  congr 1
  dsimp only [μ_step]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 certifiedHarmonicLower_pos.ne')

/-- **Part 1 Finale (`Comp.qlong` Drift Accumulation)**: Whenever `longPairObservable ≤ 34 * (1 + log n)`
across `r < t` (with `t ≤ R₀ n`), summing the one-step conditional drift bounds gives total
accumulated drift `≤ (1 / 4) * (n : ℝ) ^ (-(eta0 / 18))`. -/
theorem accumulated_longPair_drift_le_quarter :
    ∀ᶠ n : ℕ in atTop, ∀ (t : ℕ), t ≤ R₀ n →
      ∀ (M_ref : ℝ), 0 ≤ M_ref → M_ref ≤ 17 * (1 + Real.log (n : ℝ)) →
      ∀ (drift : ℕ → ℝ),
        (∀ r < t, |drift r| ≤
          (qlongStepConst * (certifiedPlan cutoff0 eta0 n).increment r *
              (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) +
            (if r = 0 then (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) *
              (n : ℝ) ^ (-eta0 / 5) else 0)) * (2 * M_ref)) →
        (∑ r ∈ Finset.range t, |drift r|) ≤ (1 / 4) * (n : ℝ) ^ (-(eta0 / 18)) := by
  have hmain_lim : Tendsto (fun n : ℕ =>
      34 * qlongStepConst * B0 * (1 + Real.log (n : ℝ)) ^ 2 *
        (n : ℝ) ^ (-((5 : ℝ) / 72 * eta0))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((5 : ℝ) / 72 * eta0))) atTop (𝓝 0) :=
      tendsto_natCast_rpow_neg_atTop (by norm_num [eta0])
    have h1 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 1 * (n : ℝ) ^ (-((5 : ℝ) / 72 * eta0)))
        atTop (𝓝 0) :=
      tendsto_log_pow_mul_rpow_neg_atTop 1 (by norm_num [eta0])
    have h2 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-((5 : ℝ) / 72 * eta0)))
        atTop (𝓝 0) :=
      tendsto_log_pow_mul_rpow_neg_atTop 2 (by norm_num [eta0])
    have hs := ((h0.add (h1.const_mul 2)).add h2).const_mul (34 * qlongStepConst * B0)
    rw [add_zero, mul_zero, add_zero, mul_zero] at hs
    refine hs.congr fun n => ?_
    rw [pow_one]; ring
  have h0_lim : Tendsto (fun n : ℕ =>
      34 * (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) *
        (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-((13 : ℝ) / 90 * eta0))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((13 : ℝ) / 90 * eta0))) atTop (𝓝 0) :=
      tendsto_natCast_rpow_neg_atTop (by norm_num [eta0])
    have h1 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 1 * (n : ℝ) ^ (-((13 : ℝ) / 90 * eta0)))
        atTop (𝓝 0) :=
      tendsto_log_pow_mul_rpow_neg_atTop 1 (by norm_num [eta0])
    have hs := (h0.add h1).const_mul (34 * (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2))
    rw [add_zero, mul_zero] at hs
    refine hs.congr fun n => ?_
    rw [pow_one]; ring
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hmain_lim.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num),
    h0_lim.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num)] with
    n hn1 hmain_le h0_le
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  intro t _ M_ref hM hM_le drift hdrift
  have hsum1 : (∑ r ∈ Finset.range t, |drift r|) ≤
      (2 * M_ref * qlongStepConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) *
        (∑ r ∈ Finset.range t, (certifiedPlan cutoff0 eta0 n).increment r) +
      (2 * M_ref * (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) * (n : ℝ) ^ (-eta0 / 5)) *
        (∑ r ∈ Finset.range t, (if r = 0 then (1 : ℝ) else 0)) := by
    calc
      (∑ r ∈ Finset.range t, |drift r|)
        ≤ ∑ r ∈ Finset.range t,
            ((qlongStepConst * (certifiedPlan cutoff0 eta0 n).increment r *
                (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) +
              (if r = 0 then (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) *
                (n : ℝ) ^ (-eta0 / 5) else 0)) * (2 * M_ref)) :=
          Finset.sum_le_sum fun r hr => hdrift r (Finset.mem_range.mp hr)
      _ = (∑ r ∈ Finset.range t,
            (2 * M_ref * qlongStepConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) *
              (certifiedPlan cutoff0 eta0 n).increment r) +
          (∑ r ∈ Finset.range t,
            (2 * M_ref * (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) * (n : ℝ) ^ (-eta0 / 5)) *
              (if r = 0 then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> ring
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hB0 : ∑ r ∈ Finset.range t, (certifiedPlan cutoff0 eta0 n).increment r ≤ B0 := by
    simpa only [certifiedPlan_increment_eq] using NibbleMedLineGamma.certifiedSchedule_prefix_increment_le_B0 n t hn1
  have h0_sum : ∑ r ∈ Finset.range t, (if r = 0 then (1 : ℝ) else 0) ≤ 1 := by
    cases t with
    | zero => simp
    | succ q =>
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0; simp [hr0]
      · simp
  have hmain_bound : (2 * M_ref * qlongStepConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) *
      (∑ r ∈ Finset.range t, (certifiedPlan cutoff0 eta0 n).increment r) ≤
      (1 / 8) * (n : ℝ) ^ (-(eta0 / 18)) := by
    have hcoef_nn : 0 ≤ 2 * M_ref * qlongStepConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM) qlongStepConst_nonneg)
        (by linarith)) (Real.rpow_nonneg hn_pos.le _)
    have hB0_nn : 0 ≤ B0 :=
      (Finset.sum_nonneg fun r _ => certified_increment_nonneg n r).trans hB0
    have hM2 : 2 * M_ref ≤ 2 * (17 * (1 + Real.log (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hM_le zero_le_two
    have hstep1 : (2 * M_ref * qlongStepConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) *
        (∑ r ∈ Finset.range t, (certifiedPlan cutoff0 eta0 n).increment r) ≤
        (2 * (17 * (1 + Real.log (n : ℝ))) * qlongStepConst * (1 + Real.log (n : ℝ)) *
          (n : ℝ) ^ (-(eta0 / 8))) * B0 :=
      (mul_le_mul_of_nonneg_left hB0 hcoef_nn).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hM2 qlongStepConst_nonneg)
              (by linarith))
            (Real.rpow_nonneg hn_pos.le _))
          hB0_nn)
    have hpow : (n : ℝ) ^ (-(eta0 / 8)) =
        (n : ℝ) ^ (-((5 : ℝ) / 72 * eta0)) * (n : ℝ) ^ (-(eta0 / 18)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have heq : (2 * (17 * (1 + Real.log (n : ℝ))) * qlongStepConst * (1 + Real.log (n : ℝ)) *
        (n : ℝ) ^ (-(eta0 / 8))) * B0 =
        (34 * qlongStepConst * B0 * (1 + Real.log (n : ℝ)) ^ 2 *
          (n : ℝ) ^ (-((5 : ℝ) / 72 * eta0))) * (n : ℝ) ^ (-(eta0 / 18)) := by
      rw [hpow]; ring
    exact (hstep1.trans_eq heq).trans (mul_le_mul_of_nonneg_right hmain_le (Real.rpow_nonneg hn_pos.le _))
  have h0_bound : (2 * M_ref * (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) * (n : ℝ) ^ (-eta0 / 5)) *
      (∑ r ∈ Finset.range t, (if r = 0 then (1 : ℝ) else 0)) ≤
      (1 / 8) * (n : ℝ) ^ (-(eta0 / 18)) := by
    have hcoef_nn : 0 ≤ 2 * M_ref * (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) * (n : ℝ) ^ (-eta0 / 5) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM)
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)))
        (Real.rpow_nonneg hn_pos.le _)
    have hstep1 := (mul_le_mul_of_nonneg_left h0_sum hcoef_nn).trans_eq (mul_one _)
    have hstep2 : 2 * M_ref * (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) * (n : ℝ) ^ (-eta0 / 5) ≤
        2 * (17 * (1 + Real.log (n : ℝ))) * (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) *
          (n : ℝ) ^ (-eta0 / 5) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le zero_le_two)
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)))
        (Real.rpow_nonneg hn_pos.le _)
    have hpow : (n : ℝ) ^ (-eta0 / 5) =
        (n : ℝ) ^ (-((13 : ℝ) / 90 * eta0)) * (n : ℝ) ^ (-(eta0 / 18)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have heq : 2 * (17 * (1 + Real.log (n : ℝ))) * (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) *
        (n : ℝ) ^ (-eta0 / 5) =
        (34 * (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) * (1 + Real.log (n : ℝ)) *
          (n : ℝ) ^ (-((13 : ℝ) / 90 * eta0))) * (n : ℝ) ^ (-(eta0 / 18)) := by
      rw [hpow]; ring
    exact hstep1.trans ((hstep2.trans_eq heq).trans (mul_le_mul_of_nonneg_right h0_le (Real.rpow_nonneg hn_pos.le _)))
  linarith only [hsum1, hmain_bound, h0_bound]

end StepDriftAndGronwall

end NibbleQlongDrift
