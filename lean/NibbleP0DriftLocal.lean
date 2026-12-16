import NibbleP0SamplingMass

/-! Local one-step conditional drift bound and drift rate definitions for `p0Observable`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 500000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds NibbleRectanglePlan
open NibblePlanSubdivision NibbleLongHarmonicObservables NibblePhiBounds NibbleMedDirectionBudget
open NibbleCertifiedLineLoad NibbleGammaEventOne NibbleClockHorizonClosure
open NibbleAggregateClosure NibbleAggregatePlanClosure NibbleReachableExpectation
open NibbleMedLineGamma NibbleG4RoundDrift NibbleG4PredictableStep NibbleG4CertifiedRoundDrift
open NibbleG3shortClosure NibbleG3shortFreedman NibbleCertifiedActiveCountClosure
open NibbleCertifiedG4Active NibbleG4FirstFailure NibbleFirstFailureUnion NibbleCertifiedG4MedClosure NibbleAsymptoticRates NibbleShortSurvivalClosure
open NibbleGammaSystem NibbleGammaPairBounds NibbleRoundDriftProbability
open NibbleP0MassBridge NibbleP0RectangleBounds NibbleP0Observable NibbleP0SamplingMass
open Bench.Tier1ODE NoThreeInLine.HarmonicLine PrefixBernoulli Filter
open scoped BigOperators Classical Topology

namespace NibbleP0Drift

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst UShort cShortGap

private theorem isOpen_of_transition_open (sc : Schedule) (r : ℕ) (st : State)
    (bits : sc.grid → Bool) {w : Point}
    (ho : OpenFlipWitness.IsOpen ((transition sc r st bits).raw : Set Point) w) :
    OpenFlipWitness.IsOpen (st.raw : Set Point) w := by
  have hsub : st.raw ⊆ (transition sc r st bits).raw := Finset.subset_union_left
  refine ⟨fun hw => ho.1 (hsub hw), fun a ha b hb hab hdet =>
    ho.2 a (hsub ha) b (hsub hb) hab hdet⟩

/-- Abstract two-sided one-step conditional drift bound for `p0Observable`. -/
theorem p0Observable_step_drift_le {n r horizon : ℕ} (hcut : cutoff0 ≤ n)
    (hrh : r + 1 ≤ horizon) (st : State)
    (hlong : ∀ z, 0 < st.longSurvival z)
    (hR : ∀ w ∈ (certifiedPlan cutoff0 eta0 n).grid ∩ (certifiedPlan cutoff0 eta0 n).rectangle horizon,
      OpenFlipWitness.IsOpen (st.raw : Set Point) w →
      1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st w)
    (δ : Point → Point → ℝ)
    (hδ : ∀ w ∈ (certifiedPlan cutoff0 eta0 n).grid ∩ (certifiedPlan cutoff0 eta0 n).rectangle horizon,
      OpenFlipWitness.IsOpen (st.raw : Set Point) w →
      ∀ d ∈ shortDirections cutoff0,
        let plan := certifiedPlan cutoff0 eta0 n
        |shortSampleMass plan r st w d - shortLoadStep plan r w d / psi (clock (load plan w d r))| ≤ δ w d) :
    let plan := certifiedPlan cutoff0 eta0 n
    let sc := schedule plan
    |expectationFrom sc (fun out => p0Observable plan (r + 1) horizon out) 1 r st -
      p0Observable plan r horizon st| ≤
      (1 / (plan.side : ℝ)) *
        ∑ w ∈ (plan.grid ∩ plan.rectangle horizon).filter (fun w => OpenFlipWitness.IsOpen (st.raw : Set Point) w),
          (certifiedVertexCap * exceptionalDrawMean sc r st w +
            certifiedShortProductError n r st w (δ w)) / compensator sc r st w := by
  intro plan sc
  have hinc : 0 ≤ plan.increment r := certified_increment_nonneg n r
  have hincSc : 0 ≤ sc.increment r := by
    rw [show sc = certifiedSchedule cutoff0 eta0 n from NibbleP0Observable.schedule_certifiedPlan_eq n,
      ← NibbleMedLineGamma.certifiedPlan_increment_eq n r]
    exact hinc
  have hshortSc : ∀ z, 0 ≤ sc.shortSurvival r z :=
    fun z => schedule_shortSurvival_nonneg plan r z
  have hp0 : ∀ z, 0 ≤ roundProbs sc r st z :=
    roundProbs_nonneg sc r st hincSc hshortSc (fun z => (hlong z).le)
  have hp1 : ∀ z, roundProbs sc r st z ≤ 1 := roundProbs_le_one sc r st
  have hexp1 : expectationFrom sc (fun out => p0Observable plan (r + 1) horizon out) 1 r st =
      ∑ bits : sc.grid → Bool, roundLaw sc r st bits *
        p0Observable plan (r + 1) horizon (transition sc r st bits) := by
    simp [expectationFrom]
  rw [hexp1]
  unfold p0Observable
  have hpush : (∑ bits : sc.grid → Bool, roundLaw sc r st bits *
        ((1 / (plan.side : ℝ)) * ∑ w ∈ plan.grid ∩ plan.rectangle horizon,
          if OpenFlipWitness.IsOpen ((transition sc r st bits).raw : Set Point) w then
            vertexHarmonic plan (transition sc r st bits).raw (r + 1) horizon w /
              compensator sc (r + 1) (transition sc r st bits) w
          else 0)) -
      (1 / (plan.side : ℝ)) * ∑ w ∈ plan.grid ∩ plan.rectangle horizon,
        (if OpenFlipWitness.IsOpen (st.raw : Set Point) w then
          vertexHarmonic plan st.raw r horizon w / compensator sc r st w
        else 0) =
      (1 / (plan.side : ℝ)) * ∑ w ∈ (plan.grid ∩ plan.rectangle horizon).filter
          (fun w => OpenFlipWitness.IsOpen (st.raw : Set Point) w),
        ((∑ bits : sc.grid → Bool, roundLaw sc r st bits *
            actualVertex plan r horizon st w bits) -
          vertexHarmonic plan st.raw r horizon w) / compensator sc r st w := by
    have h1 : (∑ bits : sc.grid → Bool, roundLaw sc r st bits *
        ((1 / (plan.side : ℝ)) * ∑ w ∈ plan.grid ∩ plan.rectangle horizon,
          if OpenFlipWitness.IsOpen ((transition sc r st bits).raw : Set Point) w then
            vertexHarmonic plan (transition sc r st bits).raw (r + 1) horizon w /
              compensator sc (r + 1) (transition sc r st bits) w
          else 0)) =
        (1 / (plan.side : ℝ)) * ∑ w ∈ plan.grid ∩ plan.rectangle horizon,
          ∑ bits : sc.grid → Bool, roundLaw sc r st bits *
            (if OpenFlipWitness.IsOpen ((transition sc r st bits).raw : Set Point) w then
              vertexHarmonic plan (transition sc r st bits).raw (r + 1) horizon w /
                compensator sc (r + 1) (transition sc r st bits) w
            else 0) := by
      have hLHS : ∀ bits : sc.grid → Bool,
          roundLaw sc r st bits *
            ((1 / (plan.side : ℝ)) * ∑ w ∈ plan.grid ∩ plan.rectangle horizon,
              if OpenFlipWitness.IsOpen ((transition sc r st bits).raw : Set Point) w then
                vertexHarmonic plan (transition sc r st bits).raw (r + 1) horizon w /
                  compensator sc (r + 1) (transition sc r st bits) w
              else 0) =
          ∑ w ∈ plan.grid ∩ plan.rectangle horizon,
            (1 / (plan.side : ℝ)) * (roundLaw sc r st bits *
              (if OpenFlipWitness.IsOpen ((transition sc r st bits).raw : Set Point) w then
                vertexHarmonic plan (transition sc r st bits).raw (r + 1) horizon w /
                  compensator sc (r + 1) (transition sc r st bits) w
              else 0)) := by
        intro bits
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      simp_rw [hLHS]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]
    rw [h1, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    by_cases ho : OpenFlipWitness.IsOpen (st.raw : Set Point) w
    · rw [ite_eq_left ho, ite_eq_left ho]
      have hcomp_pos : 0 < compensator sc r st w := by
        unfold compensator
        rw [schedule_shortSurvival_eq]
        exact mul_pos (shortWeight_pos plan r w) (hlong w)
      have hterm : ∀ bits : sc.grid → Bool,
          (if OpenFlipWitness.IsOpen ((transition sc r st bits).raw : Set Point) w then
            vertexHarmonic plan (transition sc r st bits).raw (r + 1) horizon w /
              compensator sc (r + 1) (transition sc r st bits) w
          else 0) = actualVertex plan r horizon st w bits / compensator sc r st w := by
        intro bits
        unfold actualVertex
        dsimp only
        split_ifs
        · dsimp only [sc]
          rw [← mul_div_assoc, div_div, mul_div_mul_right _ _ hcomp_pos.ne']
        · rw [zero_div]
      simp_rw [hterm, ← mul_div_assoc]
      rw [← Finset.sum_div, ← sub_div]
    · rw [ite_eq_right ho, ite_eq_right ho, sub_zero]
      refine Finset.sum_eq_zero fun bits _ => ?_
      have hnot : ¬ OpenFlipWitness.IsOpen ((transition sc r st bits).raw : Set Point) w :=
        fun h => ho (isOpen_of_transition_open sc r st bits h)
      rw [ite_eq_right hnot, mul_zero]
  rw [hpush, abs_mul, abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (Nat.cast_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
  obtain ⟨hw_mem, ho⟩ := Finset.mem_filter.mp hw
  have hcomp_pos : 0 < compensator sc r st w := by
    unfold compensator
    rw [schedule_shortSurvival_eq]
    exact mul_pos (shortWeight_pos plan r w) (hlong w)
  rw [abs_div, abs_of_pos hcomp_pos]
  refine div_le_div_of_nonneg_right ?_ hcomp_pos.le
  have hRw : 1 / 2 ≤ longRatio plan r st w := hR w hw_mem ho
  have hRw_ne : longRatio plan r st w ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) hRw)
  have hproxy_exp := vertexProxy_expect plan r horizon st w hRw_ne
  have hshort_drift := certified_shortProduct_drift_le hcut hrh st w ho (fun z => (hlong z).le)
    (δ w) (hδ w hw_mem ho)
  dsimp only at hshort_drift
  have hB : ∀ bits, vertexProxy plan r horizon st w bits ∈ Set.Icc 0 certifiedVertexCap :=
    fun bits => certified_vertexProxy_range hcut hrh st w hRw bits
  have hdiff_exp : |(∑ bits, roundLaw sc r st bits * actualVertex plan r horizon st w bits) -
      (∑ bits, roundLaw sc r st bits * vertexProxy plan r horizon st w bits)| ≤
      certifiedVertexCap * exceptionalDrawMean sc r st w := by
    rw [← Finset.sum_sub_distrib]
    have hsub_eq : ∀ bits, roundLaw sc r st bits * actualVertex plan r horizon st w bits -
        roundLaw sc r st bits * vertexProxy plan r horizon st w bits =
        roundLaw sc r st bits * (actualVertex plan r horizon st w bits - vertexProxy plan r horizon st w bits) :=
      fun bits => by ring
    simp_rw [hsub_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ bits, |roundLaw sc r st bits *
        (actualVertex plan r horizon st w bits - vertexProxy plan r horizon st w bits)| ≤
        ∑ bits, roundLaw sc r st bits * (certifiedVertexCap * exceptionalDrawCount sc r st w bits) := by
      refine Finset.sum_le_sum fun bits _ => ?_
      have hlaw_nn : 0 ≤ roundLaw sc r st bits := by
        rw [roundLaw_eq_law]
        exact law_nonneg (roundProbs sc r st) hp0 hp1 bits
      rw [abs_mul, abs_of_nonneg hlaw_nn]
      exact mul_le_mul_of_nonneg_left
        (abs_actualVertex_sub_proxy_le plan r horizon st w (hlong w).ne' hRw_ne ho hB bits)
        hlaw_nn
    refine hle.trans_eq ?_
    have hpull : (∑ bits, roundLaw sc r st bits *
        (certifiedVertexCap * exceptionalDrawCount sc r st w bits)) =
        certifiedVertexCap * expect (roundProbs sc r st) (exceptionalDrawCount sc r st w) := by
      unfold expect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun bits _ => ?_
      rw [roundLaw_eq_law]; ring
    rw [hpull, expect_exceptionalDrawCount]
  calc
    |(∑ bits, roundLaw sc r st bits * actualVertex plan r horizon st w bits) -
        vertexHarmonic plan st.raw r horizon w|
      = |((∑ bits, roundLaw sc r st bits * actualVertex plan r horizon st w bits) -
            (∑ bits, roundLaw sc r st bits * vertexProxy plan r horizon st w bits)) +
          ((∑ bits, roundLaw sc r st bits * vertexProxy plan r horizon st w bits) -
            vertexHarmonic plan st.raw r horizon w)| := by ring_nf
    _ ≤ |(∑ bits, roundLaw sc r st bits * actualVertex plan r horizon st w bits) -
            (∑ bits, roundLaw sc r st bits * vertexProxy plan r horizon st w bits)| +
          |(∑ bits, roundLaw sc r st bits * vertexProxy plan r horizon st w bits) -
            vertexHarmonic plan st.raw r horizon w| := abs_add_le _ _
    _ ≤ certifiedVertexCap * exceptionalDrawMean sc r st w +
          certifiedShortProductError n r st w (δ w) := by
      refine add_le_add hdiff_exp ?_
      rw [hproxy_exp]
      have hcut_eq : plan.cutoff = cutoff0 := by
        dsimp only [plan]
        unfold certifiedPlan subdividedPlan
        rfl
      rw [hcut_eq]
      exact hshort_drift

/-- Leading drift constant for `p0Observable`. -/
noncomputable def p0MainConst : ℝ :=
  (((shortDirections cutoff0).card : ℝ) * shortFactorCap ^ ((shortDirections cutoff0).card + 1) *
    (2 + UShort) * (2 * Real.exp UShort)) / certifiedHarmonicLower

/-- Secondary drift constant for `p0Observable`. -/
noncomputable def p0SecConst : ℝ :=
  (certifiedVertexCap * (1 + activeCodegConst) +
    ((shortDirections cutoff0).card : ℝ) * shortFactorCap ^ ((shortDirections cutoff0).card + 1) *
      (2 * (4 * Real.exp UShort + 1) ^ 2 + (2 + UShort) * (1 + 4 / cShortGap ^ 3))) /
    certifiedHarmonicLower

theorem p0MainConst_nonneg : 0 ≤ p0MainConst := by
  unfold p0MainConst
  have h1 : 0 ≤ shortFactorCap := zero_le_one.trans one_le_shortFactorCap
  have h2 : 0 ≤ 2 + UShort := by linarith [UShort_nonneg]
  have h3 : 0 < certifiedHarmonicLower := certifiedHarmonicLower_pos
  positivity

theorem p0SecConst_nonneg : 0 ≤ p0SecConst := by
  unfold p0SecConst
  have h1 : 0 ≤ shortFactorCap := zero_le_one.trans one_le_shortFactorCap
  have h2 : 0 ≤ 2 + UShort := by linarith [UShort_nonneg]
  have h3 : 0 < certifiedHarmonicLower := certifiedHarmonicLower_pos
  have h4 : 0 < cShortGap := cShortGap_pos
  have h5 : 0 ≤ certifiedVertexCap := by
    unfold certifiedVertexCap
    positivity
  have h6 : 0 ≤ activeCodegConst := activeCodegConst_nonneg
  positivity

/-- Two-sided step drift rate coefficient at `(n, r)` for `p0Observable`. -/
noncomputable def p0DriftRate (n r : ℕ) : ℝ :=
  p0MainConst * (certifiedPlan cutoff0 eta0 n).increment r * g3ShortErrCoeff n r +
    p0SecConst * (certifiedPlan cutoff0 eta0 n).increment r * (1 + Real.log (n : ℝ)) *
      (n : ℝ) ^ (-eta0 / 5)

theorem p0DriftRate_nonneg (n r : ℕ) : 0 ≤ p0DriftRate n r := by
  unfold p0DriftRate
  have hinc := certified_increment_nonneg n r
  have hm := p0MainConst_nonneg
  have hs := p0SecConst_nonneg
  have he := g3ShortErrCoeff_nonneg n r
  have hrp : 0 ≤ (n : ℝ) ^ (-eta0 / 5) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hlog : 0 ≤ 1 + Real.log (n : ℝ) := by
    cases n with
    | zero => simp [Real.log_zero]
    | succ m =>
      have : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
      linarith
  exact add_nonneg (mul_nonneg (mul_nonneg hm hinc) he)
    (mul_nonneg (mul_nonneg (mul_nonneg hs hinc) hlog) hrp)

end NibbleP0Drift
