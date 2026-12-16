import NibbleDlongJumpBounds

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

open NibbleDlongDrift NibbleDlongBitExposure NibbleDlongExceptions
open NibbleDlongExtraExceptions NibbleDlongJumpBounds
namespace NibbleDlongAssembly

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst
attribute [local irreducible] qlongAConst qlongBConst qlongStepConst
attribute [local irreducible] compStepRatio wMaxConst
attribute [local irreducible] qlongLineOrder qlongActOrder


attribute [local irreducible] CM_qlong CV_qlong qlongVarPerRoundConst offDiagFutureConst

attribute [local irreducible] event5bMeanConst event6Order CM_dlong

theorem target_cap {n : ℕ} (hn : 1 ≤ n) (m r : ℕ) (v : Point) :
    dlongTarget n m r v + 1 ≤ dlongCapConst * (1 + Real.log (n : ℝ)) := by
  let plan := certifiedPlan cutoff0 eta0 n
  let L := 1 + Real.log (n : ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hn))
  have h : dlongTarget n m r v ≤ (∑ i ∈ Finset.range r, plan.increment i) * (16 * L) := by
    induction r with
    | zero => simp [dlongTarget_initial]
    | succ r ih =>
      rw [dlongTarget_succ, Finset.sum_range_succ, add_mul]
      exact add_le_add ih (mul_le_mul_of_nonneg_left
        (discreteLongPairWeight_le_16_qlong hn (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn) v r m)
        (certified_increment_nonneg n r))
  have hB : ∑ i ∈ Finset.range r, plan.increment i ≤ B0 := by
    simpa only [plan, NibbleMedLineGamma.certifiedPlan_increment_eq] using
      certifiedSchedule_prefix_increment_le_B0 n r hn
  have h' := h.trans (mul_le_mul_of_nonneg_right hB (by linarith))
  change _ ≤ (16 * B0 + 2) * L
  linarith only [h', hL]

attribute [local irreducible] dlongCapConst

def dlongTest (n : ℕ) (v : Point) (m : ℕ) (s : State) : Prop :=
  longNeighborhoodWeight (sc₀ n) m s (aStar0 n) v ≤
    dlongTarget n m m v + (n : ℝ) ^ (-(eta0 / 20))

def dlongExceptions (n t m : ℕ) (s : State) : Prop :=
  qlongExG2 n t m m s ∨ qlongExLine n t m m s ∨ qlongExAct n t m m s ∨
  qlongEx2 n t s ∨ dlongEx3Long n t m s ∨ dlongEx1 n t s ∨ dlongEx4 n t m s ∨
  dlongEx5a n t m s ∨ dlongEx5b n t s ∨ dlongEx6 n t m s

theorem dlong_prefix_linear {ι : Type} [Fintype ι] (rev : Finset ι) (b d : ι → Bool)
    (w : ι → ℝ) (hn : ∀ u, 0 ≤ w u) (ha : ∀ u ∈ rev, w u ≠ 0 → b u = d u) :
    (∑ u ∈ rev, if b u = true then w u else 0) ≤ WeightedBernoulliChernoff.score w d := by
  unfold WeightedBernoulliChernoff.score
  refine le_trans (b := ∑ u ∈ rev, w u * PrefixBernoulli.bit (d u)) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
      mul_nonneg (hn u) (by cases d u <;> simp [PrefixBernoulli.bit]))
  refine Finset.sum_le_sum fun u hu => ?_
  by_cases h : w u = 0
  · simp [h]
  rw [ha u hu h]
  cases d u <;> simp [PrefixBernoulli.bit]

theorem dlong_prefix_quad {ι : Type} [Fintype ι] [DecidableEq ι] (rev : Finset ι) (b d : ι → Bool)
    (A : ι → ι → ℝ) (hn : ∀ u z, 0 ≤ A u z)
    (ha : ∀ u z, A u z ≠ 0 → (u ∈ rev → b u = d u) ∧ (z ∈ rev → b z = d z)) :
    GammaMinusOneTail.quadScore A (fun u => decide (u ∈ rev ∧ b u = true)) ≤
      GammaMinusOneTail.quadScore A d := by
  have hb (u : ι) (h : u ∈ rev → b u = d u) :
      PrefixBernoulli.bit (decide (u ∈ rev ∧ b u = true)) ≤ PrefixBernoulli.bit (d u) := by
    by_cases hu : u ∈ rev
    · simp [hu, h hu]
    · cases d u <;> simp [hu, PrefixBernoulli.bit]
  unfold GammaMinusOneTail.quadScore
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun z _ => ?_
  by_cases h : A u z = 0
  · simp [h]
  have nn (a : Bool) : 0 ≤ PrefixBernoulli.bit a := by cases a <;> simp [PrefixBernoulli.bit]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hb u (ha u z h).1) (hn u z))
    (hb z (ha u z h).2) (nn _) (mul_nonneg (hn u z) (nn _))

end NibbleDlongAssembly
