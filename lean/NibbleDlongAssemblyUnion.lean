import NibbleDlongAssemblyMass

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

attribute [local irreducible] activeVertices longNeighborhoodWeight discreteLongNeighborhoodAt

theorem terminal_test (n m : ℕ) (hm : R₀ n ≤ m) (v : Point) (s : State) :
    dlongTest n v m s := by
  unfold dlongTest
  rw [longNeighborhoodWeight_eq_zero_of_rounds_le n m s v hm]
  exact add_nonneg (dlongTarget_nonneg _ _ _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

set_option maxHeartbeats 70000 in
theorem scale_card {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (hn_pos : (0 : ℝ) < n) (hc_le : C ≤ n)
    (I : Finset Point) (hsub : I ⊆ RawNibbleTarget.grid n) :
    (I.card : ℝ) * (C * (n : ℝ) ^ (-20 : ℝ)) ≤ (n : ℝ) ^ (-17 : ℝ) := by
  have hcard : (I.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hg : (RawNibbleTarget.grid n).card = n ^ 2 := by simp [RawNibbleTarget.grid, sq]
    exact_mod_cast (Finset.card_le_card hsub).trans_eq hg
  calc
    _ ≤ (n : ℝ) ^ (2 : ℕ) * ((n : ℝ) * (n : ℝ) ^ (-20 : ℝ)) := by
      exact mul_le_mul hcard (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hn_pos.le _))
        (mul_nonneg hC (Real.rpow_nonneg hn_pos.le _)) (sq_nonneg _)
    _ = (n : ℝ) ^ (-17 : ℝ) := by
      have h2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      rw [← h2]
      conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num


theorem stopped_mono (sc : Schedule) (P A B : ℕ → State → Prop) (t : ℕ)
    (hi : ∀ r, 0 ≤ sc.increment r) (hs : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (himp : ∀ s, B (t + 1) s → A (t + 1) s) :
    stoppedFailureMass sc P A t ≤ stoppedFailureMass sc P B t := by
  unfold stoppedFailureMass
  apply expectationFrom_le_of_le sc _ _ (t + 1) 0 initial
    (fun r _ _ => hi r) (fun r _ _ => hs r) (fun _ => zero_le_one)
  intro s
  by_cases h : GoodPrefix sc P t s ∧ ¬ A (t + 1) s
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, fun hall => h.2 (himp s hall)⟩]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

end NibbleDlongAssembly
