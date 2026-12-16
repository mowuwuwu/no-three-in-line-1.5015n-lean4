import NibbleDlongAssemblyBase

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
attribute [local irreducible] dlongCapConst
set_option maxHeartbeats 100000 in
theorem selected_quad {n r m : ℕ} (v z : Point) (s : State)
    (rev : Finset (sc₀ n).grid) (b d : (sc₀ n).grid → Bool)
    (hs : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w) (hl : ∀ w, 0 ≤ s.longSurvival w)
    (ha : ∀ u ∈ rev, u.val ∈ candidates (sc₀ n) r s → b u = d u) :
    GammaMinusOneTail.quadScore (event6Matrix (sc₀ n) r s (aStar0 n) v z ((sc₀ n).rectangle m))
      (fun u => decide (u ∈ rev ∧ b u = true)) ≤
    GammaMinusOneTail.quadScore (event6Matrix (sc₀ n) r s (aStar0 n) v z ((sc₀ n).rectangle m)) d := by
  refine dlong_prefix_quad rev b d _ (event6Matrix_nonneg _ _ _ _ _ _ _ hs hl) ?_
  intro u w hn
  constructor
  · intro hu
    exact ha u hu (by by_contra he; exact hn (by simp [event6Matrix, he]))
  · intro hw
    exact ha w hw (by by_contra he; exact hn (by simp [event6Matrix, he]))

end NibbleDlongAssembly
