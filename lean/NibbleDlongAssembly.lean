import NibbleDlongAssemblyUnion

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

noncomputable def bDlong (n : ℕ) : ℝ := (R₀ n : ℝ) * (n : ℝ) ^ (-17 : ℝ)

attribute [local irreducible] activeVertices longNeighborhoodWeight discreteLongNeighborhoodAt
attribute [local irreducible] certifiedRounds stoppedFailureMass


set_option maxHeartbeats 30000 in
private theorem of_tests (n m : ℕ) (s : State)
    (h : ∀ v ∈ activeVertices n m, dlongTest n v m s) : Dlong n m s := by
  unfold Dlong discreteLongNeighborhood
  unfold dlongTest dlongTarget at h
  exact h

set_option maxHeartbeats 40000 in
private theorem round_union {n t : ℕ} {C : ℝ} (hC : 0 ≤ C) (hn : (0 : ℝ) < n)
    (hc : C ≤ n) (hi : ∀ r, 0 ≤ (sc₀ n).increment r)
    (hs : ∀ r v, 0 ≤ (sc₀ n).shortSurvival r v)
    (single : t + 1 < R₀ n → ∀ v ∈ activeVertices n (t + 1),
      stoppedFailureMass (sc₀ n) (P n) (dlongTest n v) t ≤ C * (n : ℝ) ^ (-20 : ℝ)) :
    stoppedFailureMass (sc₀ n) (P n) (Dlong n) t ≤ (n : ℝ) ^ (-17 : ℝ) := by
  suffices h : ∀ I : Finset Point, I ⊆ RawNibbleTarget.grid n →
      (∀ s, (∀ p ∈ I, dlongTest n p (t + 1) s) → Dlong n (t + 1) s) →
      (∀ p ∈ I, stoppedFailureMass (sc₀ n) (P n) (dlongTest n p) t ≤ C * (n : ℝ) ^ (-20 : ℝ)) →
      stoppedFailureMass (sc₀ n) (P n) (Dlong n) t ≤ (n : ℝ) ^ (-17 : ℝ) by
    rcases lt_or_ge (t + 1) (R₀ n) with hm | hm
    · exact h _ (activeVertices_subset_grid n (t + 1)) (of_tests n (t + 1)) (single hm)
    · exact h ∅ (Finset.empty_subset _) (fun s _ => of_tests n (t + 1) s
        (fun v _ => terminal_test n (t + 1) hm v s)) (fun p hp => (Finset.notMem_empty p hp).elim)
  intro I hsub himp heach
  exact (stopped_mono (sc₀ n) (P n) (Dlong n) (fun q s => ∀ p ∈ I, dlongTest n p q s) t hi hs himp).trans
    ((stoppedFailureMass_le_card_mul I (P n) (dlongTest n) (sc₀ n) t
      (C * (n : ℝ) ^ (-20 : ℝ)) hi hs heach).trans (scale_card hC hn hc I hsub))

set_option maxHeartbeats 90000 in
theorem dlong_componentMass_sum_le :
    ∀ᶠ n : ℕ in atTop,
      ∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.dlong ≤ bDlong n := by
  obtain ⟨C, hC, hsingle⟩ := dlong_single_stoppedFailureMass_le
  filter_upwards [hsingle, eventually_ge_atTop (1 : ℕ), eventually_ge_atTop (Nat.ceil C),
    certifiedSchedule_setup cutoff0 eta0] with n hsingle hn1 hCn hsetup
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hc_le : C ≤ (n : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast hCn)
  let U := Finset.range (R₀ n)
  have hround_le : ∀ t ∈ U, componentMass compSet (compPred n) n t Comp.dlong ≤ (n : ℝ) ^ (-17 : ℝ) := by
    intro t ht
    have htR : t < R₀ n := Finset.mem_range.mp ht
    exact round_union (n := n) (t := t) hC hn_pos hc_le hinc hshort (hsingle t htR)
  calc
    _ ≤ ∑ _t ∈ U, (n : ℝ) ^ (-17 : ℝ) := Finset.sum_le_sum hround_le
    _ = bDlong n := by simp [U, bDlong]

theorem bDlong_tendsto_zero : Tendsto bDlong atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (certifiedRounds eta0 n : ℝ) * (n : ℝ) ^ (-17 : ℝ)) atTop (𝓝 0)
  simpa only [one_mul] using
    eventually_round_sum_power_tendsto_zero (C := 1) (A := 17) zero_le_one (by norm_num [eta0])

end NibbleDlongAssembly




