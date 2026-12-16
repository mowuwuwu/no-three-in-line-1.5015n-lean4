import NibbleP0Drift
import NibbleP0Freedman
import NibbleQlongJumpBounds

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

open NibbleP0MassBridge NibbleP0Observable NibbleP0Drift NibbleP0SamplingMass NibbleP0Freedman

namespace NibbleP0Assembly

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

lemma p0_path_state_before (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool)
    (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (r : ℕ) (st : ExposureState sc) (bits : sc.grid → Bool) :
    ∀ j < k, (roundExposurePath sc order hk active score r st bits j).state = st.state := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hjk
    have hm : (k * r + j) % k = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [roundExposurePath, bitAdvance, hm, show j + 1 ≠ k by omega, ite_false]
    exact ih (by omega)

/-- A one-round bound using only active-bit gap control.  The gap condition is
    needed on active states, not on the full unrevealed part of a stopped path. -/
theorem p0_round_variation_increment_le {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k)
    (act : ℕ → ExposureState (sc₀ n) → Bool)
    (score : ℕ → State → ((sc₀ n).grid → Bool) → ℝ)
    (r : ℕ) (st : ExposureState (sc₀ n)) (bits : (sc₀ n).grid → Bool)
    (hinc : 0 ≤ (sc₀ n).increment r) (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival r v)
    (hr : Reachable (sc₀ n) r 0 initial st.state)
    (hgp : GoodPrefix (sc₀ n) (P n) r st.state)
    (hgap : ∀ e : ExposureState (sc₀ n), ∀ j < k, act (k * r + j) e = true →
      |BernoulliDoobExposure.gap (roundProbs (sc₀ n) r e.state) (revealed order (k * r + j))
        e.bits (coordinate order hk (k * r + j)) (score r e.state)| ≤ M_P0 n) :
    (roundExposurePath (sc₀ n) order hk act score r st bits k).variation - st.variation ≤
      M_P0 n ^ 2 * (2 * (n : ℝ) * (sc₀ n).increment r) := by
  have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial _ hr (fun _ => zero_le_one)
  refine le_trans (roundExposurePath_variation_le_mul_sum_probs (sc₀ n) order hk act score
    r st bits (M_P0 n) (M_P0_pos hn).le (roundProbs_nonneg _ _ _ hinc hshort hlong)
    (roundProbs_le_one _ _ _) ?_) (mul_le_mul_of_nonneg_left
      (sum_roundProbs_le_of_goodPrefix hn st.state hr hgp) (sq_nonneg _))
  intro j hj
  dsimp only
  intro ha
  have h := hgap (roundExposurePath (sc₀ n) order hk act score r st bits j) j hj ha
  rw [p0_path_state_before _ order hk act score r st bits j hj] at h
  exact h

/-- Telescope the variation increments and use the certified schedule budget. -/
theorem p0_prefix_variation_le {n : ℕ} (hn : 1 ≤ n) (S : ℕ) (v : ℕ → ℝ) (h0 : v 0 = 0)
    (hstep : ∀ r < S, v (r + 1) - v r ≤
      M_P0 n ^ 2 * (2 * (n : ℝ) * (sc₀ n).increment r)) :
    v S ≤ V_P0 n := by
  have hsum := Finset.sum_le_sum (s := Finset.range S)
    (fun r hr => hstep r (Finset.mem_range.mp hr))
  rw [Finset.sum_range_sub, h0, sub_zero] at hsum
  exact hsum.trans ((sum_sampling_variation_budget_le hn S (M_P0 n)).trans
    (p0_variation_budget_le_V_P0 hn))

end NibbleP0Assembly
