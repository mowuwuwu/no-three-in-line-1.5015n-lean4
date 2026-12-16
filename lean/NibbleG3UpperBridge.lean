import NibbleG3MassBridge

/-! One-sided weighted upper-bound reduction for `Comp.g3`.
Since `G3` only requires an upper bound `hittingWeight ≤ g3K * m + g3Floor n`,
the one-sided inequality `medLineGamma * hittingWeight - m ≤ errOf n * max m (g3Floor n)`
suffices on `goodBefore` histories where `psiEffLower ≤ medLineGamma`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000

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
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleG3UpperBridge

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst

/-- Scalar one-sided bridge: `ψ * H - m ≤ e * max m (g3Floor n)` with `psiEffLower ≤ ψ`
and `0 ≤ e ≤ eta0 / 200` implies the exact affine `G3` bound `H ≤ g3K * m + g3Floor n`. -/
theorem g3_affine_of_weighted_upper {n : ℕ} (hn : 1 ≤ n) {H m ψ e : ℝ}
    (hm : 0 ≤ m) (he0 : 0 ≤ e) (he1 : e ≤ eta0 / 200) (hψ : psiEffLower ≤ ψ)
    (hUpper : ψ * H - m ≤ e * max m (g3Floor n)) :
    H ≤ g3K * m + g3Floor n := by
  have hψpos : 0 < ψ := psiEffLower_pos.trans_le hψ
  have hψinv : ψ⁻¹ ≤ psiEffLower⁻¹ := (inv_le_inv₀ hψpos psiEffLower_pos).mpr hψ
  have hf : 0 ≤ g3Floor n := g3Floor_nonneg n
  have hmax : max m (g3Floor n) ≤ m + g3Floor n :=
    max_le (le_add_of_nonneg_right hf) (le_add_of_nonneg_left hm)
  have hmul : ψ * H ≤ (1 + e) * m + e * g3Floor n := by
    have h1 : e * max m (g3Floor n) ≤ e * (m + g3Floor n) :=
      mul_le_mul_of_nonneg_left hmax he0
    linarith
  have hH : H ≤ ψ⁻¹ * (1 + e) * m + ψ⁻¹ * e * g3Floor n := by
    have hdiv : H ≤ ((1 + e) * m + e * g3Floor n) / ψ := by
      rw [le_div_iff₀ hψpos, mul_comm]
      exact hmul
    calc
      H ≤ ((1 + e) * m + e * g3Floor n) / ψ := hdiv
      _ = ψ⁻¹ * (1 + e) * m + ψ⁻¹ * e * g3Floor n := by ring
  have hmain : ψ⁻¹ * (1 + e) * m ≤ g3K * m := by
    have h1 : ψ⁻¹ * (1 + e) ≤ psiEffLower⁻¹ * (1 + e) :=
      mul_le_mul_of_nonneg_right hψinv (by linarith)
    exact mul_le_mul_of_nonneg_right (h1.trans (mainCoef_le_g3K hn he0 he1)) hm
  have hfloor : ψ⁻¹ * e * g3Floor n ≤ g3Floor n := by
    have h1 : ψ⁻¹ * e ≤ psiEffLower⁻¹ * e := mul_le_mul_of_nonneg_right hψinv he0
    exact (mul_le_mul_of_nonneg_right h1 hf).trans (floorCoef_le_g3Floor he0 he1)
  linarith

/-- One-sided weighted medium-line test at `(n, t, s)`. -/
def weightedG3Upper (n t : ℕ) (s : State) : Prop :=
  ∀ v ∈ RawNibbleTarget.grid n,
    ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
      let plan := certifiedPlan cutoff0 eta0 n
      let L := lineVertices plan.grid v d
      let m := ((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side
      (L ∩ s.raw).card ≤ 1 →
        medLineGamma (sc₀ n) L (decode s) t * hittingWeight (sc₀ n) t s L - m ≤
          errOf n * max m (g3Floor n)

/-- On `goodBefore` histories, the one-sided `weightedG3Upper` implies `G3` for all large `n`. -/
theorem eventually_g3_of_weightedG3Upper :
    ∀ᶠ n in atTop, ∀ q s,
      goodBefore (sc₀ n) (P n) q q s →
      weightedG3Upper n q s →
      G3 n q s := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_errOf_le_eta0_div_200,
    medLineGamma_lower_of_goodBefore] with n hn herr hgamma
  intro q s hgood hupper v hv d hd hcard
  let plan := certifiedPlan cutoff0 eta0 n
  let m : ℝ := ((lineVertices (plan.grid ∩ plan.rectangle q) v d).card : ℝ) / plan.side
  have hm : 0 ≤ m := by positivity
  have hψ : psiEffLower ≤ medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode s) q :=
    hgamma q s hgood v hv d hd
  have hbound := g3_affine_of_weighted_upper hn hm (errOf_nonneg n) herr hψ
    (hupper v hv d hd hcard)
  change hittingWeight (sc₀ n) q s (lineVertices plan.grid v d) ≤
    g3K * ((lineVertices (plan.grid ∩ plan.rectangle q) v d).card : ℝ) / plan.side + g3Floor n
  dsimp only [m] at hbound
  rw [← mul_div_assoc] at hbound
  exact hbound

/-- First-failure component mass reduction from `Comp.g3` to the one-sided `weightedG3Upper`. -/
theorem g3_componentMass_le_weightedUpper :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
      componentMass compSet (compPred n) n t Comp.g3 ≤
        stoppedFailureMass (sc₀ n) (P n) (weightedG3Upper n) t := by
  filter_upwards [certifiedSchedule_setup cutoff0 eta0,
    eventually_g3_of_weightedG3Upper] with n hsetup hbridge
  obtain ⟨_, _, hi, hs⟩ := hsetup
  intro t
  change stoppedFailureMass (sc₀ n) (P n) (G3 n) t ≤ _
  unfold stoppedFailureMass
  apply expectationFrom_le_of_reachable (sc₀ n) _ _ (t + 1) 0 initial
    (fun r _ _ => hi r) (fun r _ _ => hs r) (fun _ => zero_le_one)
  intro s _
  by_cases h : GoodPrefix (sc₀ n) (P n) t s ∧ ¬ G3 n (t + 1) s
  · have hb := (goodBefore_target (sc₀ n) (P n) (t + 1) s).mpr h.1
    have hf : ¬ weightedG3Upper n (t + 1) s := fun hw => h.2 (hbridge (t + 1) s hb hw)
    rw [ite_eq_left h, ite_eq_left ⟨h.1, hf⟩]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

end NibbleG3UpperBridge
