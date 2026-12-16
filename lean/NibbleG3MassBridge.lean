import NibbleG3shortAssembly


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

namespace NibbleG3MassBridge
private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst

private theorem unweight {g W m e a : ℝ} (hg : 0 < g)
    (h : |g * W - m| ≤ e * max m a) :
    |W - m / g| ≤ e / g * max m a := by
  have hW : (g * W - m) / g = W - m / g := by
    rw [sub_div, mul_div_cancel_left₀ _ hg.ne']
  rw [← hW, abs_div, abs_of_pos hg, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h hg.le

def weightedG3 (n t : ℕ) (s : State) : Prop :=
  ∀ v ∈ RawNibbleTarget.grid n,
    ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
      let plan := certifiedPlan cutoff0 eta0 n
      let L := lineVertices plan.grid v d
      let m := ((lineVertices (plan.grid ∩ plan.rectangle t) v d).card : ℝ) / plan.side
      (L ∩ s.raw).card ≤ 1 →
        |medLineGamma (sc₀ n) L (decode s) t * hittingWeight (sc₀ n) t s L - m| ≤
          errOf n * max m (g3Floor n)

theorem g3_componentMass_le_weighted :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
      componentMass compSet (compPred n) n t Comp.g3 ≤
        stoppedFailureMass (sc₀ n) (P n) (weightedG3 n) t := by
  filter_upwards [certifiedSchedule_setup cutoff0 eta0, medLineGamma_lower_of_goodBefore,
    eventually_g3_of_manuscript_deviation] with n hsetup hgamma hbridge
  obtain ⟨_, _, hi, hs⟩ := hsetup
  intro t
  change stoppedFailureMass (sc₀ n) (P n) (G3 n) t ≤ _
  unfold stoppedFailureMass
  apply expectationFrom_le_of_reachable (sc₀ n) _ _ (t + 1) 0 initial
    (fun r _ _ => hi r) (fun r _ _ => hs r) (fun _ => zero_le_one)
  intro s hr
  by_cases h : GoodPrefix (sc₀ n) (P n) t s ∧ ¬ G3 n (t + 1) s
  · have hb := (goodBefore_target (sc₀ n) (P n) (t + 1) s).mpr h.1
    have hf : ¬ weightedG3 n (t + 1) s := by
      intro hw
      apply h.2
      apply hbridge _ _ hr hb
      intro v hv d hd hc
      exact unweight (psiEffLower_pos.trans_le (hgamma _ _ hb v hv d hd)) (hw v hv d hd hc)
    rw [ite_eq_left h, ite_eq_left ⟨h.1, hf⟩]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

end NibbleG3MassBridge
