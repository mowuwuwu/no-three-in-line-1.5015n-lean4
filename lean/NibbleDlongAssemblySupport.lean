import NibbleDlongAssemblyQuad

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
attribute [local irreducible] dlongCapConst GammaMinusOneTail.quadScore
attribute [local irreducible] qlongExG2 qlongExLine qlongExAct qlongEx2
attribute [local irreducible] dlongObservable WeightedBernoulliChernoff.score
set_option maxHeartbeats 150000 in
theorem active_of_no_exception {n t m r k step : ℕ} {v : Point} {out : State}
    (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k) (st : ExposureState (sc₀ n))
    (hdiv : step / k = r) (hs : st.state = run (sc₀ n) (decode out) r)
    (hg : dlongRoundGood n t m v r st.state)
    (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w)
    (hnot : ¬ dlongExceptions n t m out)
    (hagree : ∀ u ∈ revealed order step, u.val ∈ candidates (sc₀ n) r st.state →
      st.bits u = decode out r u.val) :
    dlongActive n t m v order hk step st = true := by
  simp only [dlongExceptions, not_or] at hnot
  obtain ⟨_, _, _, _, h3, h1, h4, h5a, h5b, h6⟩ := hnot
  have hg0 := hg
  obtain ⟨hr, hreach, hgp, hp, hf, hv, _⟩ := hg
  have hvG := activeVertices_subset_grid n r hv
  have hl := reachable_longSurvival_nonneg (sc₀ n) r 0 initial _ hreach (fun _ => zero_le_one)
  let d := fun u : (sc₀ n).grid => decode out r u.val
  let rev := revealed order step
  have h3le (w : Point) (hw : w ∈ activeVertices n r) :
      (∑ u ∈ rev, if st.bits u = true then dlongEvent3LongWeight n r m st.state w u else 0) ≤
        dlongEvent3Thresh n := by
    refine (dlong_prefix_linear rev st.bits d _ (dlongEvent3LongWeight_nonneg n r m st.state w hshort hl)
      (fun u hu hn => hagree u hu (by by_contra he; exact hn (by simp [dlongEvent3LongWeight, he])))).trans ?_
    apply le_of_not_gt
    intro h
    apply h3
    refine ⟨r, hr, ?_⟩
    dsimp only
    rw [← hs]
    exact ⟨hgp, hp, hf, w, hw, h⟩
  rw [dlongActive, hdiv, decide_eq_true_eq]
  refine ⟨hg0, ?_, h3le v hv, ?_⟩
  · intro j hj
    have hfull : ((drawn (sc₀ n) r st.state (liftBits (sc₀ n).grid d) ∩
        hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)).card : ℝ) ≤
        (n : ℝ) ^ (eta0 / 10) - 1 := by
      apply le_of_not_gt
      intro h
      apply h1
      refine ⟨r, hr, ?_⟩
      dsimp only
      rw [← hs]
      exact ⟨hgp, hp, j, hj, h⟩
    refine le_trans (Nat.cast_le.mpr ?_) hfull
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro u hu
    obtain ⟨hu, hb, hc, hh⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hc, ?_⟩, hh⟩
    rw [liftBits_at]
    exact (hagree u hu hc).symm.trans hb
  · set z := coordinate order hk step
    intro hz _
    have hza := rectangle_subset_activeVertices n r ((mem_candidates_iff _ _ _ _).mp hz).2.1
    have hzG := activeVertices_subset_grid n r hza
    refine ⟨h3le z.val hza, ?_, ?_, ?_, ?_⟩
    · refine (dlong_prefix_linear rev st.bits d _ (event4Weight_nonneg (sc₀ n) r st.state (aStar0 n)
        v ((sc₀ n).rectangle m) z.val hshort hl)
        (fun u hu hn => hagree u hu (by by_contra he; exact hn (by simp [event4Weight, he])))).trans ?_
      apply le_of_not_gt
      intro h
      apply h4
      refine ⟨r, hr, ?_⟩
      dsimp only
      rw [← hs]
      exact ⟨hgp, hp, hf, v, hvG, z.val, hzG, h⟩
    · refine (dlong_prefix_linear rev st.bits d _ (event5aWeight_nonneg (sc₀ n) r st.state (aStar0 n)
        v z.val ((sc₀ n).rectangle m) hshort hl)
        (fun u hu hn => hagree u hu (by by_contra he; exact hn (by simp [event5aWeight, he])))).trans ?_
      apply le_of_not_gt
      intro h
      apply h5a
      refine ⟨r, hr, ?_⟩
      dsimp only
      rw [← hs]
      exact ⟨hgp, hp, hf, v, hvG, z.val, hzG, h⟩
    · refine (dlong_prefix_linear rev st.bits d _ (event5bWeight_nonneg (sc₀ n) r st.state (aStar0 n)
        z.val)
        (fun u hu hn => hagree u hu (by by_contra he; exact hn (by simp [event5bWeight, he])))).trans ?_
      apply le_of_not_gt
      intro h
      apply h5b
      refine ⟨r, hr, ?_⟩
      dsimp only
      rw [← hs]
      exact ⟨hgp, hp, z.val, hzG, h⟩
    · have hq := selected_quad (n := n) (r := r) (m := m) v z.val st.state rev st.bits d hshort hl hagree
      refine hq.trans ?_
      · apply le_of_not_gt
        intro h
        apply h6
        refine ⟨r, hr, ?_⟩
        dsimp only
        rw [← hs]
        exact ⟨hgp, hp, hf, v, hv, z.val, hzG, h⟩

end NibbleDlongAssembly

