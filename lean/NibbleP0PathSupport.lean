import NibbleP0Variation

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

lemma p0_path_bits_agree (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool)
    (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (r : ℕ) (st : ExposureState sc) (bits : sc.grid → Bool)
    (j : ℕ) (hjk : j < k) :
    ∀ u ∈ revealed order (k * r + j),
      (roundExposurePath sc order hk active score r st bits j).bits u = bits u := by
  intro u hu
  have hagree : ∀ m ≤ k, ∀ i, (order.symm i).val < m →
      (roundExposurePath sc order hk active score r st bits m).bits i = bits i := by
    intro m
    induction m with
    | zero => intro _ _ h; omega
    | succ m ih =>
      intro hmk i hi
      have hmk' : m < k := by omega
      have hm : (k * r + m) % k = m := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmk']
      by_cases heq : i = order ⟨m, hmk'⟩
      · subst heq
        change (bitAdvance sc order hk active score (k * r + m) _ bits).bits _ = _
        simp [bitAdvance, coordinate, hm]
      · have hlt : (order.symm i).val < m := by
          have hne : (order.symm i).val ≠ m := fun h => heq (by
            have : order.symm i = ⟨m, hmk'⟩ := Fin.ext h
            rw [← this, Equiv.apply_symm_apply])
          omega
        change (bitAdvance sc order hk active score (k * r + m) _ bits).bits i = bits i
        simp only [bitAdvance, coordinate, hm, Function.update_of_ne heq]
        exact ih hmk'.le i hlt
  have hm : (k * r + j) % k = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hjk]
  have hlt : (order.symm u).val < j := by
    have hmem := (Finset.mem_filter.mp hu).2
    rw [hm] at hmem
    exact hmem
  exact hagree j hjk.le u hlt

/-- The stopping index is either the first strictly excessive value before the
    target or the target itself. Initial and lower-tail failures are distinct. -/
theorem p0_find_stop (t : ℕ) (a : ℕ → ℝ) (cap : ℝ) (h0 : a 0 ≤ cap) :
    ∃ S : ℕ, 1 ≤ S ∧ S ≤ t + 1 ∧ (∀ r < S, a r ≤ cap) ∧
      (S = t + 1 ∨ (S ≤ t ∧ cap < a S)) := by
  classical
  by_cases h : ∃ r ≤ t, cap < a r
  · have hs := Nat.find_spec h
    refine ⟨Nat.find h, ?_, Nat.le_succ_of_le hs.1, ?_, Or.inr hs⟩
    · by_contra hz
      have heq : Nat.find h = 0 := by omega
      have hgt := hs.2
      rw [heq] at hgt
      exact (not_lt_of_ge h0) hgt
    · intro r hr
      exact le_of_not_gt fun hgt => Nat.find_min h hr ⟨hr.le.trans hs.1, hgt⟩
  · exact ⟨t + 1, Nat.succ_pos _, le_rfl, fun r hr =>
      le_of_not_gt fun hgt => h ⟨r, Nat.le_of_lt_succ hr, hgt⟩, Or.inl rfl⟩

theorem p0_terminal_deviation (n q : ℕ) (s : State) (hf : ¬ p0Count n q s) :
    errOf n * ((((sc₀ n).rectangle q).card : ℝ) / (n : ℝ)) ≤
      |p0Observable (certifiedPlan cutoff0 eta0 n) q q s -
        ((((sc₀ n).rectangle q).card : ℝ) / (n : ℝ))| := by
  rw [p0Observable_terminal, NibbleP0Observable.schedule_certifiedPlan_eq]
  exact (lt_of_not_ge hf).le

theorem p0_abs_value_of_deviation {μ e b obs val : ℝ}
    (hb : b ≤ 1 / 4 * e * μ) (hb0 : 0 < b)
    (hdev : e * μ ≤ |obs - μ|) (hacc : |obs - μ - val| ≤ 1 / 4 * e * μ) :
    b ≤ |val| := by
  linarith only [hb, hb0, hdev, hacc, abs_sub_abs_le_abs_sub (obs - μ) val]

/-- The stopped martingale identity takes the actual one-round expectation,
    so no pointwise drift assumption is needed after the stopping index. -/
theorem p0_value_telescope (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (act : ℕ → ExposureState sc → Bool) (obs : ℕ → State → ℝ)
    (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (hscore : ∀ r s y, score r s y = obs (r+1) (transition sc r s y))
    (S : ℕ) (st : ℕ → ExposureState sc) (bits : ℕ → sc.grid → Bool)
    (h0 : st 0 = initialExposure sc)
    (hnext : ∀ r < S, st (r+1) = roundExposurePath sc order hk act score r (st r) (bits r) k)
    (hact : ∀ r < S, ∀ j < k,
      act (k*r+j) (roundExposurePath sc order hk act score r (st r) (bits r) j) = true)
    (μ : ℝ) (hμ : obs 0 (st 0).state = μ) (budget : ℕ → ℝ)
    (hdrift : ∀ r < S,
      |expectationFrom sc (obs (r+1)) 1 r (st r).state - obs r (st r).state| ≤ budget r) :
    |obs S (st S).state - μ - (st S).value| ≤ ∑ r ∈ Finset.range S, budget r := by
  let drift := fun r => expectationFrom sc (obs (r+1)) 1 r (st r).state - obs r (st r).state
  refine accumulated_drift_le (fun q => obs q (st q).state) (fun _ => μ)
    (fun q => (st q).value) drift budget S ?_ ?_ hdrift
  · rw [hμ, sub_self, h0]; rfl
  · intro r hr
    have hstep := roundExposurePath_value sc order hk act score r (st r) (bits r) (hact r hr)
    have hval : (st (r+1)).value = (st r).value +
        (score r (st r).state (bits r) -
          ∑ y : sc.grid → Bool, roundLaw sc r (st r).state y * score r (st r).state y) := by
      rw [hnext r hr]; exact hstep
    have hobs : obs (r+1) (st (r+1)).state = score r (st r).state (bits r) := by
      rw [hnext r hr, roundExposurePath_state, hscore]
    have he : expectationFrom sc (obs (r+1)) 1 r (st r).state =
        ∑ y : sc.grid → Bool, roundLaw sc r (st r).state y * score r (st r).state y := by
      simp only [expectationFrom, hscore]
    dsimp only [drift]
    rw [hval, hobs, he]
    ring

end NibbleP0Assembly
