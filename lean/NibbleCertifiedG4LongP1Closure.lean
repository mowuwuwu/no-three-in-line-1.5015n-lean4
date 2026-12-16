import NibbleCertifiedActiveCountClosure

/-! **Step 3, first domino.** The `Comp.dlong` history deterministically closes the
long-exposure half of `Comp.g4`, and hence `Comp.g4` itself together with
`Comp.g2`, `Comp.g1a` and `Comp.g2line` (the latter three already reduce to
`Comp.g4` plus vanishing remainders).

The manuscript's (G4) third clause (`:308`) bounds the long-line active degree by
its discrete target plus `n^(-η/20)`:

```
D_{>a_*}(v; q, R_s) ≤ D̂^{disc}_{>a_*}(v; q, R_s) + n^(-η/20)
```

In the formalization this is `Comp.dlong`. Because it is part of the good event
`P`, on any `GoodPrefix (sc₀ n) (P n) t out` history it holds at **every** round
`j ≤ t` for the replayed state `run (sc₀ n) (decode out) j`. Feeding those bounds
to `NibbleCertifiedLongExposure.longNeighborhoodBound_of_discrete` and then to
`certified_long_exposure_le_of_neighborhood` shows that `longExposureOK` holds
deterministically on the good prefix, so its first-failure mass is **zero**, not
merely small. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds
open NibbleGammaEventOne NibbleGammaSystem NibbleMedInputs NibbleMedFirstHitLoad
open NibbleMedSupermartingale NibbleClosuresG2Conflict NibbleCertifiedG4Closure
open NibbleCertifiedG4Active NibbleCertifiedLongExposure NibbleCertifiedDiscreteRadon
open NibbleCertifiedLineLoad NibbleConcreteEventOneClosure NibbleConcreteG2Closure
open NibbleConcreteG3G4Closure NibbleG4FirstFailure NibbleFirstFailureUnion
open NibbleAggregateClosure NibbleAggregatePlanClosure NibbleReachableExpectation
open NibbleAsymptoticRates NibbleReplayHistory NibbleMedLineGamma NibbleG1aEventOne
open NibbleCertifiedG4MedClosure NibbleG1G2OverlapClosure NibbleYovG2LineClosure
open NibbleLongHarmonicObservables NibbleClockHorizonClosure
open NibbleRectanglePlan NibblePlanSubdivision
open PrimitiveLineDivisors SubPoissonDominance SubPoissonMomentClosures Filter
open NibbleCertifiedActiveCountClosure
open scoped BigOperators Classical Topology

namespace NibbleCertifiedG4LongP1Closure

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedStages

/-! ### Structural helpers -/

private theorem schedule_certifiedPlan_eq (n : ℕ) :
    schedule (certifiedPlan cutoff0 eta0 n) = sc₀ n := by
  unfold sc₀ certifiedPlan certifiedSchedule
  have hrect : ∀ (sts : List NibbleRectanglePlan.RectangleStage) (c : ℕ) (η : ℝ) (m : ℕ),
      rectangleSchedule sts c η m =
        schedule (subdividedPlan (sts.map (latticeStage m)) c η m) :=
    fun _ _ _ _ => rfl
  exact (hrect (stages fullLeaves) cutoff0 eta0 n).symm

private theorem witnesses_initial_empty (v w : Point) : witnesses initial v w = ∅ := by
  ext z
  simp [witnesses, initial]

/-- At round 0 the raw set is empty, so no long neighborhood has a witness and
`longNeighborhoodWeight` vanishes. -/
theorem longNeighborhoodWeight_initial (n : ℕ) (v : Point) :
    longNeighborhoodWeight (sc₀ n) 0 initial (aStar0 n) v = 0 := by
  unfold longNeighborhoodWeight hittingWeight eligible
  have hempty : candidates (sc₀ n) 0 initial ∩
      activeLongNeighborhood (sc₀ n) 0 initial (aStar0 n) v ((sc₀ n).rectangle 0) = ∅ := by
    ext w
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro _ hw
    have hcard := (Finset.mem_filter.mp hw).2.2.2
    have hzero : (witnesses initial v w).card = 0 := by
      rw [witnesses_initial_empty]; simp
    omega
  rw [hempty, Finset.sum_empty]

/-- Round-0 `longNeighborhoodBound` is automatic because the left-hand side is 0
and the right-hand side is nonnegative. -/
theorem longNeighborhoodBound_initial (n : ℕ) (v : Point) :
    longNeighborhoodBound (certifiedPlan cutoff0 eta0 n) 0 initial (aStar0 n) v
      ((n : ℝ) ^ (-(eta0 / 20))) := by
  unfold longNeighborhoodBound
  rw [schedule_certifiedPlan_eq n]
  rw [longNeighborhoodWeight_initial n v]
  simp only [mul_zero, zero_add]
  refine add_nonneg ?_ (mul_nonneg ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  · refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (lineLoadStep_nonneg _ 0 v d
      (certifiedPlan_increment_nonneg n 0)) (load_nonneg _ v d 0
      (fun j _ => certifiedPlan_increment_nonneg n j))
  · exact certifiedPlan_increment_nonneg n 0

/-! ### The error budget -/

/-- The per-round error fed to `longNeighborhoodBound_of_discrete`, i.e. the
manuscript's `n^(-η/20)` from (G4) third clause. -/
noncomputable def longErr (n : ℕ) : ℝ := (n : ℝ) ^ (-(eta0 / 20))

theorem longErr_nonneg (n : ℕ) : 0 ≤ longErr n := Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- For large `n` the accumulated error budget `(Σ increment) · n^(-η/20)` is at
most `η/100 · log n`, the `hbudget` input of
`certified_long_exposure_le_of_neighborhood`. -/
theorem eventually_longErr_budget_le :
    ∀ᶠ n in atTop, ∀ q ≤ R₀ n,
      (∑ j ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment j) * longErr n ≤
        eta0 / 100 * Real.log (n : ℝ) := by
  have hlim : Tendsto (fun n : ℕ => B0 * (n : ℝ) ^ (-(eta0 / 20))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(eta0 / 20))) atTop (𝓝 0) :=
      tendsto_natCast_rpow_neg_atTop (by norm_num [eta0])
    simpa only [mul_zero] using h.const_mul B0
  have hlog : Tendsto (fun n : ℕ => eta0 / 100 * Real.log (n : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num [eta0])
  have hsmall : ∀ᶠ (n : ℕ) in atTop,
      B0 * (n : ℝ) ^ (-(eta0 / 20)) ≤ eta0 / 100 * Real.log (n : ℝ) := by
    have hA : ∀ᶠ (n : ℕ) in atTop, B0 * (n : ℝ) ^ (-(eta0 / 20)) < 1 :=
      hlim.eventually (gt_mem_nhds zero_lt_one)
    have hB : ∀ᶠ (n : ℕ) in atTop, 1 ≤ eta0 / 100 * Real.log (n : ℝ) :=
      tendsto_atTop.mp hlog 1
    filter_upwards [hA, hB] with n hn1' hn2'
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ), hsmall] with n hn1 hsmall_n q hq
  have hsum : (∑ j ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment j) ≤ B0 := by
    simpa only [certifiedPlan_increment_eq] using
      certifiedSchedule_prefix_increment_le_B0 n q hn1
  calc
    (∑ j ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment j) * longErr n
      ≤ B0 * longErr n := mul_le_mul_of_nonneg_right hsum (longErr_nonneg n)
    _ = B0 * (n : ℝ) ^ (-(eta0 / 20)) := rfl
    _ ≤ eta0 / 100 * Real.log (n : ℝ) := hsmall_n

/-! ### The deterministic long-exposure closure -/

/-- **First domino.** On any `GoodPrefix (sc₀ n) (P n) t out` history, the long
exposure of an active vertex `v ∈ activeVertices n (t + 1)` at round `t + 1` is
within `longExposureBound n`.

The `Comp.dlong` component supplies `longNeighborhoodWeight ≤ discreteLongNeighborhood
+ n^(-η/20)` at every round `j ≤ t` of the replayed history (round 0 uses
`longNeighborhoodWeight_initial`); `activeVertices_anti` transports
`v ∈ activeVertices n (t + 1)` down to `activeVertices n j`. -/
theorem longExposureOK_of_dlong_history
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds) :
    ∀ᶠ n in atTop, ∀ t < R₀ n, ∀ out : State,
      GoodPrefix (sc₀ n) (P n) t out →
      Reachable (sc₀ n) (t + 1) 0 initial out →
      ∀ v ∈ activeVertices n (t + 1),
        longExposureOK n (sc₀ n) (t + 1) out v := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_cutoff0_le_aStar0,
    eventually_longErr_budget_le] with n hn1 hcut hbudget
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have haStar_n : aStar0 n ≤ n := aStar0_le_side hn1
  intro t ht out hgood hreach v hv
  obtain ⟨s, r, hsr, hs_end, hv_grid, hvr⟩ := piece_prefix_of_mem_activeVertices hn_pos hv
  -- `longExposureOK` unfolds to a sum over `run (sc₀ n) (decode out) j`.
  unfold longExposureOK
  let states : ℕ → State := fun j => run (sc₀ n) (decode out) j
  have hD : ∀ j < t + 1, longNeighborhoodBound (certifiedPlan cutoff0 eta0 n) j (states j)
      (aStar0 n) v (longErr n) := by
    intro j hj
    cases j with
    | zero =>
      have hinit : states 0 = initial := rfl
      rw [hinit]
      exact longNeighborhoodBound_initial n v
    | succ j' =>
      have hgood_j : P n (j' + 1) (states (j' + 1)) := hgood j' (by omega)
      have hv_act : v ∈ activeVertices n (j' + 1) :=
        activeVertices_anti (by omega : j' + 1 ≤ t + 1) hv
      have hdlong := P_dlong hgood_j v hv_act
      have hsc_eq : schedule (certifiedPlan cutoff0 eta0 n) = sc₀ n := schedule_certifiedPlan_eq n
      have hdiscrete :
          longNeighborhoodWeight (schedule (certifiedPlan cutoff0 eta0 n)) (j' + 1)
              (states (j' + 1)) (aStar0 n) v ≤
            discreteLongNeighborhood (certifiedPlan cutoff0 eta0 n) (aStar0 n) v (j' + 1) +
              longErr n := by
        rw [hsc_eq]
        exact hdlong
      exact longNeighborhoodBound_of_discrete (certifiedPlan cutoff0 eta0 n) (j' + 1)
        (aStar0 n) (states (j' + 1)) v (longErr n)
        (fun i _ => certifiedPlan_increment_nonneg n i) hdiscrete
  have hq_le : t + 1 ≤ pieceEndRound n s := by omega
  have hresult := certified_long_exposure_le_of_neighborhood hBounds hn1 hcut hsr hq_le
    hv_grid hvr states (hbudget (t + 1) (Nat.succ_le_of_lt ht)) hD
  -- Rewrite the schedule in the conclusion to `sc₀ n`.
  have hsc_eq : schedule (certifiedPlan cutoff0 eta0 n) = sc₀ n := schedule_certifiedPlan_eq n
  simpa only [hsc_eq] using hresult

private theorem expectationFrom_zero_const (sc : Schedule) (n t : ℕ) (s : State) :
    expectationFrom sc (fun _ : State => (0 : ℝ)) n t s = 0 := by
  simpa using SubPoissonMomentClosures.expectationFrom_const_mul sc 0
    (fun _ => (1 : ℝ)) n t s

/-- On the good prefix the long-exposure failure event is empty, so its
first-failure mass is zero. -/
theorem longExposure_componentMass_eq_zero
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds) :
    ∀ᶠ n in atTop, ∀ t < R₀ n,
      stoppedFailureMass (sc₀ n) (P n)
        (fun q s => ∀ v ∈ activeVertices n q, longExposureOK n (sc₀ n) q s v) t = 0 := by
  filter_upwards [longExposureOK_of_dlong_history hBounds,
    certifiedSchedule_setup cutoff0 eta0] with n hlong hsetup
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  intro t ht
  have hnn : 0 ≤ stoppedFailureMass (sc₀ n) (P n)
      (fun q s => ∀ v ∈ activeVertices n q, longExposureOK n (sc₀ n) q s v) t := by
    unfold stoppedFailureMass
    exact expectationFrom_nonneg (sc₀ n) _
      (fun out => by split_ifs <;> norm_num) hinc hshort (t + 1) 0 initial
      (fun _ => zero_le_one)
  apply le_antisymm _ hnn
  unfold stoppedFailureMass
  refine le_trans (expectationFrom_le_of_reachable (sc₀ n) _ (fun _ : State => (0 : ℝ))
    (t + 1) 0 initial (fun j _ _ => hinc j) (fun j _ _ => hshort j)
    (fun _ => zero_le_one) ?_) ?_
  · intro out hreach
    split_ifs with h
    · exfalso
      exact h.2 (hlong t ht out h.1 hreach)
    · exact le_rfl
  · exact le_of_eq (expectationFrom_zero_const (sc₀ n) (t + 1) 0 initial)

/-- **The long-exposure half of `Comp.g4` is closed unconditionally on the good
prefix**, so `Comp.g4` reduces to its medium-exposure half. -/
theorem g4_long_componentMass_sum_le
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds) :
    ∀ᶠ n in atTop,
      (∑ t ∈ Finset.range (R₀ n),
        stoppedFailureMass (sc₀ n) (P n)
          (fun q s => ∀ v ∈ activeVertices n q, longExposureOK n (sc₀ n) q s v) t) = 0 := by
  filter_upwards [longExposure_componentMass_eq_zero hBounds] with n hzero
  exact Finset.sum_eq_zero fun t ht => hzero t (Finset.mem_range.mp ht)

/-- **Closed total bound for `Comp.g4`.** -/
noncomputable def bG4 (n : ℕ) : ℝ := bG4Med n

theorem bG4_tendsto_zero : Tendsto bG4 atTop (𝓝 0) := bG4Med_tendsto_zero

theorem g4_componentMass_sum_le
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds) :
    ∀ᶠ n in atTop,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g4) ≤ bG4 n := by
  filter_upwards [g4_med_componentMass_sum_le hBounds, g4_long_componentMass_sum_le hBounds,
    certifiedSchedule_setup cutoff0 eta0] with n hmed hlong hsetup
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  calc
    (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g4)
      ≤ ∑ t ∈ Finset.range (R₀ n),
          (stoppedFailureMass (sc₀ n) (P n)
            (fun q s => ∀ v ∈ activeVertices n q, medExposureOK n (sc₀ n) floorBound q s v) t +
          stoppedFailureMass (sc₀ n) (P n)
            (fun q s => ∀ v ∈ activeVertices n q, longExposureOK n (sc₀ n) q s v) t) := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact g4_componentMass_le_med_add_long n t hinc hshort
    _ = (∑ t ∈ Finset.range (R₀ n),
          stoppedFailureMass (sc₀ n) (P n)
            (fun q s => ∀ v ∈ activeVertices n q, medExposureOK n (sc₀ n) floorBound q s v) t) +
        (∑ t ∈ Finset.range (R₀ n),
          stoppedFailureMass (sc₀ n) (P n)
            (fun q s => ∀ v ∈ activeVertices n q, longExposureOK n (sc₀ n) q s v) t) := by
        rw [Finset.sum_add_distrib]
    _ = (∑ t ∈ Finset.range (R₀ n),
          stoppedFailureMass (sc₀ n) (P n)
            (fun q s => ∀ v ∈ activeVertices n q, medExposureOK n (sc₀ n) floorBound q s v) t) + 0 := by
        rw [hlong]
    _ ≤ bG4Med n := by
        have hmed' : (∑ t ∈ Finset.range (R₀ n),
            stoppedFailureMass (sc₀ n) (P n)
              (fun q s => ∀ v ∈ activeVertices n q, medExposureOK n (sc₀ n) floorBound q s v) t) ≤
            bG4Med n := hmed
        linarith
    _ = bG4 n := rfl


/-! ### Collateral: `Comp.g2`, `Comp.g1a`, `Comp.g2line` close under
`SourceWavefrontBounds` plus vanishing union remainders. -/

/-- Envelope for `Comp.g2`: the closed `Comp.g4` total. -/
noncomputable def bG2 (n : ℕ) : ℝ := bG4 n

theorem bG2_tendsto_zero : Tendsto bG2 atTop (𝓝 0) := bG4_tendsto_zero

theorem g2_componentMass_sum_le
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds) :
    ∀ᶠ n in atTop,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g2) ≤ bG2 n := by
  filter_upwards [g4_componentMass_sum_le hBounds, g2_componentMass_le_g4] with n hG4 hg2
  exact (Finset.sum_le_sum fun t _ => hg2 t).trans hG4

/-- The union remainder of `Comp.g1a` over all rounds, with the `codedChecks` count
bounded by `n ^ 6`. -/
noncomputable def bG1aRem (C : ℝ) (n : ℕ) : ℝ :=
  (R₀ n : ℝ) * ((n : ℝ) ^ (6 : ℝ)) * (C * (n : ℝ) ^ (-20 : ℝ))

theorem bG1aRem_tendsto_zero (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (bG1aRem C) atTop (𝓝 0) := by
  let L : ℝ := certifiedStages.length
  let dom (n : ℕ) : ℝ := (B0 * C) * (n : ℝ) ^ (-(14 - eta0 / 5)) +
    (L * C) * (n : ℝ) ^ (-14 : ℝ)
  have hb : 0 < 14 - eta0 / 5 := by norm_num [eta0]
  have hdom : Tendsto dom atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_natCast_rpow_neg_atTop hb).const_mul (B0 * C)).add
        ((tendsto_natCast_rpow_neg_atTop (show (0 : ℝ) < 14 by norm_num)).const_mul (L * C))
  refine tendsto_zero_of_eventually_nonneg_le ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnn : 0 ≤ (n : ℝ) ^ (-20 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    unfold bG1aRem
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
    have hnn : 0 ≤ (n : ℝ) ^ (-20 : ℝ) := Real.rpow_nonneg hnR.le _
    unfold bG1aRem
    calc
      (R₀ n : ℝ) * ((n : ℝ) ^ (6 : ℝ)) * (C * (n : ℝ) ^ (-20 : ℝ))
        ≤ ((n : ℝ) ^ (eta0 / 5) * B0 + L) * (n : ℝ) ^ (6 : ℝ) * (C * (n : ℝ) ^ (-20 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC hnn)
          exact mul_le_mul_of_nonneg_right (certifiedSchedule_round_count_le eta0 n)
            (Real.rpow_nonneg hnR.le _)
      _ = (B0 * C) * ((n : ℝ) ^ (eta0 / 5) * ((n : ℝ) ^ (6 : ℝ) * (n : ℝ) ^ (-20 : ℝ))) +
          (L * C) * ((n : ℝ) ^ (6 : ℝ) * (n : ℝ) ^ (-20 : ℝ)) := by ring
      _ = dom n := by
          have he : eta0 / 5 + (-14 : ℝ) = -(14 - eta0 / 5) := by ring
          simp only [← Real.rpow_add hnR, he, show (6 : ℝ) + -20 = -14 by norm_num, dom]

theorem g1a_componentMass_sum_le
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g1a) ≤
        bG2 n + bG1aRem C n := by
  obtain ⟨C, hC, hg1a⟩ := g1a_componentMass_le_g4_add_remainder
  refine ⟨C, hC, ?_⟩
  filter_upwards [hg1a, g4_componentMass_sum_le hBounds,
    eventually_ge_atTop (1 : ℕ)] with n h1 hG4 hn1
  have hnn : 0 ≤ (n : ℝ) ^ (-20 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hcard : ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) ≤ (n : ℝ) ^ (6 : ℝ) := by
    have hnat := certified_codedChecks_card_le n
    have hcast : ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) ≤ ((n ^ 6 : ℕ) : ℝ) :=
      by exact_mod_cast hnat
    refine hcast.trans_eq ?_
    rw [Nat.cast_pow]
    norm_num
  calc
    (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g1a)
      ≤ ∑ t ∈ Finset.range (R₀ n),
          (componentMass compSet (compPred n) n t Comp.g4 +
            ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) * C * (n : ℝ) ^ (-20 : ℝ)) := by
        refine Finset.sum_le_sum fun t ht => h1 t (Finset.mem_range.mp ht)
    _ = (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g4) +
        (R₀ n : ℝ) * (((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) * C *
          (n : ℝ) ^ (-20 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ bG4 n + (R₀ n : ℝ) * ((n : ℝ) ^ (6 : ℝ) * (C * (n : ℝ) ^ (-20 : ℝ))) := by
        refine add_le_add hG4 ?_
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hC hnn)
    _ = bG2 n + bG1aRem C n := by
        unfold bG1aRem
        rw [show bG2 n = bG4 n from rfl]
        ring

theorem g2line_componentMass_sum_le
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g2line) ≤
        bG2 n + bG2LineRem C n := by
  obtain ⟨C, hC, hg2l⟩ := g2line_componentMass_le_g4_add_remainder
  refine ⟨C, hC, ?_⟩
  filter_upwards [hg2l, g4_componentMass_sum_le hBounds] with n h1 hG4
  calc
    (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g2line)
      ≤ ∑ t ∈ Finset.range (R₀ n),
          (componentMass compSet (compPred n) n t Comp.g4 +
            ((g2Checks n).card : ℝ) * C * (n : ℝ) ^ (-25 : ℝ)) := by
        refine Finset.sum_le_sum fun t ht => h1 t (Finset.mem_range.mp ht)
    _ = (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g4) +
        (R₀ n : ℝ) * (((g2Checks n).card : ℝ) * C * (n : ℝ) ^ (-25 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ bG2 n + bG2LineRem C n := by
        refine add_le_add hG4 ?_
        unfold bG2LineRem
        exact le_of_eq (by ring)

end NibbleCertifiedG4LongP1Closure
