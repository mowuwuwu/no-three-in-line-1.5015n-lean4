import NibbleDlongAssemblyPath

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

private noncomputable def indic (p : Prop) : ℝ := if p then 1 else 0

private theorem union_pair (p q : Prop) :
    indic (p ∨ q) ≤ indic p + indic q := by
  unfold indic
  by_cases hp : p <;> by_cases hq : q <;> norm_num [hp, hq]

private theorem ten (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop) :
    indic (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) ≤ indic p0 + indic p1 + indic p2 + indic p3 + indic p4 + indic p5 + indic p6 + indic p7 + indic p8 + indic p9 := by
  simp only [add_assoc]
  refine (union_pair p0 (p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)).trans (add_le_add le_rfl ?_)
  refine (union_pair p1 (p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)).trans (add_le_add le_rfl ?_)
  refine (union_pair p2 (p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)).trans (add_le_add le_rfl ?_)
  refine (union_pair p3 (p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)).trans (add_le_add le_rfl ?_)
  refine (union_pair p4 (p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)).trans (add_le_add le_rfl ?_)
  refine (union_pair p5 (p6 ∨ p7 ∨ p8 ∨ p9)).trans (add_le_add le_rfl ?_)
  refine (union_pair p6 (p7 ∨ p8 ∨ p9)).trans (add_le_add le_rfl ?_)
  refine (union_pair p7 (p8 ∨ p9)).trans (add_le_add le_rfl ?_)
  exact union_pair p8 p9

attribute [local irreducible] qlongExG2 qlongExAct qlongExLine qlongEx2
attribute [local irreducible] dlongEx1 dlongEx3Long dlongEx4 dlongEx5a dlongEx5b dlongEx6

set_option maxHeartbeats 240000 in
theorem dlong_single_stoppedFailureMass_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, t + 1 < R₀ n →
      ∀ v ∈ activeVertices n (t + 1),
        stoppedFailureMass (sc₀ n) (P n) (dlongTest n v) t ≤ C * (n : ℝ) ^ (-20 : ℝ) := by
  obtain ⟨C₂, hC₂, hexG2⟩ := qlongExG2_prob_le
  obtain ⟨Cₗ, hCₗ, hexLine⟩ := qlongExLine_prob_le
  obtain ⟨Cₐ, hCₐ, hexAct⟩ := qlongExAct_prob_le
  let C := 2 + 2 * C₂ + 2 * Cₗ + 2 * Cₐ + 7
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  have hround := eventually_round_sum_power_tendsto_zero (C := 1) (A := 1)
    zero_le_one (by norm_num [eta0])
  have hx := (NibbleG1G2Closure.tendsto_rpow_mul_exp_neg_rpow (A := 35) (α := eta0 / 10)
    (by norm_num [eta0])).mul_const (Real.exp (Real.exp 1))
  rw [zero_mul] at hx
  filter_upwards [hround.eventually_le_const zero_lt_one, hx.eventually_le_const zero_lt_one,
    eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0, dlong_stopped_with_exceptions,
    hexG2, hexLine, hexAct, qlongEx2_prob_le, dlongEx3Long_prob_le, dlongEx1_prob_le,
    dlongEx4_prob_le, dlongEx5a_prob_le, dlongEx5b_prob_le, dlongEx6_prob_le]
    with n hround_n hx_n hn3 hsetup hsingle hexG2_n hexLine_n hexAct_n hex2_n hex3_n hex1_n
      hex4_n hex5a_n hex5b_n hex6_n
  obtain ⟨_, hgrid_eq, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog_nn := Real.log_nonneg hnR
  have hlog_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hR_le : (R₀ n : ℝ) ≤ n := by
    rw [one_mul, Real.rpow_neg hn_pos.le, Real.rpow_one, ← div_eq_mul_inv] at hround_n
    simpa only [one_mul] using (div_le_iff₀ hn_pos).mp hround_n
  intro t ht hm v hv
  have hbase := hsingle t ht hm v hv
  let e0 : State → ℝ := fun s => if qlongExG2 n t (t + 1) (t + 1) s then 1 else 0
  let e1 : State → ℝ := fun s => if qlongExLine n t (t + 1) (t + 1) s then 1 else 0
  let e2 : State → ℝ := fun s => if qlongExAct n t (t + 1) (t + 1) s then 1 else 0
  let e3 : State → ℝ := fun s => if qlongEx2 n t s then 1 else 0
  let e4 : State → ℝ := fun s => if dlongEx3Long n t (t + 1) s then 1 else 0
  let e5 : State → ℝ := fun s => if dlongEx1 n t s then 1 else 0
  let e6 : State → ℝ := fun s => if dlongEx4 n t (t + 1) s then 1 else 0
  let e7 : State → ℝ := fun s => if dlongEx5a n t (t + 1) s then 1 else 0
  let e8 : State → ℝ := fun s => if dlongEx5b n t s then 1 else 0
  let e9 : State → ℝ := fun s => if dlongEx6 n t (t + 1) s then 1 else 0
  let E := fun f => expectationFrom (sc₀ n) f (t + 1) 0 initial
  have he : E (fun s => if dlongExceptions n t (t + 1) s then 1 else 0) ≤
      E e0 + E e1 + E e2 + E e3 + E e4 + E e5 + E e6 + E e7 + E e8 + E e9 := by
    have hpt (s : State) : (if dlongExceptions n t (t + 1) s then (1 : ℝ) else 0) ≤
        e0 s + e1 s + e2 s + e3 s + e4 s + e5 s + e6 s + e7 s + e8 s + e9 s := by
      exact ten (qlongExG2 n t (t + 1) (t + 1) s)
        (qlongExLine n t (t + 1) (t + 1) s)
        (qlongExAct n t (t + 1) (t + 1) s)
        (qlongEx2 n t s)
        (dlongEx3Long n t (t + 1) s)
        (dlongEx1 n t s)
        (dlongEx4 n t (t + 1) s)
        (dlongEx5a n t (t + 1) s)
        (dlongEx5b n t s)
        (dlongEx6 n t (t + 1) s)
    have h := expectationFrom_le_of_le (sc₀ n) _ _ (t + 1) 0 initial
      (fun r _ _ => hinc r) (fun r _ _ => hshort r) (fun _ => zero_le_one) hpt
    simpa only [E, SubPoissonMomentClosures.expectationFrom_add] using h
  have hscale (K A D : ℝ) (hD : 0 ≤ D) (hK : 1 + K + A ≤ -20) :
      (R₀ n : ℝ) * (n : ℝ) ^ K * (D * (n : ℝ) ^ A) ≤ D * (n : ℝ) ^ (-20 : ℝ) := by
    calc
      _ ≤ (n : ℝ) * (n : ℝ) ^ K * (D * (n : ℝ) ^ A) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hR_le (Real.rpow_nonneg hn_pos.le _))
          (mul_nonneg hD (Real.rpow_nonneg hn_pos.le _))
      _ = D * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ K * (n : ℝ) ^ A) := by rw [Real.rpow_one]; ring
      _ ≤ _ := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hK) hD
  have hc4 : ((g2Checks n).card : ℝ) = (n : ℝ) ^ (4 : ℝ) := by
    rw [g2Checks_card_eq, Nat.cast_pow]
    exact (Real.rpow_natCast _ 4).symm
  have hG := hexG2_n t ht (t + 1) (t + 1) le_rfl le_rfl hm hm
  have hL := hexLine_n t ht (t + 1) (t + 1) le_rfl le_rfl hm hm
  rw [hc4] at hG hL
  have hA := hexAct_n t ht (t + 1) (t + 1) le_rfl le_rfl hm hm
  have h2 := hex2_n t ht
  have h3 := hex3_n t ht (t + 1) le_rfl hm
  have h1 := hex1_n t ht
  have h4 := hex4_n t ht (t + 1) le_rfl hm
  have h5a := hex5a_n t ht (t + 1) le_rfl hm
  have h5b := hex5b_n t ht
  have h6 := hex6_n t ht (t + 1) le_rfl hm
  have hexp : Real.exp (-((n : ℝ) ^ (eta0 / 10) - 1) + (Real.exp 1 - 1)) ≤
      (n : ℝ) ^ (-35 : ℝ) := by
    rw [Real.rpow_neg hn_pos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _),
      show -((n : ℝ) ^ (eta0 / 10) - 1) + (Real.exp 1 - 1) =
        -((n : ℝ) ^ (eta0 / 10)) + Real.exp 1 by ring, Real.exp_add]
    rw [mul_comm, ← mul_assoc]; exact hx_n
  have h1a := h1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hn_pos.le _)) (Nat.cast_nonneg _))
  have hfour : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := Real.rpow_natCast _ _
  have hsq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ _
  rw [← hsq] at hA h2 h5b
  have hG' := hscale 4 (-25) C₂ hC₂ (by norm_num)
  have hL' := hscale 4 (-25) Cₗ hCₗ (by norm_num)
  have hA' := hscale 2 (-28) Cₐ hCₐ (by norm_num)
  have h2' := hscale 2 (-30) 1 zero_le_one (by norm_num)
  rw [← hfour] at h4 h5a h6
  have h4' := hscale 4 (-35) 1 zero_le_one (by norm_num)
  have h5' := hscale 2 (-35) 1 zero_le_one (by norm_num)
  have h1' := hscale 6 (-35) 1 zero_le_one (by norm_num)
  have hG'' := mul_le_mul_of_nonneg_left hG' zero_le_two
  have hL'' := mul_le_mul_of_nonneg_left hL' zero_le_two
  have hA'' := mul_le_mul_of_nonneg_left hA' zero_le_two
  have htail_pow : (n : ℝ) ^ (-25 : ℝ) ≤ (n : ℝ) ^ (-20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have htail' := mul_le_mul_of_nonneg_left htail_pow (by norm_num : (0 : ℝ) ≤ 2)
  change E e0 ≤ _ at hG
  change E e1 ≤ _ at hL
  change E e2 ≤ _ at hA
  change E e3 ≤ _ at h2
  change E e4 ≤ _ at h3
  change E e5 ≤ _ at h1a
  change E e6 ≤ _ at h4
  change E e7 ≤ _ at h5a
  change E e8 ≤ _ at h5b
  change E e9 ≤ _ at h6
  refine hbase.trans (add_le_add le_rfl he |>.trans ?_)
  refine (add_le_add htail' (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hG hL) hA) h2) h3) h1a) h4) h5a) h5b) h6)).trans ?_
  dsimp only [C]
  linarith only [hG'', hL'', hA'', h2', h4', h5', h1']

end NibbleDlongAssembly
