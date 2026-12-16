import NibbleQlongBitExposure

/-! Part 2b (Future-rectangle short/medium line exception, future-rectangle active-collinearity
    exception, Event 3 exception, and active bit-exposure jump/quadratic-variation bounds)
    for the unconditional Comp.qlong closure. -/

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
open NibbleG3shortBitExposure NibbleQlongDrift NibbleQlongBitExposure
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleQlongExceptions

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

section FutureShortLineAndActiveExceptions

/-- Moment order for future-rectangle short/medium line weights (`qlongLineOrder * (eta0/400) ≥ 25`). -/
noncomputable def qlongLineOrder : ℕ := Nat.ceil ((25 : ℝ) / (eta0 / 400))

private theorem qlongLineOrder_mul_slack_ge : (25 : ℝ) ≤ (qlongLineOrder : ℝ) * (eta0 / 400) := by
  have hpos : (0 : ℝ) < eta0 / 400 := by norm_num [eta0]
  have h := Nat.le_ceil ((25 : ℝ) / (eta0 / 400))
  exact (div_le_iff₀ hpos).mp h

/-- Single-check stopped tail for future-rectangle short/medium line weights (`stepSize ≤ aStar0 n`). -/
private theorem futureLineWeight_short_single_check_tail :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop, ∀ q < R₀ n, ∀ m : ℕ, q ≤ m → m < R₀ n →
        ∀ pq ∈ NibbleConcreteG2Closure.g2Checks n, pq.1 ≠ pq.2 → stepSize pq.1 pq.2 ≤ aStar0 n →
          expectationFrom (sc₀ n) (fun out =>
              if GoodPrefix (sc₀ n) (P n) q out ∧
                  (1 / (stepSize pq.1 pq.2 : ℝ)) * (n : ℝ) ^ (eta0 / 400) <
                    futureLineWeight n q out m (NibbleConcreteG2Closure.g2Line n pq)
              then (1 : ℝ) else 0) q 0 initial ≤
            C * (n : ℝ) ^ (-25 : ℝ) := by
  obtain ⟨c_short, hc_pos, hc_le1, hshort_ev⟩ := NibbleShortSurvivalClosure.eventually_certifiedSchedule_shortSurvival_lower
  obtain ⟨C_E, _, hOV_ev⟩ := certified_general_hoverlap qlongLineOrder
  let M0 : ℝ := max (2 * c_short⁻¹) 1
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_line : ℝ := (qlongLineOrder : ℝ) ^ qlongLineOrder * M0 ^ qlongLineOrder
  have hC_nn : 0 ≤ C_line * Real.exp C_E :=
    mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hM0_pos.le _)) (Real.exp_nonneg _)
  refine ⟨C_line * Real.exp C_E, hC_nn, ?_⟩
  have hsmall0_lim : Tendsto (fun n : ℕ => (2 * c_short⁻¹) * (n : ℝ) ^ (-(eta0 / 400))) atTop (𝓝 0) := by
    have h0 := tendsto_natCast_rpow_neg_atTop (show (0 : ℝ) < eta0 / 400 by norm_num [eta0])
    simpa using h0.const_mul (2 * c_short⁻¹)
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    hshort_ev, hOV_ev, sampling_le_half_of_reachable_goodBefore,
    hsmall0_lim.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with
    n hn3 hsetup hshort_low hOV hcap_good hsmall0
  obtain ⟨hside_eq, _, hinc_all, hshort_nn_all⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnR_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hside_pos : 0 < (sc₀ n).side := by rw [hside_eq]; exact hn_pos
  have hinc : ∀ r < R₀ n, 0 ≤ (sc₀ n).increment r := fun r _ => hinc_all r
  have hshort_nn : ∀ r < R₀ n, ∀ v, 0 ≤ (sc₀ n).shortSurvival r v := fun r _ v => hshort_nn_all r v
  have haStar_n : aStar0 n ≤ n := NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1
  intro q hq m hqm hmR pq hpq hne hstep_le
  have hstep_pos : 0 < stepSize pq.1 pq.2 := by
    obtain ⟨d, hd_s, hd_sz, _⟩ := canonical_dir_of_pair pq.1 pq.2 hne.symm
    obtain ⟨_, hd_prim, _⟩ := mem_shortDirections_iff.mp hd_s
    have hstep_eq : stepSize pq.1 pq.2 = directionSize d := by
      rw [hd_sz, directionSize_normalizedDirection_eq_stepSize]
    have hpos : 0 < directionSize d := by
      by_contra h0
      have hz : directionSize d = 0 := by omega
      unfold directionSize at hz
      have hd0 : d = (0, 0) := Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega))
      rw [hd0] at hd_prim; norm_num at hd_prim
    omega
  have hstep_le_n : stepSize pq.1 pq.2 ≤ n := hstep_le.trans haStar_n
  have hstepR_pos : (0 : ℝ) < (stepSize pq.1 pq.2 : ℝ) := by exact_mod_cast hstep_pos
  have hstepR_le_aStar : (stepSize pq.1 pq.2 : ℝ) ≤ 2 * (n : ℝ) ^ (eta0 / 4) := by
    have h1 : (stepSize pq.1 pq.2 : ℝ) ≤ (aStar0 n : ℝ) := by exact_mod_cast hstep_le
    have h2 : (aStar0 n : ℝ) ≤ (n : ℝ) ^ (eta0 / 4) + 1 := by
      unfold aStar0
      exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hnR_pos.le _)).le
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 4) :=
      Real.one_le_rpow hnR (by norm_num [eta0])
    linarith
  have hB_card_le : ((NibbleConcreteG2Closure.g2Line n pq).card : ℝ) ≤
      2 * (n : ℝ) / (stepSize pq.1 pq.2 : ℝ) := by
    obtain ⟨d, hd_s, hd_sz, hd_det⟩ := canonical_dir_of_pair pq.1 pq.2 hne.symm
    obtain ⟨_, hd_prim, hd_or⟩ := mem_shortDirections_iff.mp hd_s
    have hd_ne : d ≠ (0, 0) := by rintro rfl; norm_num at hd_prim
    have hd_ne0 : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      rcases hd_or with hx | rfl
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hstep_eq : stepSize pq.1 pq.2 = directionSize d := by
      rw [hd_sz, directionSize_normalizedDirection_eq_stepSize]
    have hsub : NibbleConcreteG2Closure.g2Line n pq ⊆ lineVertices (RawNibbleTarget.grid n) pq.1 d := by
      intro u hu
      obtain ⟨huG, hdet⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨huG,
        (det_eq_zero_iff_detFromLine_eq_zero hd_ne hne.symm hd_det u).mp hdet⟩
    have hstep_d : PrimitiveLineHarmonic.step d = (directionSize d : ℤ) := by
      unfold PrimitiveLineHarmonic.step directionSize
      rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]
    have hcard := PrimitiveLineHitting.line_grid_card_mul_step_lt pq.1 d n
      (lineVertices (RawNibbleTarget.grid n) pq.1 d) hd_prim
      (by rw [hstep_d]; exact_mod_cast (hstep_eq ▸ hstep_pos))
      (fun u hu => (RawNibbleTarget.mem_grid_iff n u).mp (Finset.mem_filter.mp hu).1)
      (fun u hu => (Finset.mem_filter.mp hu).2)
    rw [hstep_d] at hcard
    have hcardZ : ((NibbleConcreteG2Closure.g2Line n pq).card : ℤ) * (stepSize pq.1 pq.2 : ℤ) <
        (n : ℤ) + (stepSize pq.1 pq.2 : ℤ) := by
      have hle : ((NibbleConcreteG2Closure.g2Line n pq).card : ℤ) ≤
          ((lineVertices (RawNibbleTarget.grid n) pq.1 d).card : ℤ) := by
        exact_mod_cast Finset.card_le_card hsub
      rw [hstep_eq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (by exact_mod_cast (hstep_eq ▸ hstep_pos).le)) hcard
    have hcardR : ((NibbleConcreteG2Closure.g2Line n pq).card : ℝ) * (stepSize pq.1 pq.2 : ℝ) ≤
        2 * (n : ℝ) := by
      have h1 : ((NibbleConcreteG2Closure.g2Line n pq).card : ℝ) * (stepSize pq.1 pq.2 : ℝ) ≤
          (n : ℝ) + (stepSize pq.1 pq.2 : ℝ) := by exact_mod_cast hcardZ.le
      have h2 : (stepSize pq.1 pq.2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hstep_le_n
      linarith
    exact (le_div_iff₀ hstepR_pos).mpr hcardR
  cases q with
  | zero =>
    have h0 : futureLineWeight n 0 initial m (NibbleConcreteG2Closure.g2Line n pq) ≤
        (1 / (stepSize pq.1 pq.2 : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
      unfold futureLineWeight
      have hterm : ∀ x ∈ NibbleConcreteG2Closure.g2Line n pq ∩ (sc₀ n).rectangle m,
          (if OpenFlipWitness.IsOpen (initial.raw : Set Point) x then
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial x) else 0) ≤
          1 / ((n : ℝ) * c_short) := by
        intro x _
        have hc : c_short ≤ compensator (sc₀ n) 0 initial x := by
          simpa [compensator, initial] using hshort_low 0 x
        rw [hside_eq]
        split_ifs
        · exact one_div_le_one_div_of_le (mul_pos hnR_pos hc_pos) (mul_le_mul_of_nonneg_left hc hnR_pos.le)
        · exact div_nonneg zero_le_one (mul_nonneg hnR_pos.le hc_pos.le)
      have hcard_le : ((NibbleConcreteG2Closure.g2Line n pq ∩ (sc₀ n).rectangle m).card : ℝ) ≤
          2 * (n : ℝ) / (stepSize pq.1 pq.2 : ℝ) :=
        (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left : _ ≤ _).trans hB_card_le
      have hge1 : 2 * c_short⁻¹ ≤ (n : ℝ) ^ (eta0 / 400) := by
        have h1 : (2 * c_short⁻¹) * (n : ℝ) ^ (-(eta0 / 400)) ≤ 1 := hsmall0
        have hpos := Real.rpow_pos_of_pos hnR_pos (eta0 / 400)
        have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
        rw [mul_assoc, ← Real.rpow_add hnR_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hmul
        exact hmul
      calc
        _ ≤ ∑ _x ∈ NibbleConcreteG2Closure.g2Line n pq ∩ (sc₀ n).rectangle m, (1 / ((n : ℝ) * c_short)) :=
          Finset.sum_le_sum hterm
        _ = ((NibbleConcreteG2Closure.g2Line n pq ∩ (sc₀ n).rectangle m).card : ℝ) / ((n : ℝ) * c_short) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (2 * (n : ℝ) / (stepSize pq.1 pq.2 : ℝ)) / ((n : ℝ) * c_short) :=
          div_le_div_of_nonneg_right hcard_le (mul_nonneg hnR_pos.le hc_pos.le)
        _ = (1 / (stepSize pq.1 pq.2 : ℝ)) * (2 * c_short⁻¹) := by field_simp [hnR_pos.ne', hstepR_pos.ne', hc_pos.ne']
        _ ≤ (1 / (stepSize pq.1 pq.2 : ℝ)) * (n : ℝ) ^ (eta0 / 400) :=
          mul_le_mul_of_nonneg_left hge1 (div_nonneg zero_le_one hstepR_pos.le)
    simp only [expectationFrom]
    rw [ite_eq_right (fun h => not_lt_of_ge h0 h.2)]
    exact mul_nonneg hC_nn (Real.rpow_nonneg hnR_pos.le _)
  | succ q' =>
    have hq'R : q' < R₀ n := Nat.lt_of_succ_lt hq
    obtain ⟨E_bound, hE_sum, hE_ov⟩ := hOV q' hq'R
    let B := NibbleConcreteG2Closure.g2Line n pq
    let B_rect := B ∩ (sc₀ n).rectangle m
    let thresh := (1 / (stepSize pq.1 pq.2 : ℝ)) * (n : ℝ) ^ (eta0 / 400)
    let active : ℕ → State → Prop := fun r s =>
      r ≤ q' + 1 ∧ goodBefore (sc₀ n) (P n) (q' + 1) r s ∧ (r = q' + 1 → P n (q' + 1) s)
    have hactive_mono : ∀ r s bits, active (r + 1) (transition (sc₀ n) r s bits) → active r s := by
      rintro r s bits ⟨hr1_le, hgb1, _⟩
      exact ⟨by omega, goodBefore_mono (sc₀ n) (P n) (q' + 1) r s bits hgb1, fun hr_eq => by omega⟩
    have hcap : ∀ r < q' + 1, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
        ∀ w : (sc₀ n).grid, sampling (sc₀ n) r s w.val ≤ 1 / 2 := fun r hr s hreach hact w =>
      hcap_good (q' + 1) r s hr hreach hact.2.1 w
    have hinv_le : ∀ out : State, Reachable (sc₀ n) (q' + 1) 0 initial out → active (q' + 1) out →
        ∀ x ∈ B_rect, OpenFlipWitness.IsOpen (out.raw : Set Point) x →
          1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out x) ≤
            (n : ℝ) ^ (-(9 * eta0 / 10)) := by
      intro out _ hact x hx _
      have hG2 : G2 n (q' + 1) out := P_g2 (hact.2.2 rfl)
      have hx_act : x ∈ activeVertices n (q' + 1) :=
        activeVertices_anti hqm (rectangle_subset_activeVertices n m (Finset.mem_inter.mp hx).2)
      have hZ := hG2 x hx_act
      have hinc_le : (sc₀ n).increment (q' + 1) ≤ ((sc₀ n).side : ℝ) ^ (-eta0 / 5) := by
        rw [hside_eq]; exact certifiedSchedule_increment_le cutoff0 eta0 n (q' + 1) hn_pos
      have hinv := NibbleReplayBridge.G4_inv_compensator_le (sc₀ n) (q' + 1) out x
        (by rw [hside_eq]; exact hnR) eta0_pos alpha_le_one_sub_eta0 hinc_le
        (by simpa only [hside_eq] using hZ)
      simpa only [hside_eq] using hinv
    have hoverlap : ∀ U : Finset Point, U ⊆ B_rect → U.card ≤ qlongLineOrder →
        ∀ r < q' + 1, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
          roundOverlapCost (sc₀ n) r s ∅ U ≤ E_bound r := by
      intro U hU hUc r hr s hreach hact
      have hU_grid : U ⊆ RawNibbleTarget.grid n := fun x hx =>
        (Finset.mem_filter.mp (Finset.mem_inter.mp (hU hx)).1).1
      exact hE_ov ∅ U (Finset.empty_subset _) hU_grid (by simp) hUc r hr s hreach hact.2.1
    have hshort_pos : ∀ r < q' + 1, ∀ v, 0 < (sc₀ n).shortSurvival r v :=
      fun r _ v => lt_of_lt_of_le hc_pos (hshort_low r v)
    have hshort_q : ∀ x ∈ B_rect,
        0 < (sc₀ n).shortSurvival (q' + 1) x ∧ (c_short⁻¹)⁻¹ ≤ (sc₀ n).shortSurvival (q' + 1) x := by
      intro x _; rw [inv_inv]
      exact ⟨lt_of_lt_of_le hc_pos (hshort_low (q' + 1) x), hshort_low (q' + 1) x⟩
    have hm_nn : 0 ≤ (n : ℝ) ^ (-(9 * eta0 / 10)) := Real.rpow_nonneg hnR_pos.le _
    have hthresh : 0 < thresh := mul_pos (div_pos zero_lt_one hstepR_pos) (Real.rpow_pos_of_pos hnR_pos _)
    have htail := g2_line_tail_le_reachable (sc₀ n) (q' + 1) qlongLineOrder B_rect active c_short⁻¹
      ((n : ℝ) ^ (-(9 * eta0 / 10))) thresh E_bound (inv_pos.mpr hc_pos)
      hm_nn hthresh hside_pos hinc_all hshort_nn_all
      hshort_pos hshort_q hactive_mono hcap hinv_le hoverlap
    have hcomp_point :
        expectationFrom (sc₀ n) (fun out =>
            if GoodPrefix (sc₀ n) (P n) (q' + 1) out ∧
                thresh < futureLineWeight n (q' + 1) out m B
            then (1 : ℝ) else 0) (q' + 1) 0 initial ≤
          expectationFrom (sc₀ n) (fun out =>
            if active (q' + 1) out ∧ thresh ≤ ∑ x ∈ B_rect,
                if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out x) else 0
            then (1 : ℝ) else 0) (q' + 1) 0 initial := by
      apply expectationFrom_le_of_reachable (sc₀ n) _ _ (q' + 1) 0 initial
        (fun r _ _ => hinc_all r) (fun r _ _ v => hshort_nn_all r v) (fun _ => zero_le_one)
      intro out hreach
      split_ifs with hl hr
      · exact le_rfl
      · exfalso
        have hgp := hl.1
        have hP_succ : P n (q' + 1) out := by
          have h1 := hgp q' (Nat.lt_succ_self q')
          rwa [reachable_replay (sc₀ n) (q' + 1) out hreach] at h1
        have hgb : goodBefore (sc₀ n) (P n) (q' + 1) (q' + 1) out := fun r hr => hgp r (by omega)
        exact hr ⟨⟨le_rfl, hgb, fun _ => hP_succ⟩, hl.2.le⟩
      · exact zero_le_one
      · exact le_rfl
    have hcomp_point' :
        expectationFrom (sc₀ n) (fun out =>
            if GoodPrefix (sc₀ n) (P n) (q' + 1) out ∧
                thresh < futureLineWeight n (q' + 1) out m B
            then (1 : ℝ) else 0) (q' + 1) 0 initial ≤
          (qlongLineOrder : ℝ) ^ qlongLineOrder *
              ((max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ))
                  ((n : ℝ) ^ (-(9 * eta0 / 10)))) ^ qlongLineOrder /
                thresh ^ qlongLineOrder) *
              Real.exp (∑ j ∈ Finset.range (q' + 1), E_bound j) := by
      refine hcomp_point.trans ((le_of_eq ?_).trans (htail.trans_eq (by ring)))
      congr 1; ext out; congr 1
    refine hcomp_point'.trans ?_
    have hB_le : (B_rect.card : ℝ) ≤ 2 * (n : ℝ) / (stepSize pq.1 pq.2 : ℝ) :=
      (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left : _ ≤ _).trans hB_card_le
    have hc_inv_nn : 0 ≤ c_short⁻¹ := (inv_pos.mpr hc_pos).le
    have hratio_le :
        max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (-(9 * eta0 / 10))) /
            thresh ≤
          M0 * (n : ℝ) ^ (-(eta0 / 400)) := by
      rw [div_le_iff₀ hthresh]
      apply max_le
      · rw [show ((sc₀ n).side : ℝ) = (n : ℝ) by exact_mod_cast hside_eq]
        have h1 : c_short⁻¹ / (n : ℝ) * (B_rect.card : ℝ) ≤
            2 * c_short⁻¹ * (1 / (stepSize pq.1 pq.2 : ℝ)) := by
          calc
            c_short⁻¹ / (n : ℝ) * (B_rect.card : ℝ)
              ≤ c_short⁻¹ / (n : ℝ) * (2 * (n : ℝ) / (stepSize pq.1 pq.2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hB_le (div_nonneg hc_inv_nn hnR_pos.le)
            _ = 2 * c_short⁻¹ * (1 / (stepSize pq.1 pq.2 : ℝ)) := by
                field_simp [hnR_pos.ne', hstepR_pos.ne']
        have h2 : M0 * (n : ℝ) ^ (-(eta0 / 400)) * thresh =
            M0 * (1 / (stepSize pq.1 pq.2 : ℝ)) := by
          dsimp only [thresh]
          calc
            M0 * (n : ℝ) ^ (-(eta0 / 400)) * ((1 / (stepSize pq.1 pq.2 : ℝ)) * (n : ℝ) ^ (eta0 / 400))
              = M0 * (1 / (stepSize pq.1 pq.2 : ℝ)) *
                  ((n : ℝ) ^ (-(eta0 / 400)) * (n : ℝ) ^ (eta0 / 400)) := by ring
            _ = M0 * (1 / (stepSize pq.1 pq.2 : ℝ)) := by
                rw [← Real.rpow_add hnR_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        rw [h2]
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg zero_le_one hstepR_pos.le))
      · have h2 : M0 * (n : ℝ) ^ (-(eta0 / 400)) * thresh =
            M0 * (1 / (stepSize pq.1 pq.2 : ℝ)) := by
          dsimp only [thresh]
          calc
            M0 * (n : ℝ) ^ (-(eta0 / 400)) * ((1 / (stepSize pq.1 pq.2 : ℝ)) * (n : ℝ) ^ (eta0 / 400))
              = M0 * (1 / (stepSize pq.1 pq.2 : ℝ)) *
                  ((n : ℝ) ^ (-(eta0 / 400)) * (n : ℝ) ^ (eta0 / 400)) := by ring
            _ = M0 * (1 / (stepSize pq.1 pq.2 : ℝ)) := by
                rw [← Real.rpow_add hnR_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        rw [h2]
        have h1 : (n : ℝ) ^ (-(9 * eta0 / 10)) ≤ 1 / (stepSize pq.1 pq.2 : ℝ) := by
          rw [le_div_iff₀ hstepR_pos]
          have h2le : (2 : ℝ) ≤ 2 * c_short⁻¹ := by
            have h1c : (1 : ℝ) ≤ c_short⁻¹ := (one_le_inv₀ hc_pos).mpr hc_le1
            linarith
          calc
            (n : ℝ) ^ (-(9 * eta0 / 10)) * (stepSize pq.1 pq.2 : ℝ)
              ≤ (n : ℝ) ^ (-(9 * eta0 / 10)) * (2 * (n : ℝ) ^ (eta0 / 4)) :=
                mul_le_mul_of_nonneg_left hstepR_le_aStar (Real.rpow_nonneg hnR_pos.le _)
            _ = 2 * (n : ℝ) ^ (-(9 * eta0 / 10) + eta0 / 4) := by
                rw [← mul_assoc, mul_comm ((n : ℝ) ^ _), mul_assoc, ← Real.rpow_add hnR_pos]
            _ ≤ (2 * c_short⁻¹) * (n : ℝ) ^ (-(eta0 / 400)) :=
                mul_le_mul h2le (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0]))
                  (Real.rpow_nonneg hnR_pos.le _) (by positivity)
            _ ≤ 1 := hsmall0
        calc
          (n : ℝ) ^ (-(9 * eta0 / 10)) ≤ 1 * (1 / (stepSize pq.1 pq.2 : ℝ)) := by simpa using h1
          _ ≤ M0 * (1 / (stepSize pq.1 pq.2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg zero_le_one hstepR_pos.le)
    have hpow_le :
        (max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (-(9 * eta0 / 10)))) ^
            qlongLineOrder / thresh ^ qlongLineOrder ≤
          M0 ^ qlongLineOrder * (n : ℝ) ^ (-25 : ℝ) := by
      rw [← div_pow]
      calc
        _ ≤ (M0 * (n : ℝ) ^ (-(eta0 / 400))) ^ qlongLineOrder :=
          pow_le_pow_left₀ (div_nonneg (le_max_of_le_right hm_nn) hthresh.le) hratio_le _
        _ = M0 ^ qlongLineOrder * ((n : ℝ) ^ (-(eta0 / 400))) ^ qlongLineOrder := by rw [mul_pow]
        _ = M0 ^ qlongLineOrder * (n : ℝ) ^ (-((qlongLineOrder : ℝ) * (eta0 / 400))) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-(eta0 / 400))) qlongLineOrder,
            ← Real.rpow_mul hnR_pos.le]
          congr 2; ring
        _ ≤ M0 ^ qlongLineOrder * (n : ℝ) ^ (-25 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hnR (neg_le_neg qlongLineOrder_mul_slack_ge))
            (pow_nonneg hM0_pos.le qlongLineOrder)
    have hexp_le : Real.exp (∑ j ∈ Finset.range (q' + 1), E_bound j) ≤ Real.exp C_E :=
      Real.exp_le_exp.mpr hE_sum
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hpow_le
        (pow_nonneg (Nat.cast_nonneg qlongLineOrder) qlongLineOrder))
      hexp_le (Real.exp_nonneg _)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg qlongLineOrder) qlongLineOrder)
        (mul_nonneg (pow_nonneg hM0_pos.le qlongLineOrder) (Real.rpow_nonneg hnR_pos.le _)))
    calc
      _ ≤ (qlongLineOrder : ℝ) ^ qlongLineOrder * (M0 ^ qlongLineOrder * (n : ℝ) ^ (-25 : ℝ)) *
            Real.exp C_E := by simpa only [mul_assoc] using h1
      _ = (C_line * Real.exp C_E) * (n : ℝ) ^ (-25 : ℝ) := by dsimp only [C_line]; ring

/-- Future-rectangle short/medium line exception event for `Qlong`. -/
def qlongExLine (n t i j : ℕ) (out : State) : Prop :=
  ∃ q < t + 1,
    let sq := run (sc₀ n) (decode out) q
    GoodPrefix (sc₀ n) (P n) q sq ∧
    ∃ m, (m = i ∨ m = j) ∧
      ∃ pq ∈ NibbleConcreteG2Closure.g2Checks n,
        pq.1 ≠ pq.2 ∧ stepSize pq.1 pq.2 ≤ aStar0 n ∧
        (1 / (stepSize pq.1 pq.2 : ℝ)) * (n : ℝ) ^ (eta0 / 400) <
          futureLineWeight n q sq m (NibbleConcreteG2Closure.g2Line n pq)

/-- Union tail bound for `qlongExLine` at horizon `t + 1`. -/
theorem qlongExLine_prob_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ i j : ℕ,
        t + 1 ≤ i → t + 1 ≤ j → i < R₀ n → j < R₀ n →
        expectationFrom (sc₀ n) (fun out => if qlongExLine n t i j out then (1 : ℝ) else 0)
            (t + 1) 0 initial ≤
          2 * (R₀ n : ℝ) * ((NibbleConcreteG2Closure.g2Checks n).card : ℝ) *
            (C * (n : ℝ) ^ (-25 : ℝ)) := by
  obtain ⟨C, hC_nn, hsingle⟩ := futureLineWeight_short_single_check_tail
  refine ⟨C, hC_nn, ?_⟩
  filter_upwards [hsingle, certifiedSchedule_setup cutoff0 eta0,
    eventually_ge_atTop (1 : ℕ)] with n hsin hsetup hn1
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  intro t ht i j hti htj hiR hjR
  let checks := NibbleConcreteG2Closure.g2Checks n
  let perCheck : ℕ → ℕ → (Point × Point) → State → ℝ := fun q m pq out =>
    if pq.1 ≠ pq.2 ∧ stepSize pq.1 pq.2 ≤ aStar0 n ∧
        GoodPrefix (sc₀ n) (P n) q (run (sc₀ n) (decode out) q) ∧
        (1 / (stepSize pq.1 pq.2 : ℝ)) * (n : ℝ) ^ (eta0 / 400) <
          futureLineWeight n q (run (sc₀ n) (decode out) q) m
            (NibbleConcreteG2Closure.g2Line n pq)
    then (1 : ℝ) else 0
  have hpoint : ∀ out : State,
      (if qlongExLine n t i j out then (1 : ℝ) else 0) ≤
        ∑ q ∈ Finset.range (t + 1),
          ((∑ pq ∈ checks, perCheck q i pq out) + (∑ pq ∈ checks, perCheck q j pq out)) := by
    intro out
    by_cases hex : qlongExLine n t i j out
    · rw [ite_eq_left hex]
      obtain ⟨q, hqt, hgp, m, hm_ij, pq, hpq, hne, hstep, hgt⟩ := hex
      have hterm_nn : ∀ q' ∈ Finset.range (t + 1),
          0 ≤ (∑ pq' ∈ checks, perCheck q' i pq' out) + (∑ pq' ∈ checks, perCheck q' j pq' out) :=
        fun _ _ => add_nonneg
          (Finset.sum_nonneg fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num)
          (Finset.sum_nonneg fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num)
      have hsingle_ge : (1 : ℝ) ≤
          (∑ pq' ∈ checks, perCheck q i pq' out) + (∑ pq' ∈ checks, perCheck q j pq' out) := by
        have h1 : perCheck q m pq out = 1 := ite_eq_left ⟨hne, hstep, hgp, hgt⟩
        have hsum_m : (1 : ℝ) ≤ ∑ pq' ∈ checks, perCheck q m pq' out :=
          h1.symm.le.trans (Finset.single_le_sum (f := fun pq' => perCheck q m pq' out)
            (fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num) hpq)
        rcases hm_ij with rfl | rfl
        · exact le_add_of_le_of_nonneg hsum_m
            (Finset.sum_nonneg fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num)
        · exact le_add_of_nonneg_of_le
            (Finset.sum_nonneg fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num) hsum_m
      exact hsingle_ge.trans (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr hqt))
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun _ _ => add_nonneg
        (Finset.sum_nonneg fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num)
        (Finset.sum_nonneg fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num)
  have hle_exp : expectationFrom (sc₀ n) (fun out => if qlongExLine n t i j out then (1 : ℝ) else 0)
      (t + 1) 0 initial ≤
      ∑ q ∈ Finset.range (t + 1),
        ((∑ pq ∈ checks, expectationFrom (sc₀ n) (perCheck q i pq) (t + 1) 0 initial) +
         (∑ pq ∈ checks, expectationFrom (sc₀ n) (perCheck q j pq) (t + 1) 0 initial)) := by
    have h1 := expectationFrom_le_of_le (sc₀ n) _ _ (t + 1) 0 initial
      (fun r _ _ => hinc r) (fun r _ _ v => hshort r v) (fun _ => zero_le_one) hpoint
    rw [expectationFrom_sum] at h1
    refine h1.trans_eq (Finset.sum_congr rfl fun q _ => ?_)
    rw [SubPoissonMomentClosures.expectationFrom_add, expectationFrom_sum, expectationFrom_sum]
  have hper_check : ∀ q ∈ Finset.range (t + 1), ∀ m : ℕ, t + 1 ≤ m → m < R₀ n →
      ∀ pq ∈ checks,
        expectationFrom (sc₀ n) (perCheck q m pq) (t + 1) 0 initial ≤ C * (n : ℝ) ^ (-25 : ℝ) := by
    intro q hq m htm hmR pq hpq
    have hqt : q < t + 1 := Finset.mem_range.mp hq
    have hqR : q < R₀ n := by omega
    have hqm : q ≤ m := by omega
    by_cases hcond : pq.1 ≠ pq.2 ∧ stepSize pq.1 pq.2 ≤ aStar0 n
    · have hlift := expectationFrom_run_decode_eq (sc₀ n)
        (fun s => if GoodPrefix (sc₀ n) (P n) q s ∧
            (1 / (stepSize pq.1 pq.2 : ℝ)) * (n : ℝ) ^ (eta0 / 400) <
              futureLineWeight n q s m (NibbleConcreteG2Closure.g2Line n pq)
          then (1 : ℝ) else 0) hinc hshort (Nat.le_of_lt hqt)
      have hcongr : expectationFrom (sc₀ n) (perCheck q m pq) (t + 1) 0 initial =
          expectationFrom (sc₀ n)
            (fun out => if GoodPrefix (sc₀ n) (P n) q (run (sc₀ n) (decode out) q) ∧
                (1 / (stepSize pq.1 pq.2 : ℝ)) * (n : ℝ) ^ (eta0 / 400) <
                  futureLineWeight n q (run (sc₀ n) (decode out) q) m
                    (NibbleConcreteG2Closure.g2Line n pq)
              then (1 : ℝ) else 0) (t + 1) 0 initial := by
        refine congrArg (fun f => expectationFrom (sc₀ n) f (t + 1) 0 initial) (funext fun out => ?_)
        dsimp only [perCheck]
        by_cases hgp : GoodPrefix (sc₀ n) (P n) q (run (sc₀ n) (decode out) q) ∧
            (1 / (stepSize pq.1 pq.2 : ℝ)) * (n : ℝ) ^ (eta0 / 400) <
              futureLineWeight n q (run (sc₀ n) (decode out) q) m
                (NibbleConcreteG2Closure.g2Line n pq)
        · rw [ite_eq_left ⟨hcond.1, hcond.2, hgp.1, hgp.2⟩, ite_eq_left hgp]
        · rw [ite_eq_right (fun h => hgp ⟨h.2.2.1, h.2.2.2⟩), ite_eq_right hgp]
      rw [hcongr, hlift]
      exact hsin q hqR m hqm hmR pq hpq hcond.1 hcond.2
    · have h0 : expectationFrom (sc₀ n) (perCheck q m pq) (t + 1) 0 initial = 0 := by
        have hz : perCheck q m pq = fun _ => (0 : ℝ) * (1 : ℝ) := funext fun out => by
          rw [zero_mul]; exact ite_eq_right fun h => hcond ⟨h.1, h.2.1⟩
        rw [hz, SubPoissonMomentClosures.expectationFrom_const_mul, zero_mul]
      rw [h0]
      exact mul_nonneg hC_nn (Real.rpow_nonneg hn_pos.le _)
  have hsum_q : ∀ q ∈ Finset.range (t + 1),
      (∑ pq ∈ checks, expectationFrom (sc₀ n) (perCheck q i pq) (t + 1) 0 initial) +
      (∑ pq ∈ checks, expectationFrom (sc₀ n) (perCheck q j pq) (t + 1) 0 initial) ≤
      2 * (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)) := by
    intro q hq
    have hi_le : (∑ pq ∈ checks, expectationFrom (sc₀ n) (perCheck q i pq) (t + 1) 0 initial) ≤
        (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)) :=
      (Finset.sum_le_sum fun pq hpq => hper_check q hq i hti hiR pq hpq).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hj_le : (∑ pq ∈ checks, expectationFrom (sc₀ n) (perCheck q j pq) (t + 1) 0 initial) ≤
        (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)) :=
      (Finset.sum_le_sum fun pq hpq => hper_check q hq j htj hjR pq hpq).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    linarith only [hi_le, hj_le]
  calc
    _ ≤ ∑ _q ∈ Finset.range (t + 1), (2 * (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ))) :=
      hle_exp.trans (Finset.sum_le_sum hsum_q)
    _ = ((t + 1 : ℕ) : ℝ) * (2 * (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (R₀ n : ℝ) * (2 * (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show t + 1 ≤ R₀ n by omega))
        (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
          (mul_nonneg hC_nn (Real.rpow_nonneg hn_pos.le _)))
    _ = 2 * (R₀ n : ℝ) * (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)) := by ring

/-- Future-rectangle active-collinearity weight around `z` on `R_m` at round `q`. -/
noncomputable def futureActiveWeight (n q : ℕ) (st : State) (m : ℕ) (z : Point) : ℝ :=
  ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
    if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ w ≠ z ∧
        ∃ u ∈ st.raw, u ≠ w ∧ u ≠ z ∧ det w z u = 0
    then 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) q st w)
    else 0

/-- Moment order for future-rectangle active-collinearity weights (`qlongActOrder * (eta0/400) ≥ 28`). -/
noncomputable def qlongActOrder : ℕ := Nat.ceil ((28 : ℝ) / (eta0 / 400))

private theorem qlongActOrder_mul_slack_ge : (28 : ℝ) ≤ (qlongActOrder : ℝ) * (eta0 / 400) := by
  have hpos : (0 : ℝ) < eta0 / 400 := by norm_num [eta0]
  exact (div_le_iff₀ hpos).mp (Nat.le_ceil ((28 : ℝ) / (eta0 / 400)))

private theorem collinearPairs_card_le (n : ℕ) (hn : 1 ≤ n) (z : Point) (hz : z ∈ RawNibbleTarget.grid n) :
    (((RawNibbleTarget.grid n ×ˢ RawNibbleTarget.grid n).filter
      (fun p => p.1 ≠ z ∧ p.2 ≠ z ∧ p.1 ≠ p.2 ∧ det p.2 z p.1 = 0)).card : ℝ) ≤
      48 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := by
  let Pz := (RawNibbleTarget.grid n ×ˢ RawNibbleTarget.grid n).filter
    (fun p => p.1 ≠ z ∧ p.2 ≠ z ∧ p.1 ≠ p.2 ∧ det p.2 z p.1 = 0)
  have hcover : Pz ⊆ (shortDirections n).biUnion
      (fun d => lineVertices (RawNibbleTarget.grid n) z d ×ˢ lineVertices (RawNibbleTarget.grid n) z d) := by
    intro p hp
    obtain ⟨hp_prod, hp1z, hp2z, _, hdet⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1G, hp2G⟩ := Finset.mem_product.mp hp_prod
    obtain ⟨d, hd_s, hd_sz, hd_det⟩ := canonical_dir_of_pair z p.1 hp1z
    obtain ⟨_, hd_prim, hd_or⟩ := mem_shortDirections_iff.mp hd_s
    have hd_ne : d ≠ (0, 0) := by rintro rfl; norm_num at hd_prim
    have hd_lt : directionSize d < n := hd_sz ▸ directionSize_normalizedDirection_lt
      ((RawNibbleTarget.mem_grid_iff n z).mp hz) ((RawNibbleTarget.mem_grid_iff n p.1).mp hp1G) hp1z
    have hd_mem : d ∈ shortDirections n :=
      mem_shortDirections_iff.mpr ⟨hd_lt.le, hd_prim, hd_or⟩
    refine Finset.mem_biUnion.mpr ⟨d, hd_mem, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨hp1G, hd_det⟩
    · refine Finset.mem_filter.mpr ⟨hp2G, ?_⟩
      have hdet' : det z p.1 p.2 = 0 := by unfold det at hdet ⊢; linarith
      exact (det_eq_zero_iff_detFromLine_eq_zero hd_ne hp1z hd_det p.2).mp hdet'
  have h1 : (Pz.card : ℝ) ≤
      ∑ d ∈ shortDirections n, ((lineVertices (RawNibbleTarget.grid n) z d).card : ℝ) ^ 2 := by
    have hc := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hcR : (Pz.card : ℝ) ≤ ∑ d ∈ shortDirections n,
        ((lineVertices (RawNibbleTarget.grid n) z d ×ˢ lineVertices (RawNibbleTarget.grid n) z d).card : ℝ) := by
      exact_mod_cast hc
    refine hcR.trans_eq (Finset.sum_congr rfl fun d _ => ?_)
    rw [Finset.card_product, Nat.cast_mul, sq]
  have hMaps : ∀ d ∈ shortDirections n, directionSize d ∈ Finset.Icc 1 n := by
    intro d hd
    obtain ⟨hsize, hprim, _⟩ := mem_shortDirections_iff.mp hd
    refine Finset.mem_Icc.mpr ⟨?_, hsize⟩
    by_contra h0
    have hz0 : directionSize d = 0 := by omega
    unfold directionSize at hz0
    have hd0 : d = (0, 0) := Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega))
    rw [hd0] at hprim; norm_num at hprim
  rw [← Finset.sum_fiberwise_of_maps_to hMaps] at h1
  have hshell : ∀ a ∈ Finset.Icc 1 n,
      (∑ d ∈ (shortDirections n).filter (fun d => directionSize d = a),
        ((lineVertices (RawNibbleTarget.grid n) z d).card : ℝ) ^ 2) ≤
      48 * (n : ℝ) ^ 2 / (a : ℝ) := by
    intro a ha
    obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp ha
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
    have hper_d : ∀ d ∈ (shortDirections n).filter (fun d => directionSize d = a),
        ((lineVertices (RawNibbleTarget.grid n) z d).card : ℝ) ^ 2 ≤ (2 * (n : ℝ) / (a : ℝ)) ^ 2 := by
      intro d hd
      obtain ⟨hd_s, hda⟩ := Finset.mem_filter.mp hd
      obtain ⟨_, hd_prim, hd_or⟩ := mem_shortDirections_iff.mp hd_s
      have hd_ne0 : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
        rcases hd_or with hx | rfl
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have hstep_d : PrimitiveLineHarmonic.step d = (a : ℤ) := by
        rw [← hda]; unfold PrimitiveLineHarmonic.step directionSize
        rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]
      have hcard := PrimitiveLineHitting.line_grid_card_mul_step_lt z d n
        (lineVertices (RawNibbleTarget.grid n) z d) hd_prim
        (by rw [hstep_d]; exact_mod_cast ha1)
        (fun u hu => (RawNibbleTarget.mem_grid_iff n u).mp (Finset.mem_filter.mp hu).1)
        (fun u hu => (Finset.mem_filter.mp hu).2)
      rw [hstep_d] at hcard
      have hcardR : ((lineVertices (RawNibbleTarget.grid n) z d).card : ℝ) * (a : ℝ) ≤ 2 * (n : ℝ) := by
        have h2' : ((lineVertices (RawNibbleTarget.grid n) z d).card : ℝ) * (a : ℝ) ≤ (n : ℝ) + (a : ℝ) := by
          exact_mod_cast hcard.le
        have hanR : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
        linarith
      have hle : ((lineVertices (RawNibbleTarget.grid n) z d).card : ℝ) ≤ 2 * (n : ℝ) / (a : ℝ) :=
        (le_div_iff₀ ha_pos).mpr hcardR
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
    have hcnt : (((shortDirections n).filter (fun d => directionSize d = a)).card : ℝ) ≤ 12 * (a : ℝ) := by
      have hcard_le : ((shortDirections n).filter (fun d => directionSize d = a)).card ≤ 12 * a :=
        signed_direction_shell_card_le a ((shortDirections n).filter (fun d => directionSize d = a))
          (by omega) (fun d hd => by
            rw [← (Finset.mem_filter.mp hd).2]
            unfold PrimitiveLineHarmonic.step directionSize
            rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs])
      exact_mod_cast hcard_le
    calc
      _ ≤ ∑ _d ∈ (shortDirections n).filter (fun d => directionSize d = a), (2 * (n : ℝ) / (a : ℝ)) ^ 2 :=
        Finset.sum_le_sum hper_d
      _ = (((shortDirections n).filter (fun d => directionSize d = a)).card : ℝ) * (2 * (n : ℝ) / (a : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * (a : ℝ)) * (2 * (n : ℝ) / (a : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcnt (sq_nonneg _)
      _ = 48 * (n : ℝ) ^ 2 / (a : ℝ) := by field_simp [ha_pos.ne']; ring
  have hharm : ∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
    have hIcc : ∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ)) = (_root_.harmonic n : ℝ) := by
      rw [_root_.harmonic, Rat.cast_sum]
      refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
      · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_Icc] at ha₁ ha₂; omega
      · intro k hk; rw [Finset.mem_range] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha; rw [Finset.mem_Icc] at ha
        have hsub : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast Nat.sub_add_cancel ha.1
        simp [hsub]
    rw [hIcc]; exact harmonic_le_one_add_log n
  calc
    (Pz.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 n, 48 * (n : ℝ) ^ 2 / (a : ℝ) :=
      h1.trans (Finset.sum_le_sum hshell)
    _ = 48 * (n : ℝ) ^ 2 * ∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ 48 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hharm (by positivity)

private theorem line_fiber_card_le_side (n : ℕ) (hn : 1 ≤ n) (z x : Point) (hxz : x ≠ z) :
    (((RawNibbleTarget.grid n).filter (fun y => det y z x = 0)).card : ℝ) ≤ (n : ℝ) := by
  obtain ⟨d, hd_s, _, hd_det⟩ := canonical_dir_of_pair z x hxz
  obtain ⟨_, hd_prim, hd_or⟩ := mem_shortDirections_iff.mp hd_s
  have hd_ne : d ≠ (0, 0) := by rintro rfl; norm_num at hd_prim
  have hd_ne0 : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    rcases hd_or with hx | rfl
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hsub : (RawNibbleTarget.grid n).filter (fun y => det y z x = 0) ⊆
      lineVertices (RawNibbleTarget.grid n) z d := by
    intro y hy
    obtain ⟨hyG, hdet⟩ := Finset.mem_filter.mp hy
    have hdet' : det z x y = 0 := by unfold det at hdet ⊢; linarith
    exact Finset.mem_filter.mpr ⟨hyG,
      (det_eq_zero_iff_detFromLine_eq_zero hd_ne hxz hd_det y).mp hdet'⟩
  have hpos : 0 < directionSize d := by
    by_contra h0
    have hz0 : directionSize d = 0 := by omega
    unfold directionSize at hz0
    exact hd_ne (Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega)))
  have hstep_d : PrimitiveLineHarmonic.step d = (directionSize d : ℤ) := by
    unfold PrimitiveLineHarmonic.step directionSize
    rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]
  have hcard := PrimitiveLineHitting.line_grid_card_mul_step_lt z d n
    (lineVertices (RawNibbleTarget.grid n) z d) hd_prim
    (by rw [hstep_d]; exact_mod_cast hpos)
    (fun u hu => (RawNibbleTarget.mem_grid_iff n u).mp (Finset.mem_filter.mp hu).1)
    (fun u hu => (Finset.mem_filter.mp hu).2)
  rw [hstep_d] at hcard
  have hle_n : (lineVertices (RawNibbleTarget.grid n) z d).card ≤ n := by
    have h1 : ((lineVertices (RawNibbleTarget.grid n) z d).card : ℤ) * (directionSize d : ℤ) <
        (n : ℤ) + (directionSize d : ℤ) := hcard
    by_contra! hgt
    have h2 : ((n + 1 : ℕ) : ℤ) * (directionSize d : ℤ) ≤
        ((lineVertices (RawNibbleTarget.grid n) z d).card : ℤ) * (directionSize d : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) (by omega)
    nlinarith
  exact_mod_cast (Finset.card_le_card hsub).trans hle_n

/-- Peeling bound for the `k`-th moment combinatorial sum over collinear pairs `(u, w) ∈ Pz`. -/
private theorem futureActive_peeling_sum_le (n : ℕ) (hn : 1 ≤ n) (z : Point)
    (hz : z ∈ RawNibbleTarget.grid n) (Pz : Finset (Point × Point))
    (hPz : ∀ p ∈ Pz, p.1 ∈ RawNibbleTarget.grid n ∧ p.2 ∈ RawNibbleTarget.grid n ∧
      p.1 ≠ z ∧ p.2 ≠ z ∧ p.1 ≠ p.2 ∧ det p.2 z p.1 = 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ (m : ℕ) (T0 U0 : Finset Point),
      (∑ f : Fin m → Pz,
        ((a / (n : ℝ)) ^ ((T0 ∪ Finset.univ.image (fun i => (f i).1.1)).card - T0.card)) *
        ((b / (n : ℝ)) ^ ((U0 ∪ Finset.univ.image (fun i => (f i).1.2)).card - U0.card))) ≤
      (48 * a * b * (1 + Real.log (n : ℝ)) +
        ((T0.card + m : ℕ) : ℝ) * b +
        ((U0.card + m : ℕ) : ℝ) * a +
        ((T0.card + m : ℕ) : ℝ) * ((U0.card + m : ℕ) : ℝ)) ^ m := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hPz_card : (Pz.card : ℝ) ≤ 48 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := by
    have hsub : Pz ⊆ (RawNibbleTarget.grid n ×ˢ RawNibbleTarget.grid n).filter
        (fun p => p.1 ≠ z ∧ p.2 ≠ z ∧ p.1 ≠ p.2 ∧ det p.2 z p.1 = 0) := by
      intro p hp
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hPz p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3, h4, h5, h6⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (collinearPairs_card_le n hn z hz)
  intro m
  induction m with
  | zero =>
    intro T0 U0
    simp
  | succ m ih =>
    intro T0 U0
    let stepC := 48 * a * b * (1 + Real.log (n : ℝ)) +
      ((T0.card + (m + 1) : ℕ) : ℝ) * b +
      ((U0.card + (m + 1) : ℕ) : ℝ) * a +
      ((T0.card + (m + 1) : ℕ) : ℝ) * ((U0.card + (m + 1) : ℕ) : ℝ)
    have hstepC_nn : 0 ≤ stepC := by positivity
    have hsplit : (∑ f : Fin (m + 1) → Pz,
          ((a / (n : ℝ)) ^ ((T0 ∪ Finset.univ.image (fun i => (f i).1.1)).card - T0.card)) *
          ((b / (n : ℝ)) ^ ((U0 ∪ Finset.univ.image (fun i => (f i).1.2)).card - U0.card))) =
        ∑ p : Pz, ∑ g : Fin m → Pz,
          ((a / (n : ℝ)) ^ ((T0 ∪ insert p.1.1 (Finset.univ.image (fun i => (g i).1.1))).card - T0.card)) *
          ((b / (n : ℝ)) ^ ((U0 ∪ insert p.1.2 (Finset.univ.image (fun i => (g i).1.2))).card - U0.card)) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Pz)).symm _ _ fun f => ?_
      have himg1 : Finset.univ.image (fun i : Fin (m + 1) => (f i).1.1) =
          insert (f 0).1.1 (Finset.univ.image (fun i : Fin m => (f i.succ).1.1)) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨j.succ, rfl⟩
      have himg2 : Finset.univ.image (fun i : Fin (m + 1) => (f i).1.2) =
          insert (f 0).1.2 (Finset.univ.image (fun i : Fin m => (f i.succ).1.2)) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨j.succ, rfl⟩
      dsimp [Fin.consEquiv, Fin.tail]
      rw [himg1, himg2]
    rw [hsplit]
    have hper_p : ∀ p : Pz,
        (∑ g : Fin m → Pz,
          ((a / (n : ℝ)) ^ ((T0 ∪ insert p.1.1 (Finset.univ.image (fun i => (g i).1.1))).card - T0.card)) *
          ((b / (n : ℝ)) ^ ((U0 ∪ insert p.1.2 (Finset.univ.image (fun i => (g i).1.2))).card - U0.card))) ≤
        (if p.1.1 ∈ T0 then (1 : ℝ) else a / (n : ℝ)) *
        (if p.1.2 ∈ U0 then (1 : ℝ) else b / (n : ℝ)) *
        stepC ^ m := by
      intro p
      let T1 := insert p.1.1 T0
      let U1 := insert p.1.2 U0
      have hrew : ∀ g : Fin m → Pz,
          ((a / (n : ℝ)) ^ ((T0 ∪ insert p.1.1 (Finset.univ.image (fun i => (g i).1.1))).card - T0.card)) *
          ((b / (n : ℝ)) ^ ((U0 ∪ insert p.1.2 (Finset.univ.image (fun i => (g i).1.2))).card - U0.card)) =
          ((if p.1.1 ∈ T0 then (1 : ℝ) else a / (n : ℝ)) *
           (if p.1.2 ∈ U0 then (1 : ℝ) else b / (n : ℝ))) *
          (((a / (n : ℝ)) ^ ((T1 ∪ Finset.univ.image (fun i => (g i).1.1)).card - T1.card)) *
           ((b / (n : ℝ)) ^ ((U1 ∪ Finset.univ.image (fun i => (g i).1.2)).card - U1.card))) := by
        intro g
        have hTeq : T0 ∪ insert p.1.1 (Finset.univ.image (fun i => (g i).1.1)) =
            T1 ∪ Finset.univ.image (fun i => (g i).1.1) := by
          ext x; simp [T1]
        have hUeq : U0 ∪ insert p.1.2 (Finset.univ.image (fun i => (g i).1.2)) =
            U1 ∪ Finset.univ.image (fun i => (g i).1.2) := by
          ext x; simp [U1]
        rw [hTeq, hUeq]
        have hT_pow : (a / (n : ℝ)) ^ ((T1 ∪ Finset.univ.image (fun i => (g i).1.1)).card - T0.card) =
            (if p.1.1 ∈ T0 then (1 : ℝ) else a / (n : ℝ)) *
              (a / (n : ℝ)) ^ ((T1 ∪ Finset.univ.image (fun i => (g i).1.1)).card - T1.card) := by
          by_cases h1 : p.1.1 ∈ T0
          · rw [ite_eq_left h1, one_mul]; congr 2; simp [T1, Finset.insert_eq_of_mem h1]
          · rw [ite_eq_right h1]
            have hcard1 : T1.card = T0.card + 1 := Finset.card_insert_of_notMem h1
            have hle1 : T1.card ≤ (T1 ∪ Finset.univ.image (fun i => (g i).1.1)).card :=
              Finset.card_le_card Finset.subset_union_left
            have hsub_eq : (T1 ∪ Finset.univ.image (fun i => (g i).1.1)).card - T0.card =
                ((T1 ∪ Finset.univ.image (fun i => (g i).1.1)).card - T1.card) + 1 := by omega
            rw [hsub_eq, pow_succ, mul_comm]
        have hU_pow : (b / (n : ℝ)) ^ ((U1 ∪ Finset.univ.image (fun i => (g i).1.2)).card - U0.card) =
            (if p.1.2 ∈ U0 then (1 : ℝ) else b / (n : ℝ)) *
              (b / (n : ℝ)) ^ ((U1 ∪ Finset.univ.image (fun i => (g i).1.2)).card - U1.card) := by
          by_cases h2 : p.1.2 ∈ U0
          · rw [ite_eq_left h2, one_mul]; congr 2; simp [U1, Finset.insert_eq_of_mem h2]
          · rw [ite_eq_right h2]
            have hcard2 : U1.card = U0.card + 1 := Finset.card_insert_of_notMem h2
            have hle2 : U1.card ≤ (U1 ∪ Finset.univ.image (fun i => (g i).1.2)).card :=
              Finset.card_le_card Finset.subset_union_left
            have hsub_eq : (U1 ∪ Finset.univ.image (fun i => (g i).1.2)).card - U0.card =
                ((U1 ∪ Finset.univ.image (fun i => (g i).1.2)).card - U1.card) + 1 := by omega
            rw [hsub_eq, pow_succ, mul_comm]
        rw [hT_pow, hU_pow]; ring
      rw [Finset.sum_congr rfl fun g _ => hrew g, ← Finset.mul_sum]
      have hcoeff_nn : 0 ≤ (if p.1.1 ∈ T0 then (1 : ℝ) else a / (n : ℝ)) *
          (if p.1.2 ∈ U0 then (1 : ℝ) else b / (n : ℝ)) :=
        mul_nonneg (by split_ifs; exact zero_le_one; exact div_nonneg ha hn_pos.le)
          (by split_ifs; exact zero_le_one; exact div_nonneg hb hn_pos.le)
      have hih := ih T1 U1
      have hT1_le : T1.card + m ≤ T0.card + (m + 1) := by
        have h := Finset.card_insert_le p.1.1 T0
        change (insert p.1.1 T0).card + m ≤ T0.card + (m + 1); omega
      have hU1_le : U1.card + m ≤ U0.card + (m + 1) := by
        have h := Finset.card_insert_le p.1.2 U0
        change (insert p.1.2 U0).card + m ≤ U0.card + (m + 1); omega
      have hbase_le : 48 * a * b * (1 + Real.log (n : ℝ)) +
            ((T1.card + m : ℕ) : ℝ) * b +
            ((U1.card + m : ℕ) : ℝ) * a +
            ((T1.card + m : ℕ) : ℝ) * ((U1.card + m : ℕ) : ℝ) ≤ stepC := by
        dsimp only [stepC]
        have hT1R : ((T1.card + m : ℕ) : ℝ) ≤ ((T0.card + (m + 1) : ℕ) : ℝ) := by exact_mod_cast hT1_le
        have hU1R : ((U1.card + m : ℕ) : ℝ) ≤ ((U0.card + (m + 1) : ℕ) : ℝ) := by exact_mod_cast hU1_le
        have hmul1 : ((T1.card + m : ℕ) : ℝ) * b ≤ ((T0.card + (m + 1) : ℕ) : ℝ) * b :=
          mul_le_mul_of_nonneg_right hT1R hb
        have hmul2 : ((U1.card + m : ℕ) : ℝ) * a ≤ ((U0.card + (m + 1) : ℕ) : ℝ) * a :=
          mul_le_mul_of_nonneg_right hU1R ha
        have hmul3 : ((T1.card + m : ℕ) : ℝ) * ((U1.card + m : ℕ) : ℝ) ≤
            ((T0.card + (m + 1) : ℕ) : ℝ) * ((U0.card + (m + 1) : ℕ) : ℝ) :=
          mul_le_mul hT1R hU1R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith
      have hpow_le := pow_le_pow_left₀ (by positivity) hbase_le m
      exact mul_le_mul_of_nonneg_left (hih.trans hpow_le) hcoeff_nn
    have hsum_p : (∑ p : Pz,
        (if p.1.1 ∈ T0 then (1 : ℝ) else a / (n : ℝ)) *
        (if p.1.2 ∈ U0 then (1 : ℝ) else b / (n : ℝ))) ≤ stepC := by
      rw [Finset.univ_eq_attach, Finset.sum_attach Pz (fun p =>
        (if p.1 ∈ T0 then (1 : ℝ) else a / (n : ℝ)) *
        (if p.2 ∈ U0 then (1 : ℝ) else b / (n : ℝ)))]
      have hle4 : (∑ p ∈ Pz,
          (if p.1 ∈ T0 then (1 : ℝ) else a / (n : ℝ)) *
          (if p.2 ∈ U0 then (1 : ℝ) else b / (n : ℝ))) ≤
        (∑ _p ∈ Pz, (a / (n : ℝ)) * (b / (n : ℝ))) +
        (∑ p ∈ Pz, if p.1 ∈ T0 then b / (n : ℝ) else 0) +
        (∑ p ∈ Pz, if p.2 ∈ U0 then a / (n : ℝ) else 0) +
        (∑ p ∈ Pz, if p.1 ∈ T0 ∧ p.2 ∈ U0 then (1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases h1 : p.1 ∈ T0 <;> by_cases h2 : p.2 ∈ U0 <;>
          simp [h1, h2] <;> positivity
      have hc1 : (∑ _p ∈ Pz, (a / (n : ℝ)) * (b / (n : ℝ))) ≤ 48 * a * b * (1 + Real.log (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        calc
          (Pz.card : ℝ) * ((a / (n : ℝ)) * (b / (n : ℝ)))
            ≤ (48 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) * ((a / (n : ℝ)) * (b / (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hPz_card (mul_nonneg (div_nonneg ha hn_pos.le) (div_nonneg hb hn_pos.le))
          _ = 48 * a * b * (1 + Real.log (n : ℝ)) := by field_simp [hn_pos.ne']
      have hc2 : (∑ p ∈ Pz, if p.1 ∈ T0 then b / (n : ℝ) else 0) ≤ (T0.card : ℝ) * b := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard_le : ((Pz.filter (fun p => p.1 ∈ T0)).card : ℝ) ≤ (T0.card : ℝ) * (n : ℝ) := by
          have hsub : Pz.filter (fun p => p.1 ∈ T0) ⊆
              (T0.erase z).biUnion (fun u => ((RawNibbleTarget.grid n).filter (fun w => det w z u = 0)).image (fun w => (u, w))) := by
            intro p hp
            obtain ⟨hpP, hp1T⟩ := Finset.mem_filter.mp hp
            obtain ⟨_, hp2G, hp1z, _, _, hdet⟩ := hPz p hpP
            exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_erase.mpr ⟨hp1z, hp1T⟩,
              Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hp2G, hdet⟩, rfl⟩⟩
          have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          have hcR : ((Pz.filter (fun p => p.1 ∈ T0)).card : ℝ) ≤
              ∑ u ∈ T0.erase z, ((((RawNibbleTarget.grid n).filter (fun w => det w z u = 0)).image (fun w => (u, w))).card : ℝ) := by
            exact_mod_cast hc
          refine hcR.trans ?_
          have hper_u : ∀ u ∈ T0.erase z,
              ((((RawNibbleTarget.grid n).filter (fun w => det w z u = 0)).image (fun w => (u, w))).card : ℝ) ≤ (n : ℝ) :=
            fun u hu => (by exact_mod_cast Finset.card_image_le : _ ≤ _).trans
              (line_fiber_card_le_side n hn z u (Finset.mem_erase.mp hu).1)
          calc
            _ ≤ ∑ _u ∈ T0.erase z, (n : ℝ) := Finset.sum_le_sum hper_u
            _ = ((T0.erase z).card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (T0.card : ℝ) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hn_pos.le
        calc
          _ ≤ ((T0.card : ℝ) * (n : ℝ)) * (b / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (div_nonneg hb hn_pos.le)
          _ = (T0.card : ℝ) * b := by field_simp [hn_pos.ne']
      have hc3 : (∑ p ∈ Pz, if p.2 ∈ U0 then a / (n : ℝ) else 0) ≤ (U0.card : ℝ) * a := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard_le : ((Pz.filter (fun p => p.2 ∈ U0)).card : ℝ) ≤ (U0.card : ℝ) * (n : ℝ) := by
          have hsub : Pz.filter (fun p => p.2 ∈ U0) ⊆
              (U0.erase z).biUnion (fun w => ((RawNibbleTarget.grid n).filter (fun u => det u z w = 0)).image (fun u => (u, w))) := by
            intro p hp
            obtain ⟨hpP, hp2U⟩ := Finset.mem_filter.mp hp
            obtain ⟨hp1G, _, _, hp2z, _, hdet⟩ := hPz p hpP
            refine Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_erase.mpr ⟨hp2z, hp2U⟩,
              Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨hp1G, by unfold det at hdet ⊢; linarith⟩, rfl⟩⟩
          have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          have hcR : ((Pz.filter (fun p => p.2 ∈ U0)).card : ℝ) ≤
              ∑ w ∈ U0.erase z, ((((RawNibbleTarget.grid n).filter (fun u => det u z w = 0)).image (fun u => (u, w))).card : ℝ) := by
            exact_mod_cast hc
          refine hcR.trans ?_
          have hper_w : ∀ w ∈ U0.erase z,
              ((((RawNibbleTarget.grid n).filter (fun u => det u z w = 0)).image (fun u => (u, w))).card : ℝ) ≤ (n : ℝ) :=
            fun w hw => (by exact_mod_cast Finset.card_image_le : _ ≤ _).trans
              (line_fiber_card_le_side n hn z w (Finset.mem_erase.mp hw).1)
          calc
            _ ≤ ∑ _w ∈ U0.erase z, (n : ℝ) := Finset.sum_le_sum hper_w
            _ = ((U0.erase z).card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (U0.card : ℝ) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hn_pos.le
        calc
          _ ≤ ((U0.card : ℝ) * (n : ℝ)) * (a / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (div_nonneg ha hn_pos.le)
          _ = (U0.card : ℝ) * a := by field_simp [hn_pos.ne']
      have hc4 : (∑ p ∈ Pz, if p.1 ∈ T0 ∧ p.2 ∈ U0 then (1 : ℝ) else 0) ≤ (T0.card : ℝ) * (U0.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : Pz.filter (fun p => p.1 ∈ T0 ∧ p.2 ∈ U0) ⊆ T0 ×ˢ U0 := fun p hp => by
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_product.mpr ⟨h1, h2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_product] at hc
        exact_mod_cast hc
      have hT_le : (T0.card : ℝ) ≤ ((T0.card + (m + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right T0.card (m + 1)
      have hU_le : (U0.card : ℝ) ≤ ((U0.card + (m + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right U0.card (m + 1)
      dsimp only [stepC]
      nlinarith [hle4, hc1, hc2, hc3, hc4, mul_le_mul_of_nonneg_right hT_le hb,
        mul_le_mul_of_nonneg_right hU_le ha, mul_le_mul hT_le hU_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    calc
      _ ≤ ∑ p : Pz, ((if p.1.1 ∈ T0 then (1 : ℝ) else a / (n : ℝ)) *
            (if p.1.2 ∈ U0 then (1 : ℝ) else b / (n : ℝ)) * stepC ^ m) :=
        Finset.sum_le_sum fun p _ => hper_p p
      _ = (∑ p : Pz, (if p.1.1 ∈ T0 then (1 : ℝ) else a / (n : ℝ)) *
            (if p.1.2 ∈ U0 then (1 : ℝ) else b / (n : ℝ))) * stepC ^ m := by
        rw [← Finset.sum_mul]
      _ ≤ stepC * stepC ^ m := mul_le_mul_of_nonneg_right hsum_p (pow_nonneg hstepC_nn m)
      _ = stepC ^ (m + 1) := by rw [pow_succ']

/-- Single-vertex stopped tail for `futureActiveWeight`. -/
private theorem futureActiveWeight_single_tail :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop, ∀ q < R₀ n, ∀ m : ℕ, q ≤ m → m < R₀ n →
        ∀ z ∈ RawNibbleTarget.grid n,
          expectationFrom (sc₀ n) (fun out =>
              if GoodPrefix (sc₀ n) (P n) q out ∧
                  (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) <
                    futureActiveWeight n q out m z
              then (1 : ℝ) else 0) q 0 initial ≤
            C * (n : ℝ) ^ (-28 : ℝ) := by
  obtain ⟨c_short, hc_pos, _, hshort_ev⟩ := NibbleShortSurvivalClosure.eventually_certifiedSchedule_shortSurvival_lower
  obtain ⟨C_E, _, hOV_ev⟩ := certified_general_hoverlap (2 * qlongActOrder)
  let a0 : ℝ := c_short⁻¹ * B0
  let b0 : ℝ := c_short⁻¹
  have ha0 : 0 ≤ a0 := mul_nonneg (inv_pos.mpr hc_pos).le (by
    have := NibbleMedLineGamma.certifiedSchedule_prefix_increment_le_B0 1 0 (by norm_num)
    simpa using this)
  have hb0 : 0 ≤ b0 := (inv_pos.mpr hc_pos).le
  let C_step : ℝ := 48 * a0 * b0 + (qlongActOrder : ℝ) * b0 + (qlongActOrder : ℝ) * a0 +
    (qlongActOrder : ℝ) * (qlongActOrder : ℝ)
  have hCstep_nn : 0 ≤ C_step := by positivity
  refine ⟨C_step ^ qlongActOrder * Real.exp C_E,
    mul_nonneg (pow_nonneg hCstep_nn _) (Real.exp_nonneg _), ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    hshort_ev, hOV_ev, sampling_le_half_of_reachable_goodBefore] with
    n hn3 hsetup hshort_low hOV hcap_good
  obtain ⟨hside_eq, hgrid_eq, hinc_all, hshort_nn_all⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnR_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hside_pos : 0 < (sc₀ n).side := by rw [hside_eq]; exact hn_pos
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  intro q hq m hqm hmR z hzG
  cases q with
  | zero =>
    have h0 : futureActiveWeight n 0 initial m z = 0 := by
      unfold futureActiveWeight
      refine Finset.sum_eq_zero fun w _ => by simp [initial]
    simp only [expectationFrom, h0]
    have hpos : 0 < (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos hnR_pos _)
    rw [ite_eq_right (fun h => not_lt_of_ge hpos.le h.2)]
    positivity
  | succ q' =>
    have hq'R : q' < R₀ n := Nat.lt_of_succ_lt hq
    obtain ⟨E_bound, hE_sum, hE_ov⟩ := hOV q' hq'R
    let thresh : ℝ := (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400)
    have hthresh_pos : 0 < thresh := mul_pos (by linarith) (Real.rpow_pos_of_pos hnR_pos _)
    let Pz : Finset (Point × Point) :=
      (RawNibbleTarget.grid n ×ˢ ((sc₀ n).grid ∩ (sc₀ n).rectangle m)).filter
        (fun p => p.1 ≠ z ∧ p.2 ≠ z ∧ p.1 ≠ p.2 ∧ det p.2 z p.1 = 0)
    let active : ℕ → State → Prop := fun r s =>
      r ≤ q' + 1 ∧ goodBefore (sc₀ n) (P n) (q' + 1) r s ∧ (r = q' + 1 → P n (q' + 1) s)
    have hactive_mono : ∀ r s bits, active (r + 1) (transition (sc₀ n) r s bits) → active r s := by
      rintro r s bits ⟨hr1_le, hgb1, _⟩
      exact ⟨by omega, goodBefore_mono (sc₀ n) (P n) (q' + 1) r s bits hgb1, fun hr_eq => by omega⟩
    have hcap : ∀ r < q' + 1, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
        ∀ w : (sc₀ n).grid, sampling (sc₀ n) r s w.val ≤ 1 / 2 := fun r hr s hreach hact w =>
      hcap_good (q' + 1) r s hr hreach hact.2.1 w
    let W : State → ℝ := fun out =>
      ∑ p ∈ Pz,
        if p.1 ∈ out.raw ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) p.2 then
          1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out p.2)
        else 0
    have hFA_le_W : ∀ out : State, Reachable (sc₀ n) (q' + 1) 0 initial out →
        futureActiveWeight n (q' + 1) out m z ≤ W out := by
      intro out hreach
      have hraw_sub : out.raw ⊆ RawNibbleTarget.grid n := by
        rw [← hgrid_eq]
        exact reachable_raw_subset_grid (sc₀ n) (q' + 1) 0 initial out (by simp [initial]) hreach
      have hlong := reachable_longSurvival_nonneg (sc₀ n) (q' + 1) 0 initial out hreach (fun _ => zero_le_one)
      have hinv_nn : ∀ w, 0 ≤ 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out w) := fun w =>
        div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort_nn_all (q' + 1) w) (hlong w)))
      unfold futureActiveWeight
      have h1 : (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (out.raw : Set Point) w ∧ w ≠ z ∧
                ∃ u ∈ out.raw, u ≠ w ∧ u ≠ z ∧ det w z u = 0
            then 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out w) else 0) ≤
          ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m, ∑ u ∈ RawNibbleTarget.grid n,
            if u ≠ z ∧ w ≠ z ∧ u ≠ w ∧ det w z u = 0 ∧
                u ∈ out.raw ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) w
            then 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out w) else 0 := by
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs with h
        · obtain ⟨ho, hwz, u, huR, huw, huz, hdet⟩ := h
          calc
            _ = if u ≠ z ∧ w ≠ z ∧ u ≠ w ∧ det w z u = 0 ∧
                  u ∈ out.raw ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) w
                then 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out w) else 0 := by
              rw [ite_eq_left ⟨huz, hwz, huw, hdet, huR, ho⟩]
            _ ≤ _ := Finset.single_le_sum (f := fun u' =>
                if u' ≠ z ∧ w ≠ z ∧ u' ≠ w ∧ det w z u' = 0 ∧
                    u' ∈ out.raw ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) w
                then 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out w) else 0)
              (fun _ _ => by split_ifs; exact hinv_nn w; exact le_rfl) (hraw_sub huR)
        · exact Finset.sum_nonneg fun _ _ => by split_ifs; exact hinv_nn w; exact le_rfl
      refine h1.trans_eq ?_
      rw [Finset.sum_comm]
      dsimp only [W, Pz]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases h1' : u ≠ z ∧ w ≠ z ∧ u ≠ w ∧ det w z u = 0
      · by_cases h2' : u ∈ out.raw ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) w
        · simp [h1', h2']
        · simp [h1', h2']
      · rw [ite_eq_right (fun h => h1' ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩), ite_eq_right h1']
    have hmarkov : expectationFrom (sc₀ n) (fun out =>
          if GoodPrefix (sc₀ n) (P n) (q' + 1) out ∧ thresh < futureActiveWeight n (q' + 1) out m z
          then (1 : ℝ) else 0) (q' + 1) 0 initial ≤
        (1 / thresh ^ qlongActOrder) *
          expectationFrom (sc₀ n) (fun out => if active (q' + 1) out then (W out) ^ qlongActOrder else 0)
            (q' + 1) 0 initial := by
      rw [← SubPoissonMomentClosures.expectationFrom_const_mul]
      apply expectationFrom_le_of_reachable (sc₀ n) _ _ (q' + 1) 0 initial
        (fun r _ _ => hinc_all r) (fun r _ _ v => hshort_nn_all r v) (fun _ => zero_le_one)
      intro out hreach
      have hlong := reachable_longSurvival_nonneg (sc₀ n) (q' + 1) 0 initial out hreach (fun _ => zero_le_one)
      have hW_nn : 0 ≤ W out := Finset.sum_nonneg fun p _ => by
        split_ifs
        · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort_nn_all (q' + 1) p.2) (hlong p.2)))
        · exact le_rfl
      by_cases hl : GoodPrefix (sc₀ n) (P n) (q' + 1) out ∧ thresh < futureActiveWeight n (q' + 1) out m z
      · have hact_out : active (q' + 1) out := by
          have hP_succ : P n (q' + 1) out := by
            have h1 := hl.1 q' (Nat.lt_succ_self q')
            rwa [reachable_replay (sc₀ n) (q' + 1) out hreach] at h1
          exact ⟨le_rfl, fun r hr => hl.1 r (by omega), fun _ => hP_succ⟩
        rw [ite_eq_left hl, ite_eq_left hact_out, one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hthresh_pos _), one_mul]
        exact pow_le_pow_left₀ hthresh_pos.le (hl.2.le.trans (hFA_le_W out hreach)) _
      · rw [ite_eq_right hl]
        refine mul_nonneg (div_nonneg zero_le_one (pow_nonneg hthresh_pos.le _)) ?_
        split_ifs; exact pow_nonneg hW_nn _; exact le_rfl
    have hexpand : ∀ out : State, Reachable (sc₀ n) (q' + 1) 0 initial out →
        (if active (q' + 1) out then (W out) ^ qlongActOrder else 0) ≤
        ∑ f : Fin qlongActOrder → Pz,
          let T := Finset.univ.image (fun i => (f i).1.1)
          let U := Finset.univ.image (fun i => (f i).1.2)
          if active (q' + 1) out ∧ T ⊆ out.raw ∧
              (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x) then
            (b0 / (n : ℝ)) ^ U.card * (∏ x ∈ U, (out.longSurvival x)⁻¹)
          else 0 := by
      intro out hreach
      have hlong := reachable_longSurvival_nonneg (sc₀ n) (q' + 1) 0 initial out hreach (fun _ => zero_le_one)
      by_cases hact : active (q' + 1) out
      · rw [ite_eq_left hact]
        dsimp only [W]
        rw [Finset.sum_pow']
        rw [← Finset.sum_coe_sort (s := Fintype.piFinset (fun _ : Fin qlongActOrder => Pz))]
        have hrew_pi : (∑ f : Fin qlongActOrder → Pz,
            ∏ i : Fin qlongActOrder,
              if (f i).1.1 ∈ out.raw ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) (f i).1.2 then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out (f i).1.2)
              else 0) ≤
            ∑ f : Fin qlongActOrder → Pz,
              let T := Finset.univ.image (fun i => (f i).1.1)
              let U := Finset.univ.image (fun i => (f i).1.2)
              if active (q' + 1) out ∧ T ⊆ out.raw ∧
                  (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x) then
                (b0 / (n : ℝ)) ^ U.card * (∏ x ∈ U, (out.longSurvival x)⁻¹)
              else 0 := by
          refine Finset.sum_le_sum fun f _ => ?_
          dsimp only
          by_cases hall : ∀ i : Fin qlongActOrder,
              (f i).1.1 ∈ out.raw ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) (f i).1.2
          · have hTsub : Finset.univ.image (fun i => (f i).1.1) ⊆ out.raw := by
              intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (hall i).1
            have hUopen : ∀ x ∈ Finset.univ.image (fun i => (f i).1.2),
                OpenFlipWitness.IsOpen (out.raw : Set Point) x := by
              intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (hall i).2
            rw [ite_eq_left ⟨hact, hTsub, hUopen⟩]
            have hprod_eq : (∏ i : Fin qlongActOrder,
                if (f i).1.1 ∈ out.raw ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) (f i).1.2 then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out (f i).1.2)
                else 0) =
              ∏ i : Fin qlongActOrder,
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out (f i).1.2) :=
              Finset.prod_congr rfl fun i _ => ite_eq_left (hall i)
            rw [hprod_eq]
            set U := Finset.univ.image (fun i => (f i).1.2)
            have hG2 : G2 n (q' + 1) out := P_g2 (hact.2.2 rfl)
            have hinv_le1 : ∀ i : Fin qlongActOrder,
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out (f i).1.2) ≤ 1 := by
              intro i
              have hx_rect : (f i).1.2 ∈ (sc₀ n).rectangle m :=
                (Finset.mem_inter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (f i).2).1).2).2
              have hx_act : (f i).1.2 ∈ activeVertices n (q' + 1) :=
                activeVertices_anti hqm (rectangle_subset_activeVertices n m hx_rect)
              have hZ := hG2 (f i).1.2 hx_act
              have hinc_le : (sc₀ n).increment (q' + 1) ≤ ((sc₀ n).side : ℝ) ^ (-eta0 / 5) := by
                rw [hside_eq]; exact certifiedSchedule_increment_le cutoff0 eta0 n (q' + 1) hn_pos
              have hinv := NibbleReplayBridge.G4_inv_compensator_le (sc₀ n) (q' + 1) out (f i).1.2
                (by rw [hside_eq]; exact hnR) eta0_pos alpha_le_one_sub_eta0 hinc_le
                (by simpa only [hside_eq] using hZ)
              rw [hside_eq] at hinv ⊢
              exact hinv.trans (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
            have hfib : (∏ i : Fin qlongActOrder,
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out (f i).1.2)) =
              ∏ x ∈ U, ∏ _i ∈ Finset.univ.filter (fun i => (f i).1.2 = x),
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out x) := by
              rw [← Finset.prod_fiberwise_of_maps_to (g := fun i => (f i).1.2)
                (fun i _ => Finset.mem_image_of_mem (fun i => (f i).1.2) (Finset.mem_univ i))]
              refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun i hi => ?_
              rw [(Finset.mem_filter.mp hi).2]
            rw [hfib]
            have hper_x : ∀ x ∈ U,
                (∏ _i ∈ Finset.univ.filter (fun i => (f i).1.2 = x),
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out x)) ≤
                (b0 / (n : ℝ)) * (out.longSurvival x)⁻¹ := by
              intro x hx
              obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp hx
              have hne_fib : (Finset.univ.filter (fun i => (f i).1.2 = x)).Nonempty :=
                ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
              have hval_nn : 0 ≤ 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out x) :=
                div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort_nn_all (q' + 1) x) (hlong x)))
              have hval_le1 : 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out x) ≤ 1 := by
                rw [← hi0]; exact hinv_le1 i0
              rw [Finset.prod_const]
              have hpow_le : (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out x)) ^
                  (Finset.univ.filter (fun i => (f i).1.2 = x)).card ≤
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out x) :=
                pow_le_of_le_one hval_nn hval_le1 (Finset.card_pos.mpr hne_fib).ne'
              refine hpow_le.trans ?_
              unfold compensator
              rw [hside_eq]
              have hs_low : c_short ≤ (sc₀ n).shortSurvival (q' + 1) x := hshort_low (q' + 1) x
              by_cases hl0 : out.longSurvival x = 0
              · simp [hl0]
              · have hl_pos : 0 < out.longSurvival x := lt_of_le_of_ne (hlong x) (Ne.symm hl0)
                have hs_pos : 0 < (sc₀ n).shortSurvival (q' + 1) x := lt_of_lt_of_le hc_pos hs_low
                calc
                  1 / ((n : ℝ) * ((sc₀ n).shortSurvival (q' + 1) x * out.longSurvival x))
                    = (1 / ((n : ℝ) * (sc₀ n).shortSurvival (q' + 1) x)) * (out.longSurvival x)⁻¹ := by
                      field_simp [hnR_pos.ne', hs_pos.ne', hl_pos.ne']
                  _ ≤ (1 / ((n : ℝ) * c_short)) * (out.longSurvival x)⁻¹ :=
                      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (mul_pos hnR_pos hc_pos)
                        (mul_le_mul_of_nonneg_left hs_low hnR_pos.le)) (inv_nonneg.mpr hl_pos.le)
                  _ = (b0 / (n : ℝ)) * (out.longSurvival x)⁻¹ := by
                      dsimp only [b0]; field_simp [hnR_pos.ne', hc_pos.ne']
            exact (Finset.prod_le_prod₀ (fun x _ => Finset.prod_nonneg fun _ _ =>
              div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort_nn_all (q' + 1) x) (hlong x))))
              hper_x).trans_eq (by rw [Finset.prod_mul_distrib, Finset.prod_const])
          · have hex0 : ∃ i : Fin qlongActOrder,
                ¬ ((f i).1.1 ∈ out.raw ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) (f i).1.2) :=
              not_forall.mp hall
            obtain ⟨i0, hi0⟩ := hex0
            have h0 : (∏ i : Fin qlongActOrder,
                if (f i).1.1 ∈ out.raw ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) (f i).1.2 then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out (f i).1.2)
                else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i0) (ite_eq_right hi0)
            rw [h0]
            split_ifs
            · exact mul_nonneg (pow_nonneg (div_nonneg hb0 hnR_pos.le) _)
                (Finset.prod_nonneg fun x _ => inv_nonneg.mpr (hlong x))
            · exact le_rfl
        have hpi_eq : (∑ f : Fintype.piFinset (fun _ : Fin qlongActOrder => Pz),
            ∏ i : Fin qlongActOrder,
              if (f.1 i).1 ∈ out.raw ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) (f.1 i).2 then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out (f.1 i).2)
              else 0) =
          ∑ f : Fin qlongActOrder → Pz,
            ∏ i : Fin qlongActOrder,
              if (f i).1.1 ∈ out.raw ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) (f i).1.2 then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out (f i).1.2)
              else 0 := by
          refine Fintype.sum_equiv
            { toFun := fun f i => ⟨f.1 i, (Fintype.mem_piFinset.mp f.2) i⟩
              invFun := fun g => ⟨fun i => (g i).1, Fintype.mem_piFinset.mpr fun i => (g i).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } _ _ fun _ => rfl
        exact hpi_eq.le.trans hrew_pi
      · rw [ite_eq_right hact]
        exact Finset.sum_nonneg fun f _ => by dsimp only; rw [ite_eq_right (fun h => hact h.1)]
    have hexp_sum : expectationFrom (sc₀ n)
        (fun out => if active (q' + 1) out then (W out) ^ qlongActOrder else 0) (q' + 1) 0 initial ≤
        ∑ f : Fin qlongActOrder → Pz,
          let T := Finset.univ.image (fun i => (f i).1.1)
          let U := Finset.univ.image (fun i => (f i).1.2)
          ((a0 / (n : ℝ)) ^ T.card * (b0 / (n : ℝ)) ^ U.card) * Real.exp C_E := by
      have h1 := expectationFrom_le_of_reachable (sc₀ n) _ _ (q' + 1) 0 initial
        (fun r _ _ => hinc_all r) (fun r _ _ v => hshort_nn_all r v) (fun _ => zero_le_one) hexpand
      rw [expectationFrom_sum] at h1
      refine h1.trans (Finset.sum_le_sum fun f _ => ?_)
      dsimp only
      set T := Finset.univ.image (fun i => (f i).1.1)
      set U := Finset.univ.image (fun i => (f i).1.2)
      by_cases hdisj : Disjoint T U
      · have hconst : expectationFrom (sc₀ n) (fun out =>
            if active (q' + 1) out ∧ T ⊆ out.raw ∧
                (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x) then
              (b0 / (n : ℝ)) ^ U.card * (∏ x ∈ U, (out.longSurvival x)⁻¹)
            else 0) (q' + 1) 0 initial =
          (b0 / (n : ℝ)) ^ U.card *
            expectationFrom (sc₀ n) (fun out =>
              if active (q' + 1) out ∧ T ⊆ out.raw ∧
                  (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x) then
                ∏ x ∈ U, (out.longSurvival x)⁻¹
              else 0) (q' + 1) 0 initial := by
          rw [← SubPoissonMomentClosures.expectationFrom_const_mul]
          congr 1; ext out; split_ifs <;> ring
        rw [hconst]
        have hT_card : T.card ≤ qlongActOrder := by
          simpa using Finset.card_image_le (f := fun i : Fin qlongActOrder => (f i).1.1) (s := Finset.univ)
        have hU_card : U.card ≤ qlongActOrder := by
          simpa using Finset.card_image_le (f := fun i : Fin qlongActOrder => (f i).1.2) (s := Finset.univ)
        have hT_grid : T ⊆ RawNibbleTarget.grid n := by
          intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_product.mp (Finset.mem_filter.mp (f i).2).1).1
        have hU_grid : U ⊆ RawNibbleTarget.grid n := by
          intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          rw [← hgrid_eq]; exact (Finset.mem_inter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (f i).2).1).2).1
        have hdom := dominance_raw_set_le_reachable (sc₀ n) (q' + 1) T U active c_short⁻¹ E_bound
          hdisj (inv_pos.mpr hc_pos) hside_pos
          (fun r _ => hinc_all r)
          (fun r _ v => lt_of_lt_of_le hc_pos (hshort_low r v))
          (fun r _ u _ => by rw [inv_inv]; exact hshort_low r u)
          hactive_mono hcap
          (fun roundOf _ r hr s hreach hact => by
            have h1sub : takeAt T roundOf r ⊆ RawNibbleTarget.grid n :=
              (Finset.filter_subset _ T).trans hT_grid
            have h2sub : openAt T U roundOf (r + 1) ⊆ RawNibbleTarget.grid n := by
              intro x hx
              rcases Finset.mem_union.mp hx with h | h
              · exact hT_grid (Finset.mem_filter.mp h).1
              · exact hU_grid h
            have h1c : (takeAt T roundOf r).card ≤ 2 * qlongActOrder :=
              ((Finset.card_filter_le _ _).trans hT_card).trans (by omega)
            have h2c : (openAt T U roundOf (r + 1)).card ≤ 2 * qlongActOrder := by
              have hu1 := Finset.card_union_le (T.filter fun u => r + 1 ≤ roundOf u) U
              have hu2 := Finset.card_filter_le T (fun u => r + 1 ≤ roundOf u)
              exact hu1.trans (by omega)
            exact hE_ov (takeAt T roundOf r) (openAt T U roundOf (r + 1)) h1sub h2sub h1c h2c r hr s hreach hact.2.1)
        have hB0 : ∑ r ∈ Finset.range (q' + 1), (sc₀ n).increment r ≤ B0 :=
          NibbleMedLineGamma.certifiedSchedule_prefix_increment_le_B0 n (q' + 1) hn1
        have hpow_T : (c_short⁻¹ * (∑ r ∈ Finset.range (q' + 1), (sc₀ n).increment r) / ((sc₀ n).side : ℝ)) ^ T.card ≤
            (a0 / (n : ℝ)) ^ T.card := by
          rw [hside_eq]
          refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (inv_pos.mpr hc_pos).le
            (Finset.sum_nonneg fun r _ => hinc_all r)) hnR_pos.le) ?_ _
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB0 (inv_pos.mpr hc_pos).le) hnR_pos.le
        have hexp_le : Real.exp (∑ j ∈ Finset.range (q' + 1), E_bound j) ≤ Real.exp C_E :=
          Real.exp_le_exp.mpr hE_sum
        have hdom2 := hdom.trans (mul_le_mul hpow_T hexp_le (Real.exp_nonneg _) (pow_nonneg (div_nonneg ha0 hnR_pos.le) _))
        have hmul := mul_le_mul_of_nonneg_left hdom2 (pow_nonneg (div_nonneg hb0 hnR_pos.le) U.card)
        have heq : (b0 / (n : ℝ)) ^ U.card * ((a0 / (n : ℝ)) ^ T.card * Real.exp C_E) =
            (a0 / (n : ℝ)) ^ T.card * (b0 / (n : ℝ)) ^ U.card * Real.exp C_E := by
          ac_rfl
        refine Eq.trans_le ?_ (hmul.trans_eq heq)
        congr 1; congr 1; funext out
        by_cases h : active (q' + 1) out ∧ T ⊆ out.raw ∧
            ∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x <;>
          simp only [h, ite_true, ite_false]
      · have hzero : ∀ out : State,
            (if active (q' + 1) out ∧ T ⊆ out.raw ∧
                (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x) then
              (b0 / (n : ℝ)) ^ U.card * (∏ x ∈ U, (out.longSurvival x)⁻¹)
            else 0) = 0 := by
          intro out
          refine ite_eq_right fun ⟨_, hT, hU⟩ => ?_
          rw [Finset.not_disjoint_iff] at hdisj
          obtain ⟨x, hxT, hxU⟩ := hdisj
          exact (hU x hxU).1 (hT hxT)
        have h0 : expectationFrom (sc₀ n) (fun out =>
            if active (q' + 1) out ∧ T ⊆ out.raw ∧
                (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x) then
              (b0 / (n : ℝ)) ^ U.card * (∏ x ∈ U, (out.longSurvival x)⁻¹)
            else 0) (q' + 1) 0 initial = 0 := by
          have hz : (fun out => if active (q' + 1) out ∧ T ⊆ out.raw ∧
              (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x) then
            (b0 / (n : ℝ)) ^ U.card * (∏ x ∈ U, (out.longSurvival x)⁻¹)
          else 0) = fun _ => (0 : ℝ) * (1 : ℝ) := funext fun out => by rw [zero_mul]; exact hzero out
          rw [hz, SubPoissonMomentClosures.expectationFrom_const_mul, zero_mul]
        rw [h0]
        exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg ha0 hnR_pos.le) _) (pow_nonneg (div_nonneg hb0 hnR_pos.le) _))
          (Real.exp_nonneg _)
    have hpeel := futureActive_peeling_sum_le n hn1 z hzG Pz (fun p hp => by
      obtain ⟨hp_prod, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
      exact ⟨hp1, hgrid_eq ▸ (Finset.mem_inter.mp hp2).1, h1, h2, h3, h4⟩) a0 b0 ha0 hb0 qlongActOrder ∅ ∅
    simp only [Finset.empty_union, Finset.card_empty, Nat.sub_zero, zero_add] at hpeel
    have hpeel2 : (∑ f : Fin qlongActOrder → Pz,
        ((a0 / (n : ℝ)) ^ (Finset.univ.image (fun i => (f i).1.1)).card) *
        ((b0 / (n : ℝ)) ^ (Finset.univ.image (fun i => (f i).1.2)).card)) ≤
        (C_step * (1 + Real.log (n : ℝ))) ^ qlongActOrder := by
      refine hpeel.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      dsimp only [C_step]
      nlinarith [ha0, hb0, h1log, mul_nonneg (Nat.cast_nonneg (α := ℝ) qlongActOrder) hb0,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) qlongActOrder) ha0,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) qlongActOrder) (Nat.cast_nonneg (α := ℝ) qlongActOrder)]
    have hmom_le : expectationFrom (sc₀ n)
        (fun out => if active (q' + 1) out then (W out) ^ qlongActOrder else 0) (q' + 1) 0 initial ≤
        (C_step * (1 + Real.log (n : ℝ))) ^ qlongActOrder * Real.exp C_E := by
      refine hexp_sum.trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hpeel2 (Real.exp_nonneg _)
    calc
      _ ≤ (1 / thresh ^ qlongActOrder) * ((C_step * (1 + Real.log (n : ℝ))) ^ qlongActOrder * Real.exp C_E) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left hmom_le (div_nonneg zero_le_one (pow_nonneg hthresh_pos.le _)))
      _ = (C_step ^ qlongActOrder * Real.exp C_E) * ((n : ℝ) ^ (-(eta0 / 400))) ^ qlongActOrder := by
        dsimp only [thresh]
        rw [mul_pow, mul_pow, Real.rpow_neg hnR_pos.le, inv_pow]
        have h1l_ne : (1 + Real.log (n : ℝ)) ^ qlongActOrder ≠ 0 := pow_ne_zero _ (by linarith)
        have hrp_ne : ((n : ℝ) ^ (eta0 / 400)) ^ qlongActOrder ≠ 0 := pow_ne_zero _ (Real.rpow_pos_of_pos hnR_pos _).ne'
        field_simp [h1l_ne, hrp_ne]
      _ = (C_step ^ qlongActOrder * Real.exp C_E) * (n : ℝ) ^ (-((qlongActOrder : ℝ) * (eta0 / 400))) := by
        congr 1
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(eta0 / 400))) qlongActOrder, ← Real.rpow_mul hnR_pos.le]
        congr 2; ring
      _ ≤ (C_step ^ qlongActOrder * Real.exp C_E) * (n : ℝ) ^ (-28 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR (neg_le_neg qlongActOrder_mul_slack_ge))
          (by positivity)

/-- Future-rectangle active-collinearity exception event for `Qlong`. -/
def qlongExAct (n t i j : ℕ) (out : State) : Prop :=
  ∃ q < t + 1,
    let sq := run (sc₀ n) (decode out) q
    GoodPrefix (sc₀ n) (P n) q sq ∧
    ∃ m, (m = i ∨ m = j) ∧
      ∃ z ∈ RawNibbleTarget.grid n,
        (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) < futureActiveWeight n q sq m z

/-- Union tail bound for `qlongExAct` at horizon `t + 1`. -/
theorem qlongExAct_prob_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ i j : ℕ,
        t + 1 ≤ i → t + 1 ≤ j → i < R₀ n → j < R₀ n →
        expectationFrom (sc₀ n) (fun out => if qlongExAct n t i j out then (1 : ℝ) else 0)
            (t + 1) 0 initial ≤
          2 * (R₀ n : ℝ) * (n : ℝ) ^ 2 * (C * (n : ℝ) ^ (-28 : ℝ)) := by
  obtain ⟨C, hC_nn, hsingle⟩ := futureActiveWeight_single_tail
  refine ⟨C, hC_nn, ?_⟩
  filter_upwards [hsingle, certifiedSchedule_setup cutoff0 eta0,
    eventually_ge_atTop (1 : ℕ)] with n hsin hsetup hn1
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  intro t ht i j hti htj hiR hjR
  let G := RawNibbleTarget.grid n
  let perZ : ℕ → ℕ → Point → State → ℝ := fun q m z out =>
    if GoodPrefix (sc₀ n) (P n) q (run (sc₀ n) (decode out) q) ∧
        (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) <
          futureActiveWeight n q (run (sc₀ n) (decode out) q) m z
    then (1 : ℝ) else 0
  have hpoint : ∀ out : State,
      (if qlongExAct n t i j out then (1 : ℝ) else 0) ≤
        ∑ q ∈ Finset.range (t + 1),
          ((∑ z ∈ G, perZ q i z out) + (∑ z ∈ G, perZ q j z out)) := by
    intro out
    by_cases hex : qlongExAct n t i j out
    · rw [ite_eq_left hex]
      obtain ⟨q, hqt, hgp, m, hm_ij, z, hzG, hgt⟩ := hex
      have hterm_nn : ∀ q' ∈ Finset.range (t + 1),
          0 ≤ (∑ z' ∈ G, perZ q' i z' out) + (∑ z' ∈ G, perZ q' j z' out) :=
        fun _ _ => add_nonneg
          (Finset.sum_nonneg fun _ _ => by dsimp only [perZ]; split_ifs <;> norm_num)
          (Finset.sum_nonneg fun _ _ => by dsimp only [perZ]; split_ifs <;> norm_num)
      have hsingle_ge : (1 : ℝ) ≤ (∑ z' ∈ G, perZ q i z' out) + (∑ z' ∈ G, perZ q j z' out) := by
        have h1 : perZ q m z out = 1 := ite_eq_left ⟨hgp, hgt⟩
        have hsum_m : (1 : ℝ) ≤ ∑ z' ∈ G, perZ q m z' out :=
          h1.symm.le.trans (Finset.single_le_sum (f := fun z' => perZ q m z' out)
            (fun _ _ => by dsimp only [perZ]; split_ifs <;> norm_num) hzG)
        rcases hm_ij with rfl | rfl
        · exact le_add_of_le_of_nonneg hsum_m
            (Finset.sum_nonneg fun _ _ => by dsimp only [perZ]; split_ifs <;> norm_num)
        · exact le_add_of_nonneg_of_le
            (Finset.sum_nonneg fun _ _ => by dsimp only [perZ]; split_ifs <;> norm_num) hsum_m
      exact hsingle_ge.trans (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr hqt))
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun _ _ => add_nonneg
        (Finset.sum_nonneg fun _ _ => by dsimp only [perZ]; split_ifs <;> norm_num)
        (Finset.sum_nonneg fun _ _ => by dsimp only [perZ]; split_ifs <;> norm_num)
  have hle_exp : expectationFrom (sc₀ n) (fun out => if qlongExAct n t i j out then (1 : ℝ) else 0)
      (t + 1) 0 initial ≤
      ∑ q ∈ Finset.range (t + 1),
        ((∑ z ∈ G, expectationFrom (sc₀ n) (perZ q i z) (t + 1) 0 initial) +
         (∑ z ∈ G, expectationFrom (sc₀ n) (perZ q j z) (t + 1) 0 initial)) := by
    have h1 := expectationFrom_le_of_le (sc₀ n) _ _ (t + 1) 0 initial
      (fun r _ _ => hinc r) (fun r _ _ v => hshort r v) (fun _ => zero_le_one) hpoint
    rw [expectationFrom_sum] at h1
    refine h1.trans_eq (Finset.sum_congr rfl fun q _ => ?_)
    rw [SubPoissonMomentClosures.expectationFrom_add, expectationFrom_sum, expectationFrom_sum]
  have hper_z : ∀ q ∈ Finset.range (t + 1), ∀ m : ℕ, t + 1 ≤ m → m < R₀ n →
      ∀ z ∈ G, expectationFrom (sc₀ n) (perZ q m z) (t + 1) 0 initial ≤ C * (n : ℝ) ^ (-28 : ℝ) := by
    intro q hq m htm hmR z hzG
    have hqt : q < t + 1 := Finset.mem_range.mp hq
    have hlift := expectationFrom_run_decode_eq (sc₀ n)
      (fun s => if GoodPrefix (sc₀ n) (P n) q s ∧
          (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) < futureActiveWeight n q s m z
        then (1 : ℝ) else 0) hinc hshort (Nat.le_of_lt hqt)
    rw [show expectationFrom (sc₀ n) (perZ q m z) (t + 1) 0 initial = _ from rfl, hlift]
    exact hsin q (by omega) m (by omega) hmR z hzG
  have hG_card : (G.card : ℝ) = (n : ℝ) ^ 2 := by
    have : G.card = n ^ 2 := by simp [G, RawNibbleTarget.grid, sq]
    exact_mod_cast this
  have hsum_q : ∀ q ∈ Finset.range (t + 1),
      (∑ z ∈ G, expectationFrom (sc₀ n) (perZ q i z) (t + 1) 0 initial) +
      (∑ z ∈ G, expectationFrom (sc₀ n) (perZ q j z) (t + 1) 0 initial) ≤
      2 * (n : ℝ) ^ 2 * (C * (n : ℝ) ^ (-28 : ℝ)) := by
    intro q hq
    have hi_le : (∑ z ∈ G, expectationFrom (sc₀ n) (perZ q i z) (t + 1) 0 initial) ≤
        (n : ℝ) ^ 2 * (C * (n : ℝ) ^ (-28 : ℝ)) :=
      (Finset.sum_le_sum fun z hz => hper_z q hq i hti hiR z hz).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hG_card])
    have hj_le : (∑ z ∈ G, expectationFrom (sc₀ n) (perZ q j z) (t + 1) 0 initial) ≤
        (n : ℝ) ^ 2 * (C * (n : ℝ) ^ (-28 : ℝ)) :=
      (Finset.sum_le_sum fun z hz => hper_z q hq j htj hjR z hz).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hG_card])
    linarith only [hi_le, hj_le]
  calc
    _ ≤ ∑ _q ∈ Finset.range (t + 1), (2 * (n : ℝ) ^ 2 * (C * (n : ℝ) ^ (-28 : ℝ))) :=
      hle_exp.trans (Finset.sum_le_sum hsum_q)
    _ = ((t + 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ 2 * (C * (n : ℝ) ^ (-28 : ℝ))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (R₀ n : ℝ) * (2 * (n : ℝ) ^ 2 * (C * (n : ℝ) ^ (-28 : ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show t + 1 ≤ R₀ n by omega))
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
          (mul_nonneg hC_nn (Real.rpow_nonneg hn_pos.le _)))
    _ = 2 * (R₀ n : ℝ) * (n : ℝ) ^ 2 * (C * (n : ℝ) ^ (-28 : ℝ)) := by ring

end FutureShortLineAndActiveExceptions

end NibbleQlongExceptions
