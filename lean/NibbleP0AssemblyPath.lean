import NibbleP0PathSupport
import NibbleP0Exceptions
import NibbleP0BitExposure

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

open NibbleP0BitExposure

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

/-- Convert the per-step public P0 gap to the round / position convention
    used by the stopped Freedman theorem and the variation bridge. -/
theorem p0_gap_by_round :
    ∀ᶠ n : ℕ in atTop, ∀ t, t + 1 < R₀ n →
      ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k)
        (r : ℕ) (st : ExposureState (sc₀ n)) (j : ℕ), j < k →
        p0Active n t order hk (k*r+j) st = true →
          |BernoulliDoobExposure.gap (roundProbs (sc₀ n) r st.state) (revealed order (k*r+j))
            st.bits (coordinate order hk (k*r+j)) (p0Score n t r st.state)| ≤ M_P0 n := by
  filter_upwards [p0_active_gap_le] with n hg t ht k order hk r st j hj ha
  have h := hg t ht k order hk (k*r+j) st ha
  rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.add_zero] at h
  exact h

/-- All four exceptions are charged once per target, with no vertex union.
    Only rounds strictly before the target use the good-prefix hypotheses. -/
theorem p0_stopped_with_exceptions :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, t + 1 < R₀ n →
      stoppedFailureMass (sc₀ n) (P n) (p0Count n) t ≤ 2 * (n : ℝ) ^ (-25 : ℝ) +
        expectationFrom (sc₀ n) (fun s => if p0Exceptions n t s then (1 : ℝ) else 0)
          (t + 1) 0 initial := by
  filter_upwards [p0_freedman_tail_le, eventually_ge_atTop (3 : ℕ),
    certifiedSchedule_setup cutoff0 eta0, p0_gap_by_round, p0Observable_certified_step_drift_le,
    accumulated_p0_drift_le_quarter, eventually_boundary_P0_le_quarter_err_mu]
    with n htail_n hn3 hsetup hgap_n hdrift_n hacc_n hb_n
  obtain ⟨_, hgrid_eq, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hk_pos : 0 < (sc₀ n).grid.card := by
    have hne : (sc₀ n).grid.Nonempty := by
      have h0 : (0, 0) ∈ (sc₀ n).grid := by
        rw [hgrid_eq]; simp [RawNibbleTarget.grid, Finset.mem_product]; omega
      exact ⟨(0, 0), h0⟩
    exact Finset.card_pos.mpr hne
  let order : Fin (sc₀ n).grid.card ≃ (sc₀ n).grid := (Finset.equivFin (sc₀ n).grid).symm

  let k := (sc₀ n).grid.card
  intro t ht hq
  let plan := certifiedPlan cutoff0 eta0 n
  let act := p0Active n t order hk_pos
  let sc_fn := p0Score n t
  let obs : ℕ → State → ℝ := fun r s => p0Observable plan r (t+1) s
  let μ : ℝ := (((sc₀ n).rectangle (t+1)).card : ℝ) / (n : ℝ)
  have hμ : 0 ≤ μ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let cap : ℝ := 2 * μ
  have hgap := hgap_n t hq k order hk_pos
  have hpath : ∀ out, bitReachable (sc₀ n) order hk_pos act sc_fn (k * (t + 1)) 0
      (initialExposure (sc₀ n)) out →
      GoodPrefix (sc₀ n) (P n) t out.state →
      ¬ p0Count n (t + 1) out.state →
      ¬ p0Exceptions n t out.state →
      boundary_P0 n ≤ |out.value| ∧ out.variation ≤ V_P0 n := by
    intro out hreach_bit hgp_out hfail hnot
    obtain ⟨bits, expSt, hexp0, hexpR, hnext, _, hreplay, hreach_st⟩ :=
      bitReachable_multi_round (sc₀ n) order hk_pos act sc_fn hinc hshort (t + 1) out hreach_bit
    have hgp_all : ∀ q ≤ t, GoodPrefix (sc₀ n) (P n) q (expSt q).state := by
      intro q hq r hr
      have h1 := hgp_out r (lt_of_lt_of_le hr hq)
      have hdec_q : run (sc₀ n) (decode (expSt q).state) (r + 1) =
          run (sc₀ n) (decode out.state) (r + 1) := by
        rw [hreplay q (Nat.le_succ_of_le hq), replay_eq (sc₀ n) (decode out.state) (by omega)]
      rwa [hdec_q]
    have hP0_all : ∀ q ≤ t, (q = 0 ∧ (expSt q).state = initial) ∨ P n q (expSt q).state := by
      intro q hq
      cases q with
      | zero => left; exact ⟨rfl, by rw [hexp0]; rfl⟩
      | succ q' =>
        right
        have h1 := hgp_out q' (by omega)
        rwa [← hreplay (q' + 1) (by omega)] at h1
    have hobs0 : obs 0 (expSt 0).state = μ := by
      rw [hexp0]; exact p0Observable_certified_initial n (t+1)
    have hobs0_cap : obs 0 (expSt 0).state ≤ cap := by
      rw [hobs0]; exact le_mul_of_one_le_left hμ (by norm_num : (1:ℝ) ≤ 2)
    have hfg_all : ∀ r ≤ t, qlongFutureGood n r (t+1) (t+1) (expSt r).state := by
      intro r hr
      have hgp := hgp_all r hr
      rw [hreplay r (by omega)] at hgp ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro m hm pq hpq hl
        exact le_of_not_gt fun hgt => hnot (Or.inl ⟨r, by omega, hgp, m, hm, pq, hpq, hl, hgt⟩)
      · intro m hm pq hpq hne hle
        exact le_of_not_gt fun hgt => hnot (Or.inr (Or.inl ⟨r, by omega, hgp, m, hm, pq, hpq, hne, hle, hgt⟩))
      · intro m hm z hz
        exact le_of_not_gt fun hgt => hnot (Or.inr (Or.inr (Or.inl ⟨r, by omega, hgp, m, hm, z, hz, hgt⟩)))
    have hgen : ∀ q ≤ t + 1, (expSt q).state =
        run (sc₀ n) (fun r w => liftBits (sc₀ n).grid (bits r) w) q := by
      intro q
      induction q with
      | zero => intro _; rw [hexp0]; rfl
      | succ q ih =>
        intro hq
        rw [hnext q (by omega), roundExposurePath_state, ih (by omega)]
        rfl
    have hdecoded : ∀ r ≤ t, ∀ u : (sc₀ n).grid,
        u.val ∈ candidates (sc₀ n) r (expSt r).state → decode out.state r u.val = bits r u := by
      intro r hr u hu
      apply Bool.eq_iff_iff.mpr
      rw [← hexpR, hgen (t + 1) le_rfl, ← drawn_iff_decode (sc₀ n)
        (fun r w => liftBits (sc₀ n).grid (bits r) w) (by omega) u.val, ← hgen r (by omega)]
      simp [drawn, hu, liftBits_at]
    have hscore (r : ℕ) (hr : r ≤ t) (weight : (sc₀ n).grid → ℝ)
        (hzero : ∀ u : (sc₀ n).grid, u.val ∉ candidates (sc₀ n) r (expSt r).state → weight u = 0) :
        WeightedBernoulliChernoff.score weight (fun u => decode out.state r u.val) =
          WeightedBernoulliChernoff.score weight (bits r) := by
      unfold WeightedBernoulliChernoff.score
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u.val ∈ candidates (sc₀ n) r (expSt r).state
      · dsimp only; rw [hdecoded r hr u hu]
      · simp [hzero u hu]
    have he3 : ∀ r ≤ t,
        ∀ z ∈ candidates (sc₀ n) r (expSt r).state,
          WeightedBernoulliChernoff.score
            (event3Weight (sc₀ n) r (expSt r).state z ((sc₀ n).rectangle (t+1))) (bits r) ≤ event3Thresh n := by
      intro r hr z hz
      rw [← hscore r hr _ (fun u hu => by simp [event3Weight, hu])]
      obtain ⟨_, hz_rect, ho⟩ := (mem_candidates_iff _ _ _ _).mp hz
      have hz_act := rectangle_subset_activeVertices n r hz_rect
      have hgp := hgp_all r hr
      have hP := hP0_all r hr
      have hfg := hfg_all r hr
      rw [hreplay r (by omega)] at hgp hP ho hfg ⊢
      exact le_of_not_gt fun hgt => hnot (Or.inr (Or.inr (Or.inr
        ⟨r, hr, hgp, hP, hfg, t+1, Or.inl rfl, z, hz_act, ho, hgt⟩)))
    obtain ⟨S, hS_pos, hS_le, hbefore_le, hS_exceed⟩ :=
      p0_find_stop t (fun r => obs r (expSt r).state) cap hobs0_cap
    have hroundGood_lt : ∀ r < S, p0RoundGood n t r (expSt r).state := by
      intro r hr
      have hrt : r ≤ t := by omega
      refine ⟨hrt, hreach_st r (by omega), hgp_all r hrt, hP0_all r hrt, hfg_all r hrt, ?_⟩
      intro q hqr
      rw [hreplay r (by omega), replay_eq (sc₀ n) (decode out.state) hqr, ← hreplay q (by omega)]
      exact hbefore_le q (lt_of_le_of_lt hqr hr)
    have hact_lt : ∀ r < S, ∀ jstep < k,
        act (k * r + jstep) (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep) = true := by
      intro r hr jstep hj
      have hdiv : (k * r + jstep) / k = r := by
        rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
      have hpath_st := p0_path_state_before (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep hj
      have hpath_b := p0_path_bits_agree (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep hj
      dsimp only [act]
      rw [p0Active, hdiv, hpath_st, decide_eq_true_eq]
      refine ⟨hroundGood_lt r hr, ?_⟩
      intro hz
      set z := coordinate order hk_pos (k * r + jstep)
      have hw_nn := event3Weight_nonneg (sc₀ n) r (expSt r).state z.val ((sc₀ n).rectangle (t+1))
        (hshort r) (reachable_longSurvival_nonneg (sc₀ n) r 0 initial _ (hreach_st r (by omega)) (fun _ => zero_le_one))
      refine le_trans ?_ (he3 r (by omega) z.val hz)
      unfold WeightedBernoulliChernoff.score
      calc
        _ = ∑ u ∈ revealed order (k * r + jstep),
              event3Weight (sc₀ n) r (expSt r).state z.val ((sc₀ n).rectangle (t+1)) u * PrefixBernoulli.bit (bits r u) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [hpath_b u hu]
            cases bits r u <;> simp [PrefixBernoulli.bit]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
          mul_nonneg (hw_nn u) (by cases bits r u <;> simp [PrefixBernoulli.bit])
    have hact_ge : ∀ r, S ≤ r → r < t + 1 → ∀ jstep < k,
        act (k * r + jstep) (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep) = false := by
      intro r hrS hrt jstep hjk
      have hdiv : (k * r + jstep) / k = r := by
        rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hjk, Nat.add_zero]
      have hpath_st := p0_path_state_before (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep hjk
      change p0Active n t order hk_pos (k * r + jstep)
        (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep) = false
      rw [p0Active, hdiv, hpath_st, decide_eq_false_iff_not]
      intro hgood_r
      have hS_lt : S ≤ t ∧ cap < obs S (expSt S).state := by
        rcases hS_exceed with hEq | hLt
        · omega
        · exact hLt
      have hle : obs S (run (sc₀ n) (decode (expSt r).state) S) ≤ cap :=
        hgood_r.1.2.2.2.2.2 S hrS
      have hrun_S : run (sc₀ n) (decode (expSt r).state) S = (expSt S).state := by
        rw [hreplay r (by omega), replay_eq (sc₀ n) (decode out.state) hrS,
          ← hreplay S (by omega)]
      rw [hrun_S] at hle
      exact (not_lt_of_ge hle) hS_lt.2
    have hfreeze : ∀ q, S ≤ q → q ≤ t + 1 →
        (expSt q).value = (expSt S).value ∧ (expSt q).variation = (expSt S).variation := by
      intro q hSq
      induction q with
      | zero => intro _; omega
      | succ q ih =>
        intro hq
        by_cases hEq : S = q + 1
        · rw [hEq]; exact ⟨rfl, rfl⟩
        · obtain ⟨hvq, hvarq⟩ := ih (by omega) (by omega)
          have hfr := roundExposurePath_frozen (sc₀ n) order hk_pos act sc_fn q (expSt q) (bits q)
            (hact_ge q (by omega) (by omega))
          rw [hnext q (by omega)]
          exact ⟨hfr.1.trans hvq, hfr.2.trans hvarq⟩
    have hout_val : out.value = (expSt S).value := by rw [← hexpR]; exact (hfreeze (t + 1) hS_le le_rfl).1
    have hout_var : out.variation = (expSt S).variation := by rw [← hexpR]; exact (hfreeze (t + 1) hS_le le_rfl).2
    have htel := p0_value_telescope (sc₀ n) order hk_pos act obs sc_fn
      (fun _ _ _ => rfl) S expSt bits hexp0 (fun r hr => hnext r (hr.trans_le hS_le))
      hact_lt μ hobs0 (fun r => p0DriftRate n r * (2 * μ)) (fun r hr => by
        have hrt : r ≤ t := by omega
        have hd := hdrift_n (t+1) hq.le r (hr.trans_le hS_le) (expSt r).state
          (hreach_st r (by omega)) (hgp_all r hrt) (hP0_all r hrt)
        exact hd.trans (mul_le_mul_of_nonneg_left (hbefore_le r hr) (p0DriftRate_nonneg n r)))
    have hdev : errOf n * μ ≤ |obs S (expSt S).state - μ| := by
      rcases hS_exceed with hEq | ⟨_, hgt⟩
      · rw [hEq, hexpR]
        exact p0_terminal_deviation n (t+1) out.state hfail
      · have he := mul_le_of_le_one_left hμ (errOf_le_one hn1)
        refine he.trans (le_trans ?_ (le_abs_self _))
        change 2 * μ < obs S (expSt S).state at hgt
        linarith only [hgt]
    have hval_ge : boundary_P0 n ≤ |out.value| := by
      rw [hout_val]
      exact p0_abs_value_of_deviation (hb_n (t+1) hq) (boundary_P0_pos hn1)
        hdev (htel.trans (hacc_n S μ hμ))
    have hvar_le : out.variation ≤ V_P0 n := by
      rw [hout_var]
      refine p0_prefix_variation_le hn1 S (fun r => (expSt r).variation)
        (by rw [hexp0]; rfl) ?_
      intro r hr
      rw [hnext r (hr.trans_le hS_le)]
      exact p0_round_variation_increment_le hn1 order hk_pos act sc_fn r (expSt r)
        (bits r) (hinc r) (hshort r) (hreach_st r (by omega)) (hgp_all r (by omega)) (hgap r)
    exact ⟨hval_ge, hvar_le⟩
  have hbase := stoppedFailureMass_le_of_active_gap (sc₀ n) order hk_pos act sc_fn
    (P n) (p0Count n) (p0Exceptions n t) hinc hshort t
    (M_P0 n) (V_P0 n) (boundary_P0 n) (M_P0_pos hn1) (V_P0_pos hn1) (boundary_P0_pos hn1)
    hgap hpath
  exact hbase.trans (add_le_add htail_n le_rfl)

end NibbleP0Assembly
