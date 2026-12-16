import NibbleDlongAssemblySupport
import NibbleDlongVariation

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
open NibbleDlongVariation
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
attribute [local irreducible] dlongCapConst CV_dlong dlongVarPerRoundConst
private lemma roundExposurePath_state_before (sc : Schedule) {k : ℕ}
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

private lemma roundExposurePath_bits_agree (sc : Schedule) {k : ℕ}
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



theorem dlong_stopped_with_exceptions :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, t + 1 < R₀ n → ∀ v ∈ activeVertices n (t + 1),
      stoppedFailureMass (sc₀ n) (P n) (dlongTest n v) t ≤ 2 * (n : ℝ) ^ (-25 : ℝ) +
        expectationFrom (sc₀ n) (fun s => if dlongExceptions n t (t + 1) s then 1 else 0)
          (t + 1) 0 initial := by
  obtain ⟨D, hD, hdrift⟩ := dlongObservable_step_drift_le dlongCapConst dlongCapConst_pos.le
  filter_upwards [dlong_freedman_tail_le CM_dlong CV_dlong CM_dlong_pos CV_dlong_pos,
    eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0, dlong_active_gap_le,
    dlong_round_variation_increment_le, hdrift, accumulated_dlong_drift_le_quarter D hD]
    with n htail_n hn3 hsetup hgap_n hvar_n hdrift_n hacc_n
  obtain ⟨_, hgrid_eq, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog_nn := Real.log_nonneg hnR
  have hlog_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hM_pos : 0 < M_dlong CM_dlong n :=
    mul_pos (mul_pos CM_dlong_pos (pow_pos hlog_pos _)) (Real.rpow_pos_of_pos hn_pos _)
  have hV_pos : 0 < V_dlong CV_dlong n :=
    mul_pos (mul_pos CV_dlong_pos (pow_pos hlog_pos _)) (Real.rpow_pos_of_pos hn_pos _)
  have hb_pos : 0 < boundary_dlong n :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _)
  have hb_le : boundary_dlong n ≤ 1 / 4 := by
    unfold boundary_dlong
    exact mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
  have hk_pos : 0 < (sc₀ n).grid.card := by
    have hne : (sc₀ n).grid.Nonempty := by
      have h0 : (0, 0) ∈ (sc₀ n).grid := by
        rw [hgrid_eq]; simp [RawNibbleTarget.grid, Finset.mem_product]; omega
      exact ⟨(0, 0), h0⟩
    exact Finset.card_pos.mpr hne
  let order : Fin (sc₀ n).grid.card ≃ (sc₀ n).grid := (Finset.equivFin (sc₀ n).grid).symm

  let k := (sc₀ n).grid.card
  intro t ht hmR v hvA
  have hv := activeVertices_subset_grid n (t + 1) hvA
  let plan := certifiedPlan cutoff0 eta0 n
  let act := dlongActive n t (t + 1) v order hk_pos
  let sc_fn := dlongScore n (t + 1) v
  let obs : ℕ → State → ℝ := fun r s => dlongObservable n (t + 1) r s v
  let tar := fun r => dlongTarget n (t + 1) r v
  let cap := dlongCapConst * (1 + Real.log (n : ℝ))
  have hpath : ∀ out, bitReachable (sc₀ n) order hk_pos act sc_fn (k * (t + 1)) 0
      (initialExposure (sc₀ n)) out →
      GoodPrefix (sc₀ n) (P n) t out.state →
      ¬ dlongTest n v (t + 1) out.state →
      ¬ dlongExceptions n t (t + 1) out.state →
      boundary_dlong n ≤ |out.value| ∧ out.variation ≤ V_dlong CV_dlong n := by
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

    have hvout : v ∉ out.state.raw := by
      intro h
      apply hfail
      unfold dlongTest
      rw [longNeighborhoodWeight_eq_zero_of_center_raw n _ _ v h]
      exact add_nonneg (dlongTarget_nonneg _ _ _ _) (Real.rpow_nonneg hn_pos.le _)
    have hvraw (r : ℕ) (hr : r ≤ t + 1) : v ∉ (expSt r).state.raw := by
      rw [hreplay r hr]
      exact fun h => hvout (run_decode_raw_subset _ _ _ h)
    have hobs0 : obs 0 (expSt 0).state = 0 := by rw [hexp0]; exact dlongObservable_initial _ _ _
    have hobs0_cap : obs 0 (expSt 0).state ≤ cap := by
      rw [hobs0]; exact mul_nonneg dlongCapConst_pos.le hlog_pos.le
    have hfg_all : ∀ r ≤ t, qlongFutureGood n r (t + 1) (t + 1) (expSt r).state := by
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
    have he2 : ∀ r ≤ t, ∀ w ∈ activeVertices n r, OpenFlipWitness.IsOpen ((expSt r).state.raw : Set Point) w →
        WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r (expSt r).state w) (bits r) ≤ event2Thresh n r := by
      intro r hr w hw ho
      rw [← hscore r hr _ (fun u hu => by simp [event2Weight, hu])]
      have hgp := hgp_all r hr
      have hP := hP0_all r hr
      rw [hreplay r (by omega)] at hgp hP ho ⊢
      exact le_of_not_gt fun hgt => hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, hgp, hP, w, hw, ho, hgt⟩))))
    have he3 : ∀ r ≤ t, WeightedBernoulliChernoff.score
        (dlongEvent3LongWeight n r (t + 1) (expSt r).state v) (bits r) ≤ dlongEvent3Thresh n := by
      intro r hr
      rw [← hscore r hr _ (fun u hu => by simp [dlongEvent3LongWeight, hu])]
      have hgp := hgp_all r hr
      have hp := hP0_all r hr
      have hf := hfg_all r hr
      rw [hreplay r (by omega)] at hgp hp hf ⊢
      exact le_of_not_gt fun h => hnot (.inr (.inr (.inr (.inr (.inl
        ⟨r, hr, hgp, hp, hf, v, activeVertices_anti (by omega) hvA, h⟩)))))
    let exceed : ℕ → Prop := fun r => cap < obs r (expSt r).state
    let S : ℕ := if h : ∃ r ≤ t, exceed r then Nat.find h else t + 1
    have hS_le : S ≤ t + 1 := by
      dsimp only [S]
      split_ifs with h
      · exact Nat.le_succ_of_le (Nat.find_spec h).1
      · exact le_rfl
    have hS_pos : 1 ≤ S := by
      dsimp only [S]
      split_ifs with h
      · by_contra h0
        have heq0 : Nat.find h = 0 := by omega
        have hex0 : exceed 0 := by rw [← heq0]; exact (Nat.find_spec h).2
        linarith [hex0, hobs0_cap]
      · omega
    have hbefore_le : ∀ r < S, obs r (expSt r).state ≤ cap := by
      intro r hr
      dsimp only [S] at hr
      split_ifs at hr with h
      · have hfind_le : Nat.find h ≤ t := (Nat.find_spec h).1
        by_contra hgt
        push Not at hgt
        exact Nat.find_min h hr ⟨by omega, hgt⟩
      · push Not at h
        exact not_lt.mp (h r (by omega))
    have hS_exceed : S = t + 1 ∨ (S ≤ t ∧ cap < obs S (expSt S).state) := by
      dsimp only [S]
      split_ifs with h
      · exact Or.inr (Nat.find_spec h)
      · exact Or.inl rfl

    have hroundGood_lt : ∀ r < S, dlongRoundGood n t (t + 1) v r (expSt r).state := by
      intro r hr
      have hrt : r ≤ t := by omega
      refine ⟨hrt, hreach_st r (by omega), hgp_all r hrt, hP0_all r hrt, hfg_all r hrt,
        activeVertices_anti (by omega) hvA, hvraw r (by omega), hbefore_le r hr, ?_⟩
      intro q hqr
      rw [hreplay r (by omega), replay_eq (sc₀ n) (decode out.state) hqr.le, ← hreplay q (by omega)]
      exact hbefore_le q (hqr.trans hr)
    have hact_lt : ∀ r < S, ∀ jstep < k,
        act (k * r + jstep) (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep) = true := by
      intro r hr jstep hj
      have hdiv : (k * r + jstep) / k = r := by
        rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
      have hpath_st := roundExposurePath_state_before (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep hj
      have hpath_b := roundExposurePath_bits_agree (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep hj
      dsimp only [act]
      refine active_of_no_exception (r := r) order hk_pos _ hdiv
        (hpath_st.trans (hreplay r (by omega))) ?_ (hshort r) hnot ?_
      · rw [hpath_st]; exact hroundGood_lt r hr
      · intro u hu hc
        rw [hpath_st] at hc
        exact (hpath_b u hu).trans (hdecoded r (by omega) u hc).symm
    have hact_ge : ∀ r, S ≤ r → r < t + 1 → ∀ jstep < k,
        act (k * r + jstep) (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep) = false := by
      intro r hrS hrt jstep hjk
      have hdiv : (k * r + jstep) / k = r := by
        rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hjk, Nat.add_zero]
      have hpath_st := roundExposurePath_state_before (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep hjk
      change dlongActive n t (t + 1) v order hk_pos (k * r + jstep)
        (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep) = false
      rw [dlongActive, hdiv, hpath_st, decide_eq_false_iff_not]
      intro hgood_r
      have hS_lt : S ≤ t ∧ cap < obs S (expSt S).state := by
        rcases hS_exceed with hEq | hLt
        · omega
        · exact hLt
      have hle : obs S (run (sc₀ n) (decode (expSt r).state) S) ≤ cap := by
        rcases hrS.eq_or_lt with heq | hlt
        · subst r
          rw [reachable_replay (sc₀ n) S _ (hreach_st S (by omega))]
          exact hgood_r.1.2.2.2.2.2.2.2.1
        · exact hgood_r.1.2.2.2.2.2.2.2.2 S hlt
      have hrun_S : run (sc₀ n) (decode (expSt r).state) S = (expSt S).state := by
        rw [hreplay r (by omega), replay_eq (sc₀ n) (decode out.state) hrS,
          ← hreplay S (by omega)]
      rw [hrun_S] at hle
      linarith [hS_lt.2]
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

    let drift : ℕ → ℝ := fun r =>
      expect (roundProbs (sc₀ n) r (expSt r).state) (sc_fn r (expSt r).state) - obs r (expSt r).state -
        (tar (r + 1) - tar r)
    have hacc := hacc_n S drift (fun r hr => hdrift_n r (t + 1) (by omega) hmR (expSt r).state
      (hreach_st r (by omega)) (hgp_all r (by omega)) v (activeVertices_anti (by omega) hvA)
      (hvraw r (by omega)) (hbefore_le r hr))
    have htel : ∀ q ≤ S, obs q (expSt q).state - tar q =
        (expSt q).value + ∑ r ∈ Finset.range q, drift r := by
      intro q
      induction q with
      | zero =>
        intro _
        rw [hobs0, hexp0]
        simp [tar, dlongTarget_initial, initialExposure]
      | succ r ih =>
        intro h
        have hr : r < S := h
        have hv := roundExposurePath_value (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r)
          (hact_lt r hr)
        have hst_next : (expSt (r + 1)).state = transition (sc₀ n) r (expSt r).state (bits r) := by
          rw [hnext r (by omega), roundExposurePath_state]
        have hval_next : (expSt (r + 1)).value = (expSt r).value +
            (sc_fn r (expSt r).state (bits r) -
              ∑ y : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r (expSt r).state y * sc_fn r (expSt r).state y) := by
          rw [hnext r (by omega)]; exact hv
        have hexp_eq : (∑ y : (sc₀ n).grid → Bool,
              roundLaw (sc₀ n) r (expSt r).state y * sc_fn r (expSt r).state y) =
            expect (roundProbs (sc₀ n) r (expSt r).state) (sc_fn r (expSt r).state) := by
          unfold expect; simp_rw [roundLaw_eq_law]
        have hobs_next : obs (r + 1) (expSt (r + 1)).state = sc_fn r (expSt r).state (bits r) := by
          rw [hst_next]; rfl
        rw [Finset.sum_range_succ, hval_next, hexp_eq, hobs_next]
        dsimp only [drift]
        linarith only [ih hr.le]
    have hdev : 4 * boundary_dlong n ≤ obs S (expSt S).state - tar S := by
      rcases hS_exceed with hEq | ⟨_, hgt⟩
      · rw [hEq, hexpR]
        unfold dlongTest at hfail
        dsimp only [obs, tar]
        rw [dlongObservable_terminal _ _ _ _ hvout]
        unfold boundary_dlong
        linarith only [lt_of_not_ge hfail]
      · have hc : tar S + 1 ≤ cap := target_cap hn1 _ _ _
        linarith only [hc, hgt, hb_le]
    have hval_ge : boundary_dlong n ≤ |out.value| := by
      rw [hout_val]
      refine le_trans ?_ (le_abs_self _)
      change _ ≤ boundary_dlong n at hacc
      linarith only [hacc, htel S le_rfl, hdev, hb_pos]
    have hvar_le : out.variation ≤ V_dlong CV_dlong n := by
      rw [hout_var]
      let coef := dlongVarPerRoundConst * (1 + Real.log (n : ℝ)) ^ 5 * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0))
      have htel_v : ∀ m ≤ S, (expSt m).variation ≤
          ∑ r ∈ Finset.range m, (coef * plan.increment r) := by
        intro m
        induction m with
        | zero => intro _; rw [hexp0]; simp [initialExposure]
        | succ m ih =>
          intro hmS
          have hm_lt : m < S := by omega
          have hv := hvar_n t ht (t + 1) le_rfl hmR v hv k order hk_pos
            m (expSt m) (bits m) (hroundGood_lt m hm_lt) (hact_lt m hm_lt) (he2 m (by omega)) (he3 m (by omega))
          rw [← hnext m (by omega)] at hv
          rw [Finset.sum_range_succ]
          have hi := ih hm_lt.le
          change _ ≤ (coef * plan.increment m) at hv
          linarith
      refine (htel_v S le_rfl).trans ?_
      rw [← Finset.mul_sum]
      have hB0_le : ∑ r ∈ Finset.range S, plan.increment r ≤ B0 := by
        simpa only [plan, NibbleMedLineGamma.certifiedPlan_increment_eq] using
          certifiedSchedule_prefix_increment_le_B0 n S hn1
      have hp := Real.rpow_nonneg hn_pos.le (-((49 : ℝ) / 400 * eta0))
      have hL := pow_nonneg hlog_pos.le 5
      refine (mul_le_mul_of_nonneg_left hB0_le (mul_nonneg (mul_nonneg dlongVarPerRoundConst_pos.le hL) hp)).trans ?_
      unfold V_dlong V_qlong CV_dlong
      linarith only [mul_nonneg hL hp]
    exact ⟨hval_ge, hvar_le⟩
  have hbase := stoppedFailureMass_le_of_active_gap (sc₀ n) order hk_pos act sc_fn
    (P n) (dlongTest n v) (dlongExceptions n t (t + 1)) hinc hshort t
    (M_dlong CM_dlong n) (V_dlong CV_dlong n) (boundary_dlong n) hM_pos hV_pos hb_pos
    (hgap_n t ht (t + 1) le_rfl hmR v hv k order hk_pos) hpath

  exact hbase.trans (add_le_add htail_n le_rfl)

end NibbleDlongAssembly
