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

namespace NibbleQlongAssembly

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


private def qlongTest (n : ℕ) (v : Point) (i j h₂ q : ℕ) (s : State) : Prop :=
  |longPairObservable n q v i j h₂ q s -
    discreteLongPairWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) v i j| ≤
      (n : ℝ) ^ (-(eta0 / 18))

private def qlongExceptions (n t i j : ℕ) (s : State) : Prop :=
  qlongExG2 n t i j s ∨ qlongExLine n t i j s ∨ qlongExAct n t i j s ∨
    qlongEx2 n t s ∨ qlongEx3 n t i j s

private theorem single_stoppedFailureMass_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ v ∈ RawNibbleTarget.grid n,
        ∀ i j h₂ : ℕ, t + 1 ≤ i → t + 1 ≤ j → t + 1 ≤ h₂ →
          i < R₀ n → j < R₀ n → h₂ < R₀ n →
          stoppedFailureMass (sc₀ n) (P n) (qlongTest n v i j h₂) t ≤ C * (n : ℝ) ^ (-20 : ℝ) := by
  obtain ⟨C₂, hC₂, hexG2⟩ := qlongExG2_prob_le
  obtain ⟨Cₗ, hCₗ, hexLine⟩ := qlongExLine_prob_le
  obtain ⟨Cₐ, hCₐ, hexAct⟩ := qlongExAct_prob_le
  let C := 2 + 2 * C₂ + 2 * Cₗ + 2 * Cₐ + 3
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  have hround := eventually_round_sum_power_tendsto_zero (C := 1) (A := 1)
    zero_le_one (by norm_num [eta0])
  filter_upwards [hround.eventually_le_const zero_lt_one,
    qlong_freedman_tail_le CM_qlong CV_qlong CM_qlong_pos CV_qlong_pos,
    eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    qlong_active_gap_le, qlong_round_variation_increment_le, longPairObservable_step_drift_le,
    accumulated_longPair_drift_le_quarter, hexG2, hexLine, hexAct, qlongEx2_prob_le,
    qlongEx3_prob_le] with n hround_n htail_n hn3 hsetup hgap_n hvar_n hdrift_n
      hacc_n hexG2_n hexLine_n hexAct_n hex2_n hex3_n
  obtain ⟨_, hgrid_eq, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog_nn := Real.log_nonneg hnR
  have hlog_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hR_le : (R₀ n : ℝ) ≤ n := by
    rw [one_mul, Real.rpow_neg hn_pos.le, Real.rpow_one, ← div_eq_mul_inv] at hround_n
    simpa only [one_mul] using (div_le_iff₀ hn_pos).mp hround_n
  have hM_pos : 0 < M_qlong CM_qlong n :=
    mul_pos (mul_pos CM_qlong_pos (pow_pos hlog_pos _)) (Real.rpow_pos_of_pos hn_pos _)
  have hV_pos : 0 < V_qlong CV_qlong n :=
    mul_pos (mul_pos CV_qlong_pos (pow_pos hlog_pos _)) (Real.rpow_pos_of_pos hn_pos _)
  have hb_pos : 0 < boundary_qlong n :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _)
  have hb_le : boundary_qlong n ≤ 1 / 4 := by
    unfold boundary_qlong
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
  intro t ht v hv i j h₂ hti htj hth₂ hiR hjR hh₂R
  let plan := certifiedPlan cutoff0 eta0 n
  let act := qlongActive n t v i j h₂ order hk_pos
  let sc_fn := qlongScore n t v i j h₂
  let obs : ℕ → State → ℝ := longPairObservable n (t + 1) v i j h₂
  let cap : ℝ := 34 * (1 + Real.log (n : ℝ))
  have hpath : ∀ out, bitReachable (sc₀ n) order hk_pos act sc_fn (k * (t + 1)) 0
      (initialExposure (sc₀ n)) out →
      GoodPrefix (sc₀ n) (P n) t out.state →
      ¬ qlongTest n v i j h₂ (t + 1) out.state →
      ¬ qlongExceptions n t i j out.state →
      boundary_qlong n ≤ |out.value| ∧ out.variation ≤ V_qlong CV_qlong n := by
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

    have hobs0_le : obs 0 (expSt 0).state ≤ 16 * (1 + Real.log (n : ℝ)) := by
      rw [hexp0]
      change longPairObservable n (t + 1) v i j h₂ 0 initial ≤ _
      rw [longPairObservable_initial]
      exact discreteLongPairWeight_le_16_qlong hn1 (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1) v i j
    have hobs0_cap : obs 0 (expSt 0).state ≤ cap := by dsimp only [cap]; linarith
    have hfg_all : ∀ r ≤ t, qlongFutureGood n r i j (expSt r).state := by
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
    have he3 : ∀ r ≤ t, ∀ m, (m = i ∨ m = j) →
        ∀ z ∈ candidates (sc₀ n) r (expSt r).state,
          WeightedBernoulliChernoff.score
            (event3Weight (sc₀ n) r (expSt r).state z ((sc₀ n).rectangle m)) (bits r) ≤ event3Thresh n := by
      intro r hr m hm z hz
      rw [← hscore r hr _ (fun u hu => by simp [event3Weight, hu])]
      obtain ⟨_, hz_rect, ho⟩ := (mem_candidates_iff _ _ _ _).mp hz
      have hz_act := rectangle_subset_activeVertices n r hz_rect
      have hgp := hgp_all r hr
      have hP := hP0_all r hr
      have hfg := hfg_all r hr
      rw [hreplay r (by omega)] at hgp hP ho hfg ⊢
      exact le_of_not_gt fun hgt => hnot (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, hgp, hP, hfg, m, hm, z, hz_act, ho, hgt⟩))))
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

    have hroundGood_lt : ∀ r < S, qlongRoundGood n t v i j h₂ r (expSt r).state := by
      intro r hr
      have hrt : r ≤ t := by omega
      refine ⟨hrt, hreach_st r (by omega), hgp_all r hrt, hP0_all r hrt, hfg_all r hrt, hbefore_le r hr, ?_⟩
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
      rw [qlongActive, hdiv, hpath_st, decide_eq_true_eq]
      refine ⟨hroundGood_lt r hr, ?_⟩
      intro hz m hm
      set z := coordinate order hk_pos (k * r + jstep)
      have hw_nn := event3Weight_nonneg (sc₀ n) r (expSt r).state z.val ((sc₀ n).rectangle m)
        (hshort r) (reachable_longSurvival_nonneg (sc₀ n) r 0 initial _ (hreach_st r (by omega)) (fun _ => zero_le_one))
      refine le_trans ?_ (he3 r (by omega) m hm z.val hz)
      unfold WeightedBernoulliChernoff.score
      calc
        _ = ∑ u ∈ revealed order (k * r + jstep),
              event3Weight (sc₀ n) r (expSt r).state z.val ((sc₀ n).rectangle m) u * PrefixBernoulli.bit (bits r u) := by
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
      have hpath_st := roundExposurePath_state_before (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep hjk
      change qlongActive n t v i j h₂ order hk_pos (k * r + jstep)
        (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) jstep) = false
      rw [qlongActive, hdiv, hpath_st, decide_eq_false_iff_not]
      intro hgood_r
      have hS_lt : S ≤ t ∧ cap < obs S (expSt S).state := by
        rcases hS_exceed with hEq | hLt
        · omega
        · exact hLt
      have hle : obs S (run (sc₀ n) (decode (expSt r).state) S) ≤ cap := by
        rcases hrS.eq_or_lt with heq | hlt
        · subst r
          rw [reachable_replay (sc₀ n) S _ (hreach_st S (by omega))]
          exact hgood_r.1.2.2.2.2.2.1
        · exact hgood_r.1.2.2.2.2.2.2 S hlt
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
      expect (roundProbs (sc₀ n) r (expSt r).state) (sc_fn r (expSt r).state) - obs r (expSt r).state
    have hdrift_le : ∀ r < S, |drift r| ≤
        (qlongStepConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) +
          (if r = 0 then (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) *
            (n : ℝ) ^ (-eta0 / 5) else 0)) * (2 * (17 * (1 + Real.log (n : ℝ)))) := by
      intro r hr
      have hstep := hdrift_n (t + 1) h₂ r (by omega) hth₂ hh₂R (expSt r).state
        (hreach_st r (by omega)) (hgp_all r (by omega)) v i j hti htj hiR hjR
      have hcoef : 0 ≤ qlongStepConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) +
          (if r = 0 then (4 * certifiedVertexCap ^ 2 / certifiedHarmonicLower ^ 2) *
            (n : ℝ) ^ (-eta0 / 5) else 0) := by
        apply add_nonneg
        · exact mul_nonneg (mul_nonneg (mul_nonneg qlongStepConst_nonneg (certified_increment_nonneg n r)) hlog_pos.le)
            (Real.rpow_nonneg hn_pos.le _)
        · split_ifs
          · exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
              (Real.rpow_nonneg hn_pos.le _)
          · exact le_rfl
      refine hstep.trans (mul_le_mul_of_nonneg_left ?_ hcoef)
      have hle := hbefore_le r hr
      change _ ≤ cap at hle
      dsimp only [cap] at hle
      linarith
    have hacc := hacc_n S (show S ≤ R₀ n by omega) (17 * (1 + Real.log (n : ℝ)))
      (mul_nonneg (by norm_num) hlog_pos.le) le_rfl drift hdrift_le
    have htel := accumulated_drift_le (fun q => obs q (expSt q).state)
      (fun _ => obs 0 (expSt 0).state) (fun q => (expSt q).value) drift (fun r => |drift r|) S
      (by rw [hexp0]; simp [initialExposure])
      (fun r hr => by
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
        dsimp only [drift]
        rw [hval_next, hexp_eq, hobs_next]; ring)
      (fun _ _ => le_rfl)

    have hdev : 4 * boundary_qlong n ≤ |obs S (expSt S).state - obs 0 (expSt 0).state| := by
      rcases hS_exceed with hEq | ⟨_, hgt⟩
      · rw [hEq, hexpR, hexp0]
        change 4 * boundary_qlong n ≤ |longPairObservable n (t + 1) v i j h₂ (t + 1) out.state -
          longPairObservable n (t + 1) v i j h₂ 0 initial|
        rw [longPairObservable_initial]
        have hgt : (n : ℝ) ^ (-(eta0 / 18)) <
            |longPairObservable n (t + 1) v i j h₂ (t + 1) out.state -
              discreteLongPairWeight plan (aStar0 n) v i j| := lt_of_not_ge hfail
        unfold boundary_qlong
        linarith
      · have hle := le_abs_self (obs S (expSt S).state - obs 0 (expSt 0).state)
        dsimp only [cap] at hgt
        linarith
    have hval_ge : boundary_qlong n ≤ |out.value| := by
      rw [hout_val]
      have htri := abs_sub_abs_le_abs_sub (obs S (expSt S).state - obs 0 (expSt 0).state) (expSt S).value
      change _ ≤ boundary_qlong n at hacc
      linarith
    have hvar_le : out.variation ≤ V_qlong CV_qlong n := by
      rw [hout_var]
      let coef := qlongVarPerRoundConst * (1 + Real.log (n : ℝ)) ^ 2
      have htel_v : ∀ m ≤ S, (expSt m).variation ≤
          ∑ r ∈ Finset.range m, M_qlong CM_qlong n * (coef * plan.increment r) := by
        intro m
        induction m with
        | zero => intro _; rw [hexp0]; simp [initialExposure]
        | succ m ih =>
          intro hmS
          have hm_lt : m < S := by omega
          have hv := hvar_n t ht v hv i j h₂ hti htj hth₂ hiR hjR hh₂R k order hk_pos
            m (expSt m) (bits m) (hroundGood_lt m hm_lt) (hact_lt m hm_lt) (he2 m (by omega))
          rw [← hnext m (by omega)] at hv
          rw [Finset.sum_range_succ]
          have hi := ih hm_lt.le
          change _ ≤ M_qlong CM_qlong n * (coef * plan.increment m) at hv
          linarith
      refine (htel_v S le_rfl).trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hB0_le : ∑ r ∈ Finset.range S, plan.increment r ≤ B0 := by
        simpa only [plan, NibbleMedLineGamma.certifiedPlan_increment_eq] using
          certifiedSchedule_prefix_increment_le_B0 n S hn1
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hB0_le (mul_nonneg qlongVarPerRoundConst_pos.le (sq_nonneg _))) hM_pos.le).trans ?_
      unfold M_qlong V_qlong CV_qlong
      set L := 1 + Real.log (n : ℝ)
      set p := (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0))
      have hL : 1 ≤ L := by dsimp [L]; linarith
      have hp : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
      have hpow : L ^ 4 ≤ L ^ 5 := by
        rw [show L ^ 5 = L ^ 4 * L from pow_succ L 4]
        exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hL) _) hL
      have hC : 0 ≤ CM_qlong * qlongVarPerRoundConst * B0 :=
        mul_nonneg (mul_nonneg CM_qlong_pos.le qlongVarPerRoundConst_pos.le) B0_nonneg
      calc
        _ = (CM_qlong * qlongVarPerRoundConst * B0) * L ^ 4 * p := by ring
        _ ≤ (CM_qlong * qlongVarPerRoundConst * B0 + 1) * L ^ 5 * p :=
          mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right zero_le_one) hpow
            (pow_nonneg (zero_le_one.trans hL) _) (add_nonneg hC zero_le_one)) hp
    exact ⟨hval_ge, hvar_le⟩
  have hbase := stoppedFailureMass_le_of_active_gap (sc₀ n) order hk_pos act sc_fn
    (P n) (qlongTest n v i j h₂) (qlongExceptions n t i j) hinc hshort t
    (M_qlong CM_qlong n) (V_qlong CV_qlong n) (boundary_qlong n) hM_pos hV_pos hb_pos
    (hgap_n t ht v hv i j h₂ hti htj hth₂ hiR hjR hh₂R k order hk_pos) hpath

  let eG2 : State → ℝ := fun s => if qlongExG2 n t i j s then 1 else 0
  let eL : State → ℝ := fun s => if qlongExLine n t i j s then 1 else 0
  let eA : State → ℝ := fun s => if qlongExAct n t i j s then 1 else 0
  let e2 : State → ℝ := fun s => if qlongEx2 n t s then 1 else 0
  let e3 : State → ℝ := fun s => if qlongEx3 n t i j s then 1 else 0
  let E := fun f => expectationFrom (sc₀ n) f (t + 1) 0 initial
  have he : E (fun s => if qlongExceptions n t i j s then 1 else 0) ≤
      E eG2 + E eL + E eA + E e2 + E e3 := by
    have hpt (s : State) : (if qlongExceptions n t i j s then (1 : ℝ) else 0) ≤
        eG2 s + eL s + eA s + e2 s + e3 s := by
      dsimp only [eG2, eL, eA, e2, e3, qlongExceptions]
      by_cases h1 : qlongExG2 n t i j s <;> by_cases h2 : qlongExLine n t i j s <;>
        by_cases h3 : qlongExAct n t i j s <;> by_cases h4 : qlongEx2 n t s <;>
        by_cases h5 : qlongEx3 n t i j s <;> norm_num [h1, h2, h3, h4, h5]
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
  have hG := hexG2_n t ht i j hti htj hiR hjR
  have hL := hexLine_n t ht i j hti htj hiR hjR
  rw [hc4] at hG hL
  have hA := hexAct_n t ht i j hti htj hiR hjR
  have h2 := hex2_n t ht
  have h3 := hex3_n t ht i j hti htj hiR hjR
  have hsq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ _
  rw [← hsq] at hA h2 h3
  have hG' := hscale 4 (-25) C₂ hC₂ (by norm_num)
  have hL' := hscale 4 (-25) Cₗ hCₗ (by norm_num)
  have hA' := hscale 2 (-28) Cₐ hCₐ (by norm_num)
  have h2' := hscale 2 (-30) 1 zero_le_one (by norm_num)
  have h3' := mul_le_mul_of_nonneg_left h2' zero_le_two
  have hG'' := mul_le_mul_of_nonneg_left hG' zero_le_two
  have hL'' := mul_le_mul_of_nonneg_left hL' zero_le_two
  have hA'' := mul_le_mul_of_nonneg_left hA' zero_le_two
  have htail_pow : (n : ℝ) ^ (-25 : ℝ) ≤ (n : ℝ) ^ (-20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have htail' := mul_le_mul_of_nonneg_left htail_pow (by norm_num : (0 : ℝ) ≤ 2)
  change E eG2 ≤ _ at hG
  change E eL ≤ _ at hL
  change E eA ≤ _ at hA
  change E e2 ≤ _ at h2
  change E e3 ≤ _ at h3
  change _ ≤ _ + E (fun s => if qlongExceptions n t i j s then 1 else 0) at hbase
  dsimp only [C]
  nlinarith only [hbase, he, htail_n, htail', hG, hL, hA, h2, h3, hG'', hL'', hA'', h2', h3']

/-- A fixed power bound for the total first-failure mass of the long pair tests. -/
noncomputable def bQlong (n : ℕ) : ℝ := (R₀ n : ℝ) * (n : ℝ) ^ (-14 : ℝ)

theorem qlong_componentMass_sum_le :
    ∀ᶠ n : ℕ in atTop,
      ∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.qlong ≤ bQlong n := by
  obtain ⟨C, hC, hsingle⟩ := single_stoppedFailureMass_le
  have hR := eventually_round_sum_power_tendsto_zero (C := 1) (A := 1) zero_le_one (by norm_num [eta0])
  filter_upwards [hsingle, hR.eventually_le_const zero_lt_one, eventually_ge_atTop (1 : ℕ),
    eventually_ge_atTop (Nat.ceil C), certifiedSchedule_setup cutoff0 eta0] with n hsingle hround hn1 hCn hsetup
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hR_le : (R₀ n : ℝ) ≤ n := by
    rw [one_mul, Real.rpow_neg hn_pos.le, Real.rpow_one, ← div_eq_mul_inv] at hround
    simpa only [one_mul] using (div_le_iff₀ hn_pos).mp hround
  have hc_le : C ≤ (n : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast hCn)
  let U := Finset.range (R₀ n)
  have hround_le : ∀ t ∈ U, componentMass compSet (compPred n) n t Comp.qlong ≤ (n : ℝ) ^ (-14 : ℝ) := by
    intro t ht
    have htR : t < R₀ n := Finset.mem_range.mp ht
    let H := U.filter (fun q => t + 1 ≤ q)
    let I := RawNibbleTarget.grid n ×ˢ (H ×ˢ (H ×ˢ H))
    let tests := fun (p : Point × (ℕ × (ℕ × ℕ))) => qlongTest n p.1 p.2.1 p.2.2.1 p.2.2.2
    have himp (s : State) (h : ∀ p ∈ I, tests p (t + 1) s) : Qlong n (t + 1) s := by
      intro v hv i j h₂ hi hj hh₂ hiR hjR hh₂R
      have hmem : ∀ q, t + 1 ≤ q → q < R₀ n → q ∈ H := fun q hq1 hq2 =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq2, hq1⟩
      exact h (v, i, j, h₂) (Finset.mem_product.mpr
        ⟨activeVertices_subset_grid n (t + 1) hv, Finset.mem_product.mpr
          ⟨hmem i hi hiR, Finset.mem_product.mpr ⟨hmem j hj hjR, hmem h₂ hh₂ hh₂R⟩⟩⟩)
    change stoppedFailureMass (sc₀ n) (P n) (Qlong n) t ≤ _
    have hmono : stoppedFailureMass (sc₀ n) (P n) (Qlong n) t ≤
        stoppedFailureMass (sc₀ n) (P n) (fun q s => ∀ p ∈ I, tests p q s) t := by
      unfold stoppedFailureMass
      apply expectationFrom_le_of_le (sc₀ n) _ _ (t + 1) 0 initial
        (fun r _ _ => hinc r) (fun r _ _ => hshort r) (fun _ => zero_le_one)
      intro s
      by_cases h : GoodPrefix (sc₀ n) (P n) t s ∧ ¬ Qlong n (t + 1) s
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, fun hall => h.2 (himp s hall)⟩]
      · rw [ite_eq_right h]
        split_ifs <;> norm_num
    refine hmono.trans ((stoppedFailureMass_le_card_mul I (P n) tests (sc₀ n) t
      (C * (n : ℝ) ^ (-20 : ℝ)) hinc hshort ?_).trans ?_)
    · intro p hp
      obtain ⟨hv, hi, hj, hh₂⟩ :
          p.1 ∈ RawNibbleTarget.grid n ∧ p.2.1 ∈ H ∧ p.2.2.1 ∈ H ∧ p.2.2.2 ∈ H := by
        simpa only [I, Finset.mem_product] using hp
      obtain ⟨hiR, hi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjR, hj⟩ := Finset.mem_filter.mp hj
      obtain ⟨hh₂R, hh₂⟩ := Finset.mem_filter.mp hh₂
      exact hsingle t htR p.1 hv p.2.1 p.2.2.1 p.2.2.2 hi hj hh₂
        (Finset.mem_range.mp hiR) (Finset.mem_range.mp hjR) (Finset.mem_range.mp hh₂R)
    · have hH : (H.card : ℝ) ≤ n := calc
        _ ≤ (R₀ n : ℝ) := by exact_mod_cast (show H.card ≤ R₀ n from (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
        _ ≤ n := hR_le
      have hcard : (I.card : ℝ) ≤ (n : ℝ) ^ 5 := by
        have hg : (RawNibbleTarget.grid n).card = n ^ 2 := by simp [RawNibbleTarget.grid, sq]
        simp only [I, Finset.card_product, hg, Nat.cast_mul, Nat.cast_pow]
        calc
          _ ≤ (n : ℝ) ^ 2 * (n * (n * n)) := by gcongr
          _ = (n : ℝ) ^ 5 := by ring
      calc
        _ ≤ (n : ℝ) ^ 5 * ((n : ℝ) * (n : ℝ) ^ (-20 : ℝ)) := by
          gcongr
        _ = (n : ℝ) ^ (-14 : ℝ) := by
          have h1 : (n : ℝ) ^ (1 : ℝ) = n := Real.rpow_one _
          calc
            _ = (n : ℝ) ^ (5 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-20 : ℝ)) := by
              have h5 : (n : ℝ) ^ (5 : ℝ) = (n : ℝ) ^ (5 : ℕ) := Real.rpow_natCast _ 5
              rw [h5, h1]
            _ = _ := by rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
  calc
    _ ≤ ∑ _t ∈ U, (n : ℝ) ^ (-14 : ℝ) := Finset.sum_le_sum hround_le
    _ = bQlong n := by simp [U, bQlong]

theorem bQlong_tendsto_zero : Tendsto bQlong atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (certifiedRounds eta0 n : ℝ) * (n : ℝ) ^ (-14 : ℝ)) atTop (𝓝 0)
  simpa only [one_mul] using
    eventually_round_sum_power_tendsto_zero (C := 1) (A := 14) zero_le_one (by norm_num [eta0])

end NibbleQlongAssembly
