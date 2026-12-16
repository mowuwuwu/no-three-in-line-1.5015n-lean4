import NibbleG3JumpBounds

/-! Single-round predictable quadratic variation increment bound `g3_round_variation_increment_le`
    and total variation cap `V_g3` for `medLineObservable` on medium directions
    `cutoff0 < directionSize d ≤ aStar0 n`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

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
open NibbleG3shortBitExposure NibbleG3UpperBridge NibbleG3Observable NibbleG3LineFactor
open NibbleG3Proxy NibbleG3Drift NibbleG3DriftBudget NibbleG3BitExposure NibbleG3Ex2
open NibbleG3JumpBounds
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleG3Variation

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst UShort cShortGap

/-- Per-round constant in the weighted variation bound for medium lines. -/
noncomputable def varPerRoundConstG3 : ℝ :=
  (certifiedVertexCap / compStepRatio) * ((1 / psiEffLower) / certifiedHarmonicLower) * 4 *
    (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
      30 * wMaxConst + activeCodegConst)

theorem varPerRoundConstG3_pos : 0 < varPerRoundConstG3 := by
  unfold varPerRoundConstG3
  refine mul_pos (mul_pos (mul_pos (div_pos certifiedVertexCap_pos compStepRatio_pos)
    (div_pos (div_pos zero_lt_one psiEffLower_pos) NibbleG3BitExposure.certifiedHarmonicLower_pos)) (by norm_num)) ?_
  have h1 : 0 ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst :=
    mul_nonneg (Nat.cast_nonneg _) wMaxConst_pos.le
  have h2 := activeDegConst_nonneg
  have h3 := wMaxConst_pos.le
  have h4 := activeCodegConst_nonneg
  linarith

/-- Constant for the total variation cap `V_g3 n = CV_g3 * (log n)^1 * n^(-19/5 * eta0)`. -/
noncomputable def CV_g3 : ℝ :=
  CM_g3 * varPerRoundConstG3 * B0 * 2 + 1

theorem CV_g3_pos : 0 < CV_g3 := by
  unfold CV_g3
  have h1 := mul_nonneg (mul_nonneg (mul_nonneg CM_g3_pos.le varPerRoundConstG3_pos.le) B0_nonneg)
    (show (0 : ℝ) ≤ 2 by norm_num)
  linarith

/-- Total predictable variation budget `V_g3 n`. -/
noncomputable def V_g3 (n : ℕ) : ℝ :=
  CV_g3 * (Real.log (n : ℝ)) ^ 1 * (n : ℝ) ^ (-(19 : ℝ) / 5 * eta0)

/-- Single-round variation increment bound on an active round along a realized path
    with no Event-2 breach. -/
theorem g3_round_variation_increment_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ v ∈ RawNibbleTarget.grid n,
      ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
      ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k),
      ∀ r (st : ExposureState (sc₀ n)) (x : (sc₀ n).grid → Bool),
        g3RoundGood n t v d r st.state →
        (∀ j < k, g3Active n t v d order hk (k * r + j)
          (roundExposurePath (sc₀ n) order hk (g3Active n t v d order hk)
            (g3Score n t v d) r st x j) = true) →
        (∀ w ∈ lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
            (certifiedPlan cutoff0 eta0 n).rectangle (t + 1)) v d,
          IsOpenExceptLine v d (st.state.raw : Set Point) w →
          WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st.state w) x ≤
            event2Thresh n r) →
        (roundExposurePath (sc₀ n) order hk (g3Active n t v d order hk)
            (g3Score n t v d) r st x k).variation - st.variation ≤
          M_g3 n * (varPerRoundConstG3 * (1 + Real.log (n : ℝ)) *
            (certifiedPlan cutoff0 eta0 n).increment r) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, g3_gap_le_sum, g3_active_gap_le,
    candidateActiveWeight_le_of_active, offDiagPairMass_le_of_active,
    sampling_le_of_P_or_zero, longSurvival_pos_of_goodPrefix,
    medLineGamma_lower_of_goodPrefix] with
    n hn3 hcut hsetup hgap_sum hgap_M hdeg hoff hsamp hlong_pos hgam_lo
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hcut_n : cutoff0 ≤ n := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hgrid := sc₀_grid_eq n
  intro t ht v hv d hd k order hk r st x hgood hact_all hex2_ok
  obtain ⟨hd_aStar, hd_gt⟩ := Finset.mem_filter.mp hd
  obtain ⟨hrt, hreach, hgp, hP0, hcard, hobs_le⟩ := hgood
  have hrR : r < R₀ n := lt_of_le_of_lt hrt ht
  have hrm : r < t + 1 := Nat.lt_succ_of_le hrt
  have hlong_p : ∀ w, 0 < st.state.longSurvival w := hlong_pos r st.state hreach hgp
  have hinc_nn : 0 ≤ (certifiedPlan cutoff0 eta0 n).increment r := certified_increment_nonneg n r
  have hinc_le1 : (certifiedPlan cutoff0 eta0 n).increment r ≤ 1 := by
    rw [NibbleMedLineGamma.certifiedPlan_increment_eq n r]
    exact (certifiedSchedule_increment_le cutoff0 eta0 n r hn1).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
  have hs_sub : st.state.raw ⊆ (certifiedPlan cutoff0 eta0 n).grid := by
    rw [hplan_grid, ← hgrid]
    exact reachable_raw_subset_grid (sc₀ n) r 0 initial st.state (by simp [initial]) hreach
  set plan := certifiedPlan cutoff0 eta0 n
  set p := roundProbs (sc₀ n) r st.state
  set L := lineVertices (plan.grid ∩ plan.rectangle (t + 1)) v d
  set act := g3Active n t v d order hk
  set sc_fn := g3Score n t v d
  set path := roundExposurePath (sc₀ n) order hk act sc_fn r st x
  have hpath_state : ∀ j < k, (path j).state = st.state := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hm : (k * r + j) % k = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [path, roundExposurePath, bitAdvance, hm, show j + 1 ≠ k by omega, ite_false]
      exact ih (by omega)
  have hpath_bits : ∀ j ≤ k, ∀ u ∈ revealed order (k * r + j),
      j < k → (path j).bits u = x u := by
    intro j _ u hu hjk
    have hagree : ∀ m ≤ k, ∀ i, (order.symm i).val < m → (path m).bits i = x i := by
      intro m
      induction m with
      | zero => intro _ _ h; omega
      | succ m ih =>
        intro hmk i hi
        have hmk' : m < k := by omega
        have hm : (k * r + m) % k = m := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmk']
        by_cases heq : i = order ⟨m, hmk'⟩
        · subst heq
          change (bitAdvance (sc₀ n) order hk act sc_fn (k * r + m) (path m) x).bits _ = _
          simp [bitAdvance, coordinate, hm]
        · have hlt : (order.symm i).val < m := by
            have hne : (order.symm i).val ≠ m := fun h => heq (by
              have : order.symm i = ⟨m, hmk'⟩ := Fin.ext h
              rw [← this, Equiv.apply_symm_apply])
            omega
          change (bitAdvance (sc₀ n) order hk act sc_fn (k * r + m) (path m) x).bits i = x i
          simp only [bitAdvance, coordinate, hm, Function.update_of_ne heq]
          exact ih hmk'.le i hlt
    have hm : (k * r + j) % k = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hjk]
    have hlt : (order.symm u).val < j := by
      have := (Finset.mem_filter.mp hu).2
      rwa [hm] at this
    exact hagree j hjk.le u hlt
  have hvar_eq : ∀ m ≤ k, (path m).variation - st.variation =
      ∑ j ∈ Finset.range m,
        p (coordinate order hk (k * r + j)) * (1 - p (coordinate order hk (k * r + j))) *
          (BernoulliDoobExposure.gap p (revealed order (k * r + j)) (path j).bits
            (coordinate order hk (k * r + j)) (sc_fn r st.state)) ^ 2 := by
    intro m
    induction m with
    | zero => intro _; simp [path, roundExposurePath]
    | succ m ih =>
      intro hmk
      have hmk' : m < k := by omega
      have hdiv : (k * r + m) / k = r := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hmk', Nat.add_zero]
      have hst_m := hpath_state m hmk'
      have ha_m := hact_all m hmk'
      have hstep_v : (path (m + 1)).variation = (path m).variation +
          p (coordinate order hk (k * r + m)) * (1 - p (coordinate order hk (k * r + m))) *
            (BernoulliDoobExposure.gap p (revealed order (k * r + m)) (path m).bits
              (coordinate order hk (k * r + m)) (sc_fn r st.state)) ^ 2 := by
        change (bitAdvance (sc₀ n) order hk act sc_fn (k * r + m) (path m) x).variation = _
        simp only [bitAdvance, hdiv, hst_m, ha_m, ite_true]; rfl
      rw [hstep_v, Finset.sum_range_succ, ← ih hmk'.le]; ring
  rw [hvar_eq k le_rfl]
  have hp0 : ∀ u, 0 ≤ p u :=
    roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) (fun u => (hlong_p u).le)
  have hp1 : ∀ u, p u ≤ 1 := roundProbs_le_one (sc₀ n) r st.state
  have hstep_M : (∑ j ∈ Finset.range k,
        p (coordinate order hk (k * r + j)) * (1 - p (coordinate order hk (k * r + j))) *
          (BernoulliDoobExposure.gap p (revealed order (k * r + j)) (path j).bits
            (coordinate order hk (k * r + j)) (sc_fn r st.state)) ^ 2) ≤
      M_g3 n * ∑ j ∈ Finset.range k,
        p (coordinate order hk (k * r + j)) *
          |BernoulliDoobExposure.gap p (revealed order (k * r + j)) (path j).bits
            (coordinate order hk (k * r + j)) (sc_fn r st.state)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    set z := coordinate order hk (k * r + j)
    set g := BernoulliDoobExposure.gap p (revealed order (k * r + j)) (path j).bits z (sc_fn r st.state)
    have hgM : |g| ≤ M_g3 n := by
      have h := hgap_M t ht v hv d hd k order hk r (path j) j hjk (hact_all j hjk)
      rwa [hpath_state j hjk] at h
    have h1mp : 1 - p z ≤ 1 := by linarith [hp0 z]
    have hsq : g ^ 2 ≤ M_g3 n * |g| := by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right hgM (abs_nonneg g)
    calc
      p z * (1 - p z) * g ^ 2 ≤ p z * 1 * (M_g3 n * |g|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1mp (hp0 z)) hsq (sq_nonneg g) (mul_nonneg (hp0 z) zero_le_one)
      _ = M_g3 n * (p z * |g|) := by ring
  refine hstep_M.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg CM_g3_pos.le (Real.rpow_nonneg hn_pos.le _)))
  have hsum_j : (∑ j ∈ Finset.range k,
        p (coordinate order hk (k * r + j)) *
          |BernoulliDoobExposure.gap p (revealed order (k * r + j)) (path j).bits
            (coordinate order hk (k * r + j)) (sc_fn r st.state)|) ≤
      ∑ w ∈ L, if IsOpenExceptLine v d (st.state.raw : Set Point) w then
        (certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))) *
          ((∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w = z.val then p z else 0) +
           (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
              w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
            then p z else 0) +
           (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
              w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
            then p z else 0) +
           (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
              w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ u : (sc₀ n).grid, x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
            then p z else 0) +
           (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
              w ≠ z.val ∧ detFromLine v d z.val ≠ 0
            then p z * ∑ u : (sc₀ n).grid,
              if u.val ∈ candidates (sc₀ n) r st.state ∧
                 u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then p u else 0
            else 0))
      else 0 := by
    have hstep1 : (∑ j ∈ Finset.range k,
          p (coordinate order hk (k * r + j)) *
            |BernoulliDoobExposure.gap p (revealed order (k * r + j)) (path j).bits
              (coordinate order hk (k * r + j)) (sc_fn r st.state)|) ≤
        ∑ j ∈ Finset.range k,
          let z := coordinate order hk (k * r + j)
          ∑ w ∈ L, if IsOpenExceptLine v d (st.state.raw : Set Point) w then
            (certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))) *
              ((if z.val ∈ candidates (sc₀ n) r st.state ∧ w = z.val then p z else 0) +
               (if z.val ∈ candidates (sc₀ n) r st.state ∧
                  w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
                then p z else 0) +
               (if z.val ∈ candidates (sc₀ n) r st.state ∧
                  w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
                then p z else 0) +
               (if z.val ∈ candidates (sc₀ n) r st.state ∧
                  w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u : (sc₀ n).grid, x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then p z else 0) +
               (if z.val ∈ candidates (sc₀ n) r st.state ∧
                  w ≠ z.val ∧ detFromLine v d z.val ≠ 0
                then p z * ∑ u : (sc₀ n).grid,
                  if u.val ∈ candidates (sc₀ n) r st.state ∧
                     u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                  then p u else 0
                else 0))
          else 0 := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      set z := coordinate order hk (k * r + j)
      have hgs := hgap_sum t ht v hv d hd k order hk r (path j) j hjk
        (by rw [hpath_state j hjk]; exact ⟨hrt, hreach, hgp, hP0, hcard, hobs_le⟩)
      dsimp only at hgs
      rw [hpath_state j hjk] at hgs
      refine (mul_le_mul_of_nonneg_left hgs (hp0 z)).trans ?_
      by_cases hzC : z.val ∈ candidates (sc₀ n) r st.state
      · rw [ite_eq_left hzC, Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases ho : IsOpenExceptLine v d (st.state.raw : Set Point) w
        · rw [ite_eq_left ho, ite_eq_left ho]
          have hpref_nn : 0 ≤ certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w)) := by
            have hcomp_nn : 0 ≤ compensator (sc₀ n) r st.state w :=
              mul_nonneg (hshort r w) (hlong_p w).le
            exact div_nonneg certifiedVertexCap_pos.le
              (mul_nonneg compStepRatio_pos.le (mul_nonneg (Nat.cast_nonneg _) hcomp_nn))
          rw [← mul_assoc, mul_comm (p z), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hpref_nn
          rw [mul_add, mul_add, mul_add, mul_add]
          refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
          · by_cases h1 : w = z.val
            · rw [ite_eq_left h1, mul_one, ite_eq_left ⟨hzC, h1⟩]
            · rw [ite_eq_right h1, mul_zero, ite_eq_right (fun h => h1 h.2)]
          · by_cases h2 : w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
            · rw [ite_eq_left h2, mul_one, ite_eq_left ⟨hzC, h2⟩]
            · rw [ite_eq_right h2, mul_zero, ite_eq_right (fun h => h2 h.2)]
          · by_cases h3 : w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
            · rw [ite_eq_left h3, mul_one, ite_eq_left ⟨hzC, h3⟩]
            · rw [ite_eq_right h3, mul_zero, ite_eq_right (fun h => h3 h.2)]
          · by_cases h4 : w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ revealed order (k * r + j), (path j).bits u = true ∧
                  u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
            · obtain ⟨hwz, hz_off, u, hurev, hbu, huC, huw, huz, hdet⟩ := h4
              have hxu : x u = true := by rw [← hpath_bits j hjk.le u hurev hjk]; exact hbu
              rw [ite_eq_left ⟨hwz, hz_off, u, hurev, hbu, huC, huw, huz, hdet⟩, mul_one,
                ite_eq_left ⟨hzC, hwz, hz_off, u, hxu, huC, huw, huz, hdet⟩]
            · rw [ite_eq_right h4, mul_zero]
              split_ifs
              · exact hp0 z
              · exact le_rfl
          · by_cases h5 : w ≠ z.val ∧ detFromLine v d z.val ≠ 0
            · rw [ite_eq_left h5, ite_eq_left ⟨hzC, h5⟩]
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (hp0 z)
              split_ifs with ha hb
              · exact le_rfl
              · exact absurd ha.2 hb
              · exact hp0 u
              · exact le_rfl
            · rw [ite_eq_right h5, mul_zero, ite_eq_right (fun h => h5 h.2)]
        · rw [ite_eq_right ho, ite_eq_right ho, mul_zero]
      · rw [ite_eq_right hzC, mul_zero]
        refine Finset.sum_nonneg fun w _ => ?_
        by_cases ho : IsOpenExceptLine v d (st.state.raw : Set Point) w
        · rw [ite_eq_left ho]
          refine mul_nonneg (div_nonneg certifiedVertexCap_pos.le
            (mul_nonneg compStepRatio_pos.le (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (hshort r w) (hlong_p w).le)))) ?_
          rw [ite_eq_right (fun h => hzC h.1), ite_eq_right (fun h => hzC h.1),
            ite_eq_right (fun h => hzC h.1), ite_eq_right (fun h => hzC h.1),
            ite_eq_right (fun h => hzC h.1)]
          norm_num
        · rw [ite_eq_right ho]
    refine hstep1.trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases ho : IsOpenExceptLine v d (st.state.raw : Set Point) w
    · simp only [ite_eq_left ho, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_add_distrib]
      have hbij : ∀ (f : (sc₀ n).grid → ℝ),
          (∑ j ∈ Finset.range k, f (coordinate order hk (k * r + j))) = ∑ z : (sc₀ n).grid, f z := by
        intro f
        refine Finset.sum_bij (fun j hj => coordinate order hk (k * r + j))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro j1 hj1 j2 hj2 heq
          have h1 : j1 < k := Finset.mem_range.mp hj1
          have h2 : j2 < k := Finset.mem_range.mp hj2
          have hm1 : (k * r + j1) % k = j1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
          have hm2 : (k * r + j2) % k = j2 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
          have hfin := order.injective heq
          have hval := congrArg Fin.val hfin
          dsimp only at hval
          rwa [hm1, hm2] at hval
        · intro z _
          refine ⟨(order.symm z).val, Finset.mem_range.mpr (order.symm z).isLt, ?_⟩
          have hm : (k * r + (order.symm z).val) % k = (order.symm z).val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (order.symm z).isLt]
          change order ⟨(k * r + (order.symm z).val) % k, _⟩ = z
          simp [hm]
      congr 1
      · congr 1
        · congr 1
          · congr 1
            · exact hbij (fun z => if z.val ∈ candidates (sc₀ n) r st.state ∧ w = z.val then p z else 0)
            · exact hbij (fun z => if z.val ∈ candidates (sc₀ n) r st.state ∧
                w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
                then p z else 0)
          · exact hbij (fun z => if z.val ∈ candidates (sc₀ n) r st.state ∧
              w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
              then p z else 0)
        · exact hbij (fun z => if z.val ∈ candidates (sc₀ n) r st.state ∧
            w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
            ∃ u : (sc₀ n).grid, x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
            then p z else 0)
      · exact hbij (fun z => if z.val ∈ candidates (sc₀ n) r st.state ∧
          w ≠ z.val ∧ detFromLine v d z.val ≠ 0
          then p z * ∑ u : (sc₀ n).grid,
            if u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
            then p u else 0
          else 0)
    · simp [ho]
  refine hsum_j.trans ?_
  have hper_w : ∀ w ∈ L, IsOpenExceptLine v d (st.state.raw : Set Point) w →
      ((∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w = z.val then p z else 0) +
       (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
          w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
        then p z else 0) +
       (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
          w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
        then p z else 0) +
       (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
          w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ u : (sc₀ n).grid, x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
        then p z else 0) +
       (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
          w ≠ z.val ∧ detFromLine v d z.val ≠ 0
        then p z * ∑ u : (sc₀ n).grid,
          if u.val ∈ candidates (sc₀ n) r st.state ∧
             u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
          then p u else 0
        else 0)) ≤
      (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
        30 * wMaxConst + activeCodegConst) * (1 + Real.log (n : ℝ)) * plan.increment r := by
    intro w hw ho
    have hw_act : w ∈ activeVertices n r := by
      have hw_rect : w ∈ plan.rectangle (t + 1) := (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
      have hm_sub : plan.rectangle (t + 1) ⊆ activeVertices n (t + 1) := by
        rw [certifiedPlan_rectangle_eq]; exact rectangle_subset_activeVertices n (t + 1)
      exact activeVertices_anti (Nat.le_of_lt hrm) (hm_sub hw_rect)
    have hwG : w ∈ RawNibbleTarget.grid n := activeVertices_subset_grid n r hw_act
    have hwL : w ∈ lineVertices plan.grid v d := by
      simp only [L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hw ⊢
      exact ⟨hw.1.1, hw.2⟩
    have hwOpen : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w :=
      (isOpen_iff_isOpenExceptLine hs_sub hcard hwL).mpr ho
    have hT1 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w = z.val then p z else 0) ≤
        plan.increment r := by
      have hwG' : w ∈ (sc₀ n).grid := hgrid.symm ▸ hwG
      rw [Finset.sum_eq_single (⟨w, hwG'⟩ : (sc₀ n).grid)]
      · split_ifs
        · have hs := (hsamp r st.state hP0).1 w
          have hpow_le1 : (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
          exact hs.trans (mul_le_of_le_one_right hinc_nn hpow_le1)
        · exact hinc_nn
      · intro z _ hne; split_ifs with h
        · exact absurd (Subtype.ext h.2.symm) hne
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    have hT2 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
          w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
        then p z else 0) ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst * plan.increment r := by
      have hle_sum : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
            w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
            ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
          then p z else 0) ≤
          ∑ d' ∈ shortDirections cutoff0,
            ∑ z : (sc₀ n).grid,
              if z.val ∈ candidates (sc₀ n) r st.state ∧ detFromLine w d' z.val = 0
              then p z else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun z _ => ?_
        split_ifs with h
        · obtain ⟨hzC, _, _, d', hd', hdet⟩ := h
          calc
            p z = if z.val ∈ candidates (sc₀ n) r st.state ∧ detFromLine w d' z.val = 0 then p z else 0 := by
              simp [hzC, hdet]
            _ ≤ _ := Finset.single_le_sum
                (f := fun d'' => if z.val ∈ candidates (sc₀ n) r st.state ∧ detFromLine w d'' z.val = 0
                  then p z else 0)
                (fun d'' _ => by split_ifs; exact hp0 z; exact le_rfl) hd'
        · exact Finset.sum_nonneg fun d' _ => by split_ifs; exact hp0 z; exact le_rfl
      refine hle_sum.trans ?_
      have hper_d' : ∀ d' ∈ shortDirections cutoff0,
          (∑ z : (sc₀ n).grid,
            if z.val ∈ candidates (sc₀ n) r st.state ∧ detFromLine w d' z.val = 0
            then p z else 0) ≤ wMaxConst * plan.increment r := by
        intro d' hd'_mem
        have hmean : (∑ z : (sc₀ n).grid,
              if z.val ∈ candidates (sc₀ n) r st.state ∧ detFromLine w d' z.val = 0
              then p z else 0) ≤
            plan.increment r * hittingWeight (sc₀ n) r st.state (lineVertices (sc₀ n).grid w d') := by
          have h1 : (∑ z : (sc₀ n).grid,
                if z.val ∈ candidates (sc₀ n) r st.state ∧ detFromLine w d' z.val = 0
                then p z else 0) ≤
              ∑ z : (sc₀ n).grid,
                if z.val ∈ eligible (sc₀ n) r st.state (lineVertices (sc₀ n).grid w d')
                then plan.increment r * (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state z.val))
                else 0 := by
            refine Finset.sum_le_sum fun z _ => ?_
            have hiff : (z.val ∈ candidates (sc₀ n) r st.state ∧ detFromLine w d' z.val = 0) ↔
                z.val ∈ eligible (sc₀ n) r st.state (lineVertices (sc₀ n).grid w d') := by
              simp [eligible, lineVertices, z.property]
            simp only [hiff]
            split_ifs
            · change sampling (sc₀ n) r st.state z.val ≤ _
              rw [NibbleMedLineGamma.certifiedPlan_increment_eq n r]
              unfold sampling
              split_ifs
              · exact (min_le_right _ _).trans_eq (div_eq_mul_one_div _ _)
              · exact mul_nonneg (hinc r) (div_nonneg zero_le_one
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r z.val) (hlong_p z.val).le)))
            · exact le_rfl
          refine h1.trans_eq ?_
          rw [Finset.univ_eq_attach, Finset.sum_attach (sc₀ n).grid
            (fun u => if u ∈ eligible (sc₀ n) r st.state (lineVertices (sc₀ n).grid w d')
              then plan.increment r * (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state u))
              else 0)]
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          congr 1
          have hfeq : (sc₀ n).grid.filter (fun u => u ∈ eligible (sc₀ n) r st.state
              (lineVertices (sc₀ n).grid w d')) =
              eligible (sc₀ n) r st.state (lineVertices (sc₀ n).grid w d') := by
            ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
            intro hu; exact ((mem_candidates_iff _ _ _ _).mp (Finset.mem_inter.mp hu).1).1
          rw [hfeq]; rfl
        have hhit_le : hittingWeight (sc₀ n) r st.state (lineVertices (sc₀ n).grid w d') ≤ wMaxConst := by
          rcases hP0 with ⟨rfl, hst0⟩ | hP
          · rw [hst0]
            unfold hittingWeight eligible
            have hcomp : ∀ u ∈ candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid w d',
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial u) = 1 / (n : ℝ) := by
              intro u _
              have hc : compensator (sc₀ n) 0 initial u = 1 := by
                rw [show sc₀ n = schedule plan from (NibbleMedLineGamma.schedule_certifiedPlan_eq n).symm]
                simp [compensator, initial, schedule, shortWeight_initial]
              rw [hc, mul_one, sc₀_side_eq]
            rw [Finset.sum_congr rfl hcomp, Finset.sum_const, nsmul_eq_mul, mul_one_div]
            have hsub0 : candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid w d' ⊆
                lineVertices (RawNibbleTarget.grid n ∩ (sc₀ n).rectangle 0) w d' := by
              intro u hu
              obtain ⟨huC, huL⟩ := Finset.mem_inter.mp hu
              have hC := (mem_candidates_iff _ _ _ _).mp huC
              exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hgrid ▸ hC.1, hC.2.1⟩,
                (Finset.mem_filter.mp huL).2⟩
            have h2 := (div_le_div_of_nonneg_right
              (show ((candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid w d').card : ℝ) ≤
                  (lineVertices (RawNibbleTarget.grid n ∩ (sc₀ n).rectangle 0) w d').card by
                exact_mod_cast Finset.card_le_card hsub0)
              (Nat.cast_nonneg n)).trans
              (lineVertices_rect_card_div_le_two hn1 hcut_n ((sc₀ n).rectangle 0) w d' hd'_mem)
            have h2_le_w : 2 ≤ wMaxConst := by
              unfold wMaxConst
              have : 2 ≤ 2 * g3K + 1 := by unfold g3K; linarith [eta0_pos]
              linarith [le_max_right (2 * g3ShortK + 2 * Real.exp UShort) (2 * g3K + 1)]
            exact h2.trans h2_le_w
          · have hcard_le1 : (lineVertices plan.grid w d' ∩ st.state.raw).card ≤ 1 := by
              by_contra! hbad
              obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hbad)
              obtain ⟨haL, haR⟩ := Finset.mem_inter.mp ha
              obtain ⟨hbL, hbR⟩ := Finset.mem_inter.mp hb
              have hwa : a ≠ w := fun h => hwOpen.1 (h ▸ haR)
              have hd'_ne : d' ≠ (0, 0) := (shortDirection_data hd'_mem).2.2.2
              have hdet : det w a b = 0 :=
                (det_eq_zero_iff_detFromLine_eq_zero hd'_ne hwa (Finset.mem_filter.mp haL).2 b).mpr
                  (Finset.mem_filter.mp hbL).2
              exact hwOpen.2 a haR b hbR hab hdet
            have hcap := hittingWeight_le_of_G3short hcut_n (P_g3short hP) hwG hd'_mem hcard_le1
            rw [mul_div_assoc] at hcap
            have hdiv : ((lineVertices (plan.grid ∩ plan.rectangle r) w d').card : ℝ) / plan.side ≤ 2 := by
              rw [hplan_grid, hplan_side]
              exact lineVertices_rect_card_div_le_two hn1 hcut_n (plan.rectangle r) w d' hd'_mem
            have hfl_le : g3ShortFloor n ≤ 2 * Real.exp UShort := by
              unfold g3ShortFloor g3Floor
              have hle1 : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
              nlinarith [Real.exp_pos UShort]
            rw [hgrid, ← hplan_grid]
            unfold wMaxConst
            have := le_max_left (2 * g3ShortK + 2 * Real.exp UShort) (2 * g3K + 1)
            linarith [hcap, mul_le_mul_of_nonneg_left hdiv g3ShortK_nonneg, hfl_le]
        exact hmean.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hhit_le hinc_nn)
      calc
        ∑ d' ∈ shortDirections cutoff0, _
          ≤ ∑ _d' ∈ shortDirections cutoff0, (wMaxConst * plan.increment r) :=
            Finset.sum_le_sum hper_d'
        _ = ((shortDirections cutoff0).card : ℝ) * (wMaxConst * plan.increment r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = _ := by ring
    have hT3 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
          w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
        then p z else 0) ≤ activeDegConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
      have hmean : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
            w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
            ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
          then p z else 0) ≤
          plan.increment r * candidateActiveWeight (sc₀ n) r st.state w := by
        have h1 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
              w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
            then p z else 0) ≤
            ∑ z : (sc₀ n).grid,
              if z.val ∈ (candidates (sc₀ n) r st.state).filter (fun z' => z' ≠ w ∧ (witnesses st.state w z').card = 1)
              then plan.increment r * (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state z.val))
              else 0 := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hcond : z.val ∈ candidates (sc₀ n) r st.state ∧
              w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
          · rw [ite_eq_left hcond]
            obtain ⟨hzC, hwz, _, u, huR, huw, huz, hdet⟩ := hcond
            have hwit1 : (witnesses st.state w z.val).card = 1 := by
              have hu_mem : u ∈ witnesses st.state w z.val :=
                Finset.mem_filter.mpr ⟨huR, huw, hdet⟩
              have hle1 : (witnesses st.state w z.val).card ≤ 1 := by
                by_contra! hgt
                obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
                obtain ⟨haR, haw, had⟩ := Finset.mem_filter.mp ha
                obtain ⟨hbR, hbw, hbd⟩ := Finset.mem_filter.mp hb
                have hdet_ab : det w a b = 0 := by
                  have h1 : (z.val.1 - w.1) * (a.2 - w.2) = (z.val.2 - w.2) * (a.1 - w.1) := by
                    unfold det at had; linarith
                  have h2 : (z.val.1 - w.1) * (b.2 - w.2) = (z.val.2 - w.2) * (b.1 - w.1) := by
                    unfold det at hbd; linarith
                  unfold det
                  have hx : (z.val.1 - w.1) * ((a.1 - w.1) * (b.2 - w.2) - (a.2 - w.2) * (b.1 - w.1)) = 0 := by
                    linear_combination (a.1 - w.1) * h2 - (b.1 - w.1) * h1
                  have hy : (z.val.2 - w.2) * ((a.1 - w.1) * (b.2 - w.2) - (a.2 - w.2) * (b.1 - w.1)) = 0 := by
                    linear_combination (a.2 - w.2) * h2 - (b.2 - w.2) * h1
                  rcases mul_eq_zero.mp hx with hzx | hc
                  · rcases mul_eq_zero.mp hy with hzy | hc
                    · exfalso; apply hwz; ext <;> omega
                    · exact hc
                  · exact hc
                exact hwOpen.2 a haR b hbR hab hdet_ab
              have hge1 : 1 ≤ (witnesses st.state w z.val).card := Finset.one_le_card.mpr ⟨u, hu_mem⟩
              omega
            rw [ite_eq_left (Finset.mem_filter.mpr ⟨hzC, hwz.symm, hwit1⟩)]
            change sampling (sc₀ n) r st.state z.val ≤ _
            rw [NibbleMedLineGamma.certifiedPlan_increment_eq n r]
            unfold sampling
            rw [ite_eq_left hzC]
            exact (min_le_right _ _).trans_eq (div_eq_mul_one_div _ _)
          · rw [ite_eq_right hcond]
            split_ifs
            · exact mul_nonneg hinc_nn (div_nonneg zero_le_one
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r z.val) (hlong_p z.val).le)))
            · exact le_rfl
        refine h1.trans_eq ?_
        rw [Finset.univ_eq_attach, Finset.sum_attach (sc₀ n).grid
          (fun u => if u ∈ (candidates (sc₀ n) r st.state).filter (fun z' => z' ≠ w ∧ (witnesses st.state w z').card = 1)
            then plan.increment r * (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state u))
            else 0)]
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        congr 1
        have hfeq : (sc₀ n).grid.filter (fun u => u ∈ (candidates (sc₀ n) r st.state).filter
            (fun z' => z' ≠ w ∧ (witnesses st.state w z').card = 1)) =
            (candidates (sc₀ n) r st.state).filter (fun z' => z' ≠ w ∧ (witnesses st.state w z').card = 1) := by
          ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
          intro hu; exact ((mem_candidates_iff _ _ _ _).mp hu.1).1
        rw [hfeq]; rfl
      have hdeg_w := hdeg r hrR st.state hreach hP0 w hw_act hwOpen
      exact hmean.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdeg_w hinc_nn)
    have hT4 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
          w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ u : (sc₀ n).grid, x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
        then p z else 0) ≤ 30 * wMaxConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
      have hswap : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
            w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
            ∃ u : (sc₀ n).grid, x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
          then p z else 0) ≤
          WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st.state w) x := by
        unfold WeightedBernoulliChernoff.score
        have hle_in : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
              w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ u : (sc₀ n).grid, x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
            then p z else 0) ≤
            ∑ z : (sc₀ n).grid, ∑ u : (sc₀ n).grid,
              if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧
                 z.val ∈ candidates (sc₀ n) r st.state ∧ z.val ≠ w ∧ z.val ≠ u.val ∧
                 det w u.val z.val = 0
              then p z else 0 := by
          refine Finset.sum_le_sum fun z _ => ?_
          split_ifs with h
          · obtain ⟨hzC, hwz, _, u, hxu, huC, huw, huz, hdet⟩ := h
            have hdet' : det w u.val z.val = 0 := by unfold det at hdet ⊢; linarith
            have hzu : z.val ≠ u.val := fun h' => huz (Subtype.ext h'.symm)
            calc
              p z = if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧
                  z.val ∈ candidates (sc₀ n) r st.state ∧ z.val ≠ w ∧ z.val ≠ u.val ∧
                  det w u.val z.val = 0
                then p z else 0 := by simp [hxu, huC, huw, hzC, hwz.symm, hzu, hdet']
              _ ≤ _ := Finset.single_le_sum
                  (f := fun u' : (sc₀ n).grid =>
                    if x u' = true ∧ u'.val ∈ candidates (sc₀ n) r st.state ∧ u'.val ≠ w ∧
                      z.val ∈ candidates (sc₀ n) r st.state ∧ z.val ≠ w ∧ z.val ≠ u'.val ∧
                      det w u'.val z.val = 0
                    then p z else 0)
                  (fun u' _ => by split_ifs; exact hp0 z; exact le_rfl)
                  (Finset.mem_univ u)
          · exact Finset.sum_nonneg fun u _ => by split_ifs; exact hp0 z; exact le_rfl
        refine hle_in.trans_eq ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hxu : x u = true
        · simp only [hxu, PrefixBernoulli.bit, ite_true, mul_one, true_and]
          unfold event2Weight
          by_cases hu : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w
          · obtain ⟨huC, huw⟩ := hu
            simp only [eq_true huC, eq_true huw, true_and, ite_true]
            dsimp only [p, roundProbs]
            rw [Finset.univ_eq_attach, Finset.sum_attach (sc₀ n).grid
              (fun z' => if z' ∈ candidates (sc₀ n) r st.state ∧ z' ≠ w ∧ z' ≠ u.val ∧ det w u.val z' = 0
                then sampling (sc₀ n) r st.state z' else 0)]
            rw [← Finset.sum_filter]
            congr 1
            ext z'
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨_, hzC, hzw, hzu, hdet⟩; exact ⟨hzC, hzw, hzu, hdet⟩
            · rintro ⟨hzC, hzw, hzu, hdet⟩
              exact ⟨((mem_candidates_iff _ _ _ _).mp hzC).1, hzC, hzw, hzu, hdet⟩
          · simp only [ite_eq_right hu]
            refine Finset.sum_eq_zero fun z _ => ?_
            rw [ite_eq_right]
            intro h; exact hu ⟨h.1, h.2.1⟩
        · simp [hxu, PrefixBernoulli.bit]
      refine hswap.trans ((hex2_ok w hw ho).trans_eq ?_)
      unfold event2Thresh; ring
    have hT5 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
          w ≠ z.val ∧ detFromLine v d z.val ≠ 0
        then p z * ∑ u : (sc₀ n).grid,
          if u.val ∈ candidates (sc₀ n) r st.state ∧
             u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
          then p u else 0
        else 0) ≤ activeCodegConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
      have hoff_w := hoff r hrR st.state hreach hP0 w hw_act hwOpen
      have hle_pair : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
            w ≠ z.val ∧ detFromLine v d z.val ≠ 0
          then p z * ∑ u : (sc₀ n).grid,
            if u.val ∈ candidates (sc₀ n) r st.state ∧
               u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
            then p u else 0
          else 0) ≤
          plan.increment r ^ 2 * offDiagPairMass (sc₀ n) r st.state w ((sc₀ n).rectangle r) := by
        have hle_ev2 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
              w ≠ z.val ∧ detFromLine v d z.val ≠ 0
            then p z * ∑ u : (sc₀ n).grid,
              if u.val ∈ candidates (sc₀ n) r st.state ∧
                 u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then p u else 0
            else 0) ≤
            ∑ z : (sc₀ n).grid, p z * event2Weight (sc₀ n) r st.state w z := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hz : z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧ detFromLine v d z.val ≠ 0
          · rw [ite_eq_left hz]
            refine mul_le_mul_of_nonneg_left ?_ (hp0 z)
            unfold event2Weight
            rw [ite_eq_left ⟨hz.1, hz.2.1.symm⟩]
            have hinner : (∑ u : (sc₀ n).grid,
                  if u.val ∈ candidates (sc₀ n) r st.state ∧
                     u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                  then p u else 0) =
                ∑ u ∈ (candidates (sc₀ n) r st.state).filter
                    (fun u => u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0),
                  sampling (sc₀ n) r st.state u := by
              have hne_iff : ∀ u : (sc₀ n).grid, (u ≠ z) ↔ (u.val ≠ z.val) := fun u =>
                ⟨fun h h' => h (Subtype.ext h'), fun h h' => h (congrArg Subtype.val h')⟩
              simp_rw [hne_iff]
              change (∑ u : (sc₀ n).grid,
                  if u.val ∈ candidates (sc₀ n) r st.state ∧
                     u.val ≠ w ∧ u.val ≠ z.val ∧ det w z.val u.val = 0
                  then sampling (sc₀ n) r st.state u.val else 0) = _
              rw [Finset.sum_coe_sort (sc₀ n).grid
                (fun u => if u ∈ candidates (sc₀ n) r st.state ∧
                    u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
                  then sampling (sc₀ n) r st.state u else 0), ← Finset.sum_filter]
              congr 1
              ext u; simp only [Finset.mem_filter]
              exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩,
                fun ⟨h1, h2⟩ => ⟨((mem_candidates_iff _ _ _ _).mp h1).1, h1, h2⟩⟩
            exact hinner.le
          · rw [ite_eq_right hz]
            exact mul_nonneg (hp0 z) (event2Weight_nonneg (sc₀ n) r st.state w (hinc r) (hshort r) (fun u => (hlong_p u).le) z)
        have hbase := event2_mean_le (sc₀ n) r st.state w (hinc r) (hshort r) (fun u => (hlong_p u).le)
        rw [← NibbleMedLineGamma.certifiedPlan_increment_eq n r] at hbase
        exact hle_ev2.trans hbase
      have hsq_le : plan.increment r ^ 2 ≤ plan.increment r := by
        rw [sq]; exact mul_le_of_le_one_right hinc_nn hinc_le1
      have hpair_nn : 0 ≤ offDiagPairMass (sc₀ n) r st.state w ((sc₀ n).rectangle r) :=
        Finset.sum_nonneg fun z1 _ => mul_nonneg
          (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (hshort r z1.val) (hlong_p z1.val).le)))
          (event3Weight_nonneg (sc₀ n) r st.state w _ (hshort r) (fun u => (hlong_p u).le) z1)
      refine hle_pair.trans ?_
      calc
        plan.increment r ^ 2 * offDiagPairMass (sc₀ n) r st.state w ((sc₀ n).rectangle r)
          ≤ plan.increment r * (activeCodegConst * (1 + Real.log (n : ℝ))) :=
            mul_le_mul hsq_le hoff_w hpair_nn hinc_nn
        _ = _ := by ring
    have h1_le : plan.increment r ≤ (1 + Real.log (n : ℝ)) * plan.increment r :=
      le_mul_of_one_le_left hinc_nn h1log
    have h2_le : ((shortDirections cutoff0).card : ℝ) * wMaxConst * plan.increment r ≤
        ((shortDirections cutoff0).card : ℝ) * wMaxConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
      have hnn : 0 ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst * plan.increment r :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) wMaxConst_pos.le) hinc_nn
      calc
        _ ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst * plan.increment r * (1 + Real.log (n : ℝ)) :=
          le_mul_of_one_le_right hnn h1log
        _ = _ := by ring
    linarith
  have hsum_w_le : (∑ w ∈ L, if IsOpenExceptLine v d (st.state.raw : Set Point) w then
        (certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))) *
          ((1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
            30 * wMaxConst + activeCodegConst) * (1 + Real.log (n : ℝ)) * plan.increment r)
      else 0) ≤
      varPerRoundConstG3 * (1 + Real.log (n : ℝ)) * plan.increment r := by
    have hobs_r_le : medLineObservable plan r (t + 1) st.state v d ≤ 4 := by
      have h1 := hobs_le r le_rfl
      rw [reachable_replay (sc₀ n) r st.state hreach] at h1
      have h2 := medLineRef_le_two (m := t + 1) hn1 v d hd_aStar
      linarith
    have hsum_inv_le : (∑ w ∈ L, if IsOpenExceptLine v d (st.state.raw : Set Point) w then
          1 / ((plan.side : ℝ) * compensator (sc₀ n) r st.state w)
        else 0) ≤ ((1 / psiEffLower) / certifiedHarmonicLower) * 4 := by
      have hgam_ge : psiEffLower ≤
          medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode st.state) r :=
        hgam_lo r st.state hgp v hv d hd
      have hside_pos : (0 : ℝ) < plan.side := by rw [hplan_side]; exact_mod_cast hn1
      have hterm_le : ∀ w ∈ L, (if IsOpenExceptLine v d (st.state.raw : Set Point) w then
            1 / ((plan.side : ℝ) * compensator (sc₀ n) r st.state w)
          else 0) ≤
          ((1 / psiEffLower) / certifiedHarmonicLower) *
            ((medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode st.state) r / (plan.side : ℝ)) *
              (if IsOpenExceptLine v d (st.state.raw : Set Point) w then
                vertexHarmonicExcept plan st.state.raw r (t + 1) w d / compensator (sc₀ n) r st.state w
              else 0)) := by
        intro w hw
        by_cases ho : IsOpenExceptLine v d (st.state.raw : Set Point) w
        · rw [ite_eq_left ho, ite_eq_left ho]
          have hvw : detFromLine v d w = 0 := (Finset.mem_filter.mp hw).2
          have hlt : ∀ d' ∈ (shortDirections cutoff0).erase d, (lineSupport st.state.raw w d').card < 2 :=
            fun d' hd' => lineSupport_card_lt_two_of_isOpenExceptLine_med st.state.raw
              hd_aStar hd_gt ho hvw (Finset.mem_of_mem_erase hd')
          have hvh_ge : certifiedHarmonicLower ≤ vertexHarmonicExcept plan st.state.raw r (t + 1) w d :=
            (certified_vertexHarmonicExcept_bounds hcut_n (Nat.le_of_lt hrm) st.state w d hlt).1
          have hcomp_pos : 0 < compensator (sc₀ n) r st.state w := by
            have hss : (sc₀ n).shortSurvival r w = shortWeight plan r w := by
              rw [show sc₀ n = schedule plan from (NibbleMedLineGamma.schedule_certifiedPlan_eq n).symm,
                schedule_shortSurvival_eq]
            unfold compensator; rw [hss]
            exact mul_pos (shortWeight_pos plan r w) (hlong_p w)
          have hpsi_gam : 1 ≤ (1 / psiEffLower) *
              medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode st.state) r := by
            rw [one_div_mul_eq_div]
            exact (one_le_div psiEffLower_pos).mpr hgam_ge
          have hvh_div : 1 ≤ vertexHarmonicExcept plan st.state.raw r (t + 1) w d / certifiedHarmonicLower :=
            (one_le_div NibbleG3BitExposure.certifiedHarmonicLower_pos).mpr hvh_ge
          have hprod_ge : 1 ≤ ((1 / psiEffLower) *
              medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode st.state) r) *
              (vertexHarmonicExcept plan st.state.raw r (t + 1) w d / certifiedHarmonicLower) :=
            one_le_mul_of_one_le_of_one_le hpsi_gam hvh_div
          have hrew : ((1 / psiEffLower) / certifiedHarmonicLower) *
              ((medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode st.state) r / (plan.side : ℝ)) *
                (vertexHarmonicExcept plan st.state.raw r (t + 1) w d / compensator (sc₀ n) r st.state w)) =
              (((1 / psiEffLower) *
                medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode st.state) r) *
                (vertexHarmonicExcept plan st.state.raw r (t + 1) w d / certifiedHarmonicLower)) *
                (1 / ((plan.side : ℝ) * compensator (sc₀ n) r st.state w)) := by
            have hid : ∀ (e h ps s vh c : ℝ),
                e / h * (ps / s * (vh / c)) = (e * ps * (vh / h)) * (1 / (s * c)) :=
              fun _ _ _ _ _ _ => by ring
            exact hid _ _ _ _ _ _
          rw [hrew]
          exact le_mul_of_one_le_left (div_nonneg zero_le_one (mul_nonneg hside_pos.le hcomp_pos.le)) hprod_ge
        · rw [ite_eq_right ho, ite_eq_right ho, mul_zero, mul_zero]
      have hsum_obs : (∑ w ∈ L, if IsOpenExceptLine v d (st.state.raw : Set Point) w then
            1 / ((plan.side : ℝ) * compensator (sc₀ n) r st.state w)
          else 0) ≤
          ((1 / psiEffLower) / certifiedHarmonicLower) * medLineObservable plan r (t + 1) st.state v d := by
        refine (Finset.sum_le_sum hterm_le).trans_eq ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        unfold medLineObservable
        rw [NibbleMedLineGamma.schedule_certifiedPlan_eq n]
      exact hsum_obs.trans (mul_le_mul_of_nonneg_left hobs_r_le
        (div_nonneg (div_nonneg zero_le_one psiEffLower_pos.le) NibbleG3BitExposure.certifiedHarmonicLower_pos.le))
    have hfac_nn : 0 ≤ (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
        30 * wMaxConst + activeCodegConst) * (1 + Real.log (n : ℝ)) * plan.increment r := by
      have h1 : 0 ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst :=
        mul_nonneg (Nat.cast_nonneg _) wMaxConst_pos.le
      have h2 := activeDegConst_nonneg
      have h3 := wMaxConst_pos.le
      have h4 := activeCodegConst_nonneg
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hinc_nn
    have hrew_sum : (∑ w ∈ L, if IsOpenExceptLine v d (st.state.raw : Set Point) w then
          (certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))) *
            ((1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
              30 * wMaxConst + activeCodegConst) * (1 + Real.log (n : ℝ)) * plan.increment r)
        else 0) =
        (certifiedVertexCap / compStepRatio) *
          ((1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
            30 * wMaxConst + activeCodegConst) * (1 + Real.log (n : ℝ)) * plan.increment r) *
          (∑ w ∈ L, if IsOpenExceptLine v d (st.state.raw : Set Point) w then
            1 / ((plan.side : ℝ) * compensator (sc₀ n) r st.state w)
          else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases ho : IsOpenExceptLine v d (st.state.raw : Set Point) w
      · rw [ite_eq_left ho, ite_eq_left ho]
        have hid : ∀ (C r0 sc F : ℝ), C / (r0 * sc) * F = C / r0 * F * (1 / sc) :=
          fun _ _ _ _ => by ring
        exact hid _ _ _ _
      · rw [ite_eq_right ho, ite_eq_right ho, mul_zero]
    rw [hrew_sum]
    have hstep := mul_le_mul_of_nonneg_left hsum_inv_le
      (mul_nonneg (div_nonneg certifiedVertexCap_pos.le compStepRatio_pos.le) hfac_nn)
    refine hstep.trans_eq ?_
    unfold varPerRoundConstG3
    have hid : ∀ (a b c d1 d2 : ℝ), a * (c * d1 * d2) * (b * 4) = a * b * 4 * c * d1 * d2 :=
      fun _ _ _ _ _ => by ring
    exact hid _ _ _ _ _
  refine (Finset.sum_le_sum fun w hw => ?_).trans hsum_w_le
  by_cases ho : IsOpenExceptLine v d (st.state.raw : Set Point) w
  · rw [ite_eq_left ho, ite_eq_left ho]
    exact mul_le_mul_of_nonneg_left (hper_w w hw ho)
      (div_nonneg certifiedVertexCap_pos.le (mul_nonneg compStepRatio_pos.le
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r w) (hlong_p w).le))))
  · rw [ite_eq_right ho, ite_eq_right ho]

end NibbleG3Variation
