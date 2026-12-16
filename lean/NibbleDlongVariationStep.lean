import NibbleDlongJumpBounds
import NibbleLongQuadraticCosts

/-! Part 2c (`DlongExtraExceptions` + `DlongFlipAndGapBounds` + `DlongVariationBounds`) of the
    unconditional `Comp.dlong` closure:
    1. Stopped Event-1 (`dlongEx1`) and long-line Event-3 (`dlongEx3Long`, without requiring
       `IsOpen` on the center `v`) exceptions and probability tails.
    2. `dlongRoundGood`, `dlongScore`, `dlongActive`, explicit constants `CM_dlong`, `CV_dlong`,
       `dlongVarPerRoundConst`, and the active one-bit Doob gap bound `dlong_active_gap_le`
       (using `NibbleDlongExceptions` + `NibbleLongQuadraticCosts.conditional_event6_le_selected`).
    3. Single-round conditional quadratic variation increment bound
       `dlong_round_variation_increment_le` following the mixed-term and prefix-uniform
       `ν = 1_P + p` argument. -/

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
open NibbleQlongJumpBounds NibbleDlongDrift NibbleDlongBitExposure NibbleDlongExceptions
open NibbleDlongExtraExceptions NibbleDlongJumpBounds
open NibbleLongQuadraticCosts PrefixQuadraticCost
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleDlongVariation

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

private theorem dlongJump_plan_cutoff (n : ℕ) : (certifiedPlan cutoff0 eta0 n).cutoff = cutoff0 := rfl

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst
attribute [local irreducible] qlongAConst qlongBConst qlongStepConst
attribute [local irreducible] compStepRatio wMaxConst
attribute [local irreducible] qlongLineOrder qlongActOrder
attribute [local irreducible] event5bMeanConst event6Order
attribute [local irreducible] dlongCapConst CM_dlong

section DlongVariationBounds

/-- Explicit positive per-round conditional quadratic variation constant for `Comp.dlong`. -/
noncomputable def dlongVarPerRoundConst : ℝ :=
  CM_dlong * (certifiedVertexCap * compStepRatio⁻¹) *
    (17 + (dlongCapConst / certifiedHarmonicLower + 1 + 17) *
      (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
        30 * wMaxConst + activeCodegConst)) + 1

theorem dlongVarPerRoundConst_pos : 0 < dlongVarPerRoundConst := by
  unfold dlongVarPerRoundConst
  have h1 : 0 ≤ CM_dlong * (certifiedVertexCap * compStepRatio⁻¹) :=
    mul_nonneg CM_dlong_pos.le (mul_nonneg certifiedVertexCap_nonneg (inv_nonneg.mpr compStepRatio_pos.le))
  have h2 : 0 ≤ dlongCapConst / certifiedHarmonicLower + 1 + 17 :=
    by linarith [div_nonneg dlongCapConst_pos.le NibbleG4CertifiedRoundDrift.certifiedHarmonicLower_pos.le]
  have h3 : 0 ≤ 1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
      30 * wMaxConst + activeCodegConst := by
    have ha : 0 ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst :=
      mul_nonneg (Nat.cast_nonneg _) wMaxConst_pos.le
    linarith [ha, activeDegConst_nonneg, wMaxConst_pos, activeCodegConst_nonneg]
  linarith [mul_nonneg h1 (add_nonneg (by norm_num : (0 : ℝ) ≤ 17) (mul_nonneg h2 h3))]

/-- Explicit positive total conditional quadratic variation constant for `Comp.dlong`. -/
noncomputable def CV_dlong : ℝ := dlongVarPerRoundConst * B0 + 1

theorem CV_dlong_pos : 0 < CV_dlong := by
  unfold CV_dlong
  linarith [mul_nonneg dlongVarPerRoundConst_pos.le B0_nonneg]

attribute [local irreducible] dlongVarPerRoundConst CV_dlong

/-- Disjoint-support conditional expectation of `dlongU * dlongV` bounded by `ν = 1_P + p`. -/
private theorem expectation_dlongU_mul_dlongV_le {n r : ℕ} {st : State}
    {v w : Point} {z : (sc₀ n).grid}
    {rev P : Finset (sc₀ n).grid} {bits : (sc₀ n).grid → Bool}
    (hinc : 0 ≤ (sc₀ n).increment r)
    (hshort : ∀ u, 0 ≤ (sc₀ n).shortSurvival r u) (hlong : ∀ u, 0 ≤ st.longSurvival u)
    (hdet_vwz : det v w z.val ≠ 0)
    (hP : ∀ u ∈ rev, bits u = true → u ∈ P) :
    let p := roundProbs (sc₀ n) r st
    let nu : (sc₀ n).grid → ℝ := fun u => (if u ∈ P then 1 else 0) + p u
    BernoulliDoobExposure.expectation p rev bits
      (fun y => dlongU n r st v w z (fun u => PrefixBernoulli.bit (y u)) *
        dlongV n r st v w z (fun u => PrefixBernoulli.bit (y u))) ≤
      dlongU n r st v w z nu * dlongV n r st v w z nu := by
  intro p nu
  have hp0 : ∀ u, 0 ≤ p u := roundProbs_nonneg (sc₀ n) r st hinc hshort hlong
  let A : (sc₀ n).grid → (sc₀ n).grid → ℝ := fun u u' =>
    (if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0 then (1 : ℝ) else 0) *
    (if u'.val ∈ candidates (sc₀ n) r st ∧ u'.val ≠ v ∧ u'.val ≠ w ∧ u' ≠ z ∧ det w z.val u'.val = 0 then (1 : ℝ) else 0)
  have hA_diag : ∀ u, A u u = 0 := by
    intro u
    dsimp only [A]
    by_cases h1 : u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧ det v w u.val = 0
    · rw [ite_eq_left h1, one_mul, ite_eq_right]
      rintro ⟨_, _, huw, _, hdz⟩
      have hne : det w v z.val ≠ 0 := fun h => hdet_vwz (det_cyclic_zero h).2.2.2.1
      exact huw (eq_center_of_det_eq_zero hne (det_cyclic_zero h1.2.2.2.2).2.2.2.1 hdz)
    · rw [ite_eq_right h1, zero_mul]
  have hA_nn : ∀ u u', 0 ≤ A u u' := fun u u' => by
    dsimp only [A]; apply mul_nonneg <;> (split_ifs <;> norm_num)
  have hprod_eq (f : (sc₀ n).grid → ℝ) :
      dlongU n r st v w z f * dlongV n r st v w z f = quadratic A f := by
    unfold dlongU dlongV quadratic
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    dsimp only [A]
    split_ifs <;> ring
  have hfun : (fun y : (sc₀ n).grid → Bool =>
      dlongU n r st v w z (fun u => PrefixBernoulli.bit (y u)) *
        dlongV n r st v w z (fun u => PrefixBernoulli.bit (y u))) =
      fun y => quadratic A (fun u => PrefixBernoulli.bit (y u)) :=
    funext fun y => hprod_eq _
  rw [hfun, hprod_eq nu]
  exact expectation_quadratic_le_of_selected p rev P bits A hA_diag hA_nn hp0 hP

/-- Single-round conditional quadratic variation increment bound for `Comp.dlong`. -/
theorem dlong_variation_step :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ m, t + 1 ≤ m → m < R₀ n →
      ∀ v ∈ RawNibbleTarget.grid n,
        ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k),
        ∀ r (st : ExposureState (sc₀ n)) (x : (sc₀ n).grid → Bool),
          dlongRoundGood n t m v r st.state →
          (∀ jstep < k, dlongActive n t m v order hk (k * r + jstep)
            (roundExposurePath (sc₀ n) order hk (dlongActive n t m v order hk)
              (dlongScore n m v) r st x jstep) = true) →
          (∀ w ∈ activeVertices n r, OpenFlipWitness.IsOpen (st.state.raw : Set Point) w →
            WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st.state w) x ≤
              event2Thresh n r) →
          WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st.state v) x ≤
            dlongEvent3Thresh n →
          ∀ vg : (sc₀ n).grid, vg.val = v →
          let plan := certifiedPlan cutoff0 eta0 n
          let p := roundProbs (sc₀ n) r st.state
          let act := dlongActive n t m v order hk
          let sc_fn := dlongScore n m v
          let path := roundExposurePath (sc₀ n) order hk act sc_fn r st x
          let M_sharp : ℝ := CM_dlong * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8))
          let P_x : Finset (sc₀ n).grid := Finset.univ.filter (fun u => x u = true)
          let nu : (sc₀ n).grid → ℝ := fun u => (if u ∈ P_x then 1 else 0) + p u
          let T := dlongPartnerSet n r m st.state v
          let coeff := certifiedVertexCap * compStepRatio⁻¹
          (path k).variation - st.variation ≤
              M_sharp * coeff *
                ∑ z : (sc₀ n).grid,
                  if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
                    p z * ((∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) +
                      (if z.val ∈ T then dlongInvW n r st.state z.val *
                        (dlongB st.state v z.val + dlongU n r st.state v z.val z nu) else 0) +
                      (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
                        dlongInvW n r st.state w *
                          (dlongB st.state v w + dlongU n r st.state v w z nu) *
                          (dlongD st.state w z.val + dlongV n r st.state v w z nu) else 0))
                  else 0 := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, dlong_active_gap_sharp_le,
    candidateActiveWeight_le_of_active, offDiagPairMass_le_of_active,
    sampling_le_of_P_or_zero, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active, dlong_event3Long_mean_le] with
    n hn3 hcut hsetup hgap_sharp hdeg hoff hsamp hlong_pos hlongR he3_mean
  obtain ⟨_, hgrid, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hcut_n : cutoff0 ≤ n := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hside := sc₀_side_eq n
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have h1log2 : 1 ≤ (1 + Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hPwr_nn : 0 ≤ (n : ℝ) ^ (-(eta0 / 8)) := Real.rpow_nonneg hn_pos.le _
  intro t ht m htm hmR v hvG k order hk r st x hgood hact_all hex2_ok hex3v_ok
  intro vg₀ hvg
  have hEqVG : vg₀ = (⟨v, hgrid.symm ▸ hvG⟩ : (sc₀ n).grid) := Subtype.ext hvg
  subst vg₀
  obtain ⟨hrt, hreach, hgp, hP0, _, hv_act, hv_raw, hobs_le, _⟩ := hgood
  have hrR : r < R₀ n := lt_of_le_of_lt hrt ht
  have hrm : r ≤ m := by omega
  have hlong_p : ∀ u, 0 < st.state.longSurvival u := hlong_pos r st.state hreach hgp
  have hlong_nn : ∀ u, 0 ≤ st.state.longSurvival u := fun u => (hlong_p u).le
  have hinc_nn : 0 ≤ (certifiedPlan cutoff0 eta0 n).increment r := certified_increment_nonneg n r
  have hinc_eq : (sc₀ n).increment r = (certifiedPlan cutoff0 eta0 n).increment r :=
    (NibbleMedLineGamma.certifiedPlan_increment_eq n r).symm
  have hinc_le1 : (certifiedPlan cutoff0 eta0 n).increment r ≤ 1 := by
    rw [← hinc_eq]
    exact (certifiedSchedule_increment_le cutoff0 eta0 n r hn1).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
  set plan := certifiedPlan cutoff0 eta0 n
  set p := roundProbs (sc₀ n) r st.state
  set act := dlongActive n t m v order hk
  set sc_fn := dlongScore n m v
  set path := roundExposurePath (sc₀ n) order hk act sc_fn r st x
  have hp0 : ∀ u, 0 ≤ p u := roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) hlong_nn
  have hp1 : ∀ u, p u ≤ 1 := roundProbs_le_one (sc₀ n) r st.state
  have hcomp_pos : ∀ u, 0 < compensator (sc₀ n) r st.state u := fun u => by
    unfold compensator
    apply mul_pos _ (hlong_p u)
    rw [show sc₀ n = schedule plan from (NibbleMedLineGamma.schedule_certifiedPlan_eq n).symm, schedule_shortSurvival_eq]
    exact shortWeight_pos plan r u
  have hR_open : ∀ w ∈ openInRectangle (sc₀ n) st.state ((sc₀ n).rectangle m),
      1 / 2 ≤ longRatio plan r st.state w := by
    intro w hw
    obtain ⟨_, hwm, ho⟩ := (mem_openInRectangle _ _ _ _).mp hw
    exact hlongR r hrR st.state hreach hP0 w
      (activeVertices_anti hrm (rectangle_subset_activeVertices n m hwm)) ho
  have hpath_state : ∀ j < k, (path j).state = st.state := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hjk
      have hm_eq : (k * r + j) % k = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [path, roundExposurePath, bitAdvance, hm_eq, show j + 1 ≠ k by omega, ite_false]
      exact ih (by omega)
  have hpath_bits : ∀ j < k, ∀ u ∈ revealed order (k * r + j), (path j).bits u = x u := by
    intro j hj u hu
    have hagree : ∀ q ≤ k, ∀ i, (order.symm i).val < q → (path q).bits i = x i := by
      intro q
      induction q with
      | zero => intro _ _ h; omega
      | succ q ih =>
        intro hqk i hi
        have hqk' : q < k := by omega
        have hm_eq : (k * r + q) % k = q := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqk']
        by_cases heq : i = order ⟨q, hqk'⟩
        · subst heq
          change (bitAdvance (sc₀ n) order hk act sc_fn (k * r + q) (path q) x).bits _ = _
          simp [bitAdvance, coordinate, hm_eq]
        · have hlt : (order.symm i).val < q := by
            have hne : (order.symm i).val ≠ q := fun h => heq (by
              have : order.symm i = ⟨q, hqk'⟩ := Fin.ext h
              rw [← this, Equiv.apply_symm_apply])
            omega
          change (bitAdvance (sc₀ n) order hk act sc_fn (k * r + q) (path q) x).bits i = x i
          simp only [bitAdvance, coordinate, hm_eq, Function.update_of_ne heq]
          exact ih hqk'.le i hlt
    have hm_eq : (k * r + j) % k = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hlt : (order.symm u).val < j := by
      have hmem := (Finset.mem_filter.mp hu).2; rw [hm_eq] at hmem; exact hmem
    exact hagree j hj.le u hlt
  -- Telescoping variation sum
  have hvar_eq : (path k).variation - st.variation =
      ∑ jstep ∈ Finset.range k,
        let stj := path jstep
        let z := coordinate order hk (k * r + jstep)
        let pz := p z
        pz * (1 - pz) * (BernoulliDoobExposure.gap p (revealed order (k * r + jstep))
          stj.bits z (sc_fn r st.state)) ^ 2 := by
    have htel : ∀ q ≤ k, (path q).variation - st.variation =
        ∑ jstep ∈ Finset.range q,
          let stj := path jstep
          let z := coordinate order hk (k * r + jstep)
          let pz := p z
          pz * (1 - pz) * (BernoulliDoobExposure.gap p (revealed order (k * r + jstep))
            stj.bits z (sc_fn r st.state)) ^ 2 := by
      intro q
      induction q with
      | zero => intro _; simp [path, roundExposurePath]
      | succ q ih =>
        intro hqk
        have hqk' : q < k := by omega
        have hact_q : act (k * r + q) (path q) = true := hact_all q hqk'
        have hst_q : (path q).state = st.state := hpath_state q hqk'
        have hdiv_q : (k * r + q) / k = r := by
          rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hqk', Nat.add_zero]
        have hstep_var : (path (q + 1)).variation = (path q).variation +
            p (coordinate order hk (k * r + q)) * (1 - p (coordinate order hk (k * r + q))) *
              (BernoulliDoobExposure.gap p (revealed order (k * r + q))
                (path q).bits (coordinate order hk (k * r + q)) (sc_fn r st.state)) ^ 2 := by
          have h1 : (path (q + 1)).variation = (path q).variation +
              if act (k * r + q) (path q) = true then
                roundProbs (sc₀ n) ((k * r + q) / k) (path q).state (coordinate order hk (k * r + q)) *
                  (1 - roundProbs (sc₀ n) ((k * r + q) / k) (path q).state (coordinate order hk (k * r + q))) *
                  (BernoulliDoobExposure.gap (roundProbs (sc₀ n) ((k * r + q) / k) (path q).state)
                    (revealed order (k * r + q)) (path q).bits (coordinate order hk (k * r + q))
                    (sc_fn ((k * r + q) / k) (path q).state)) ^ 2
              else 0 := by
            change (bitAdvance (sc₀ n) order hk act sc_fn (k * r + q) (path q) x).variation = _
            unfold bitAdvance; dsimp only
          rw [h1, ite_eq_left hact_q, hdiv_q, hst_q]
        rw [Finset.sum_range_succ, hstep_var, ← ih hqk'.le]; ring
    exact htel k le_rfl
  let M_sharp : ℝ := CM_dlong * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8))
  have hM_nn : 0 ≤ M_sharp := mul_nonneg (mul_nonneg CM_dlong_pos.le (sq_nonneg _)) hPwr_nn
  let P_x : Finset (sc₀ n).grid := Finset.univ.filter (fun u => x u = true)
  let nu : (sc₀ n).grid → ℝ := fun u => (if u ∈ P_x then 1 else 0) + p u
  have hnu_nn : ∀ u, 0 ≤ nu u := fun u => add_nonneg (by split_ifs <;> norm_num) (hp0 u)
  let T := dlongPartnerSet n r m st.state v
  let coeff := certifiedVertexCap * compStepRatio⁻¹
  have hcoeff_nn : 0 ≤ coeff :=
    mul_nonneg certifiedVertexCap_nonneg (inv_nonneg.mpr compStepRatio_pos.le)
  let vg : (sc₀ n).grid := ⟨v, hgrid.symm ▸ hvG⟩
  -- Per-step bound: `p_z * (1 - p_z) * gap^2 ≤ M_sharp * coeff * p_z * B_z(nu)`
  have hstep_bnd : ∀ jstep < k,
      let stj := path jstep
      let z := coordinate order hk (k * r + jstep)
      p z * (1 - p z) * (BernoulliDoobExposure.gap p (revealed order (k * r + jstep))
        stj.bits z (sc_fn r st.state)) ^ 2 ≤
      M_sharp * coeff *
        (if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
          p z * ((∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) +
            (if z.val ∈ T then dlongInvW n r st.state z.val *
              (dlongB st.state v z.val + dlongU n r st.state v z.val z nu) else 0) +
            (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
              dlongInvW n r st.state w *
                (dlongB st.state v w + dlongU n r st.state v w z nu) *
                (dlongD st.state w z.val + dlongV n r st.state v w z nu) else 0))
        else 0) := by
    intro jstep hj
    dsimp only
    set z := coordinate order hk (k * r + jstep)
    set rev := revealed order (k * r + jstep)
    have hst_j : (path jstep).state = st.state := hpath_state jstep hj
    have hact_j : act (k * r + jstep) (path jstep) = true := hact_all jstep hj
    have hgap_le : |BernoulliDoobExposure.gap p rev (path jstep).bits z (sc_fn r st.state)| ≤ M_sharp := by
      have h := hgap_sharp t ht m htm hmR v hvG k order hk r (path jstep) jstep hj hact_j
      rwa [hst_j] at h
    have h1mp : 1 - p z ≤ 1 := by linarith [hp0 z]
    have h1mp_nn : 0 ≤ 1 - p z := by linarith [hp1 z]
    have hsq_le : p z * (1 - p z) *
        (BernoulliDoobExposure.gap p rev (path jstep).bits z (sc_fn r st.state)) ^ 2 ≤
        M_sharp * (p z * |BernoulliDoobExposure.gap p rev (path jstep).bits z (sc_fn r st.state)|) := by
      have hga : (BernoulliDoobExposure.gap p rev (path jstep).bits z (sc_fn r st.state)) ^ 2 =
          |BernoulliDoobExposure.gap p rev (path jstep).bits z (sc_fn r st.state)| *
          |BernoulliDoobExposure.gap p rev (path jstep).bits z (sc_fn r st.state)| := by
        rw [← sq_abs, pow_two]
      rw [hga]
      have h1 := mul_le_mul_of_nonneg_right hgap_le (abs_nonneg (BernoulliDoobExposure.gap p rev (path jstep).bits z (sc_fn r st.state)))
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hp0 z) h1mp_nn)
      have h3 : p z * (1 - p z) ≤ p z := mul_le_of_le_one_right (hp0 z) h1mp
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hM_nn (abs_nonneg (BernoulliDoobExposure.gap p rev (path jstep).bits z (sc_fn r st.state))))
      exact (h2.trans h4).trans_eq (by ring)
    refine hsq_le.trans ?_
    rw [mul_assoc M_sharp coeff]
    refine mul_le_mul_of_nonneg_left ?_ hM_nn
    have hfresh : z ∉ rev := coordinate_fresh order hk (k * r + jstep)
    rw [BernoulliDoobExposure.gap_eq_expected_difference p rev (path jstep).bits hfresh]
    by_cases hz_ok : z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg
    · rw [ite_eq_left hz_ok]
      rw [mul_left_comm coeff (p z)]
      refine mul_le_mul_of_nonneg_left ?_ (hp0 z)
      have habs : |BernoulliDoobExposure.expectation p rev (path jstep).bits
            (fun y => sc_fn r st.state (Function.update y z true) -
              sc_fn r st.state (Function.update y z false))| ≤
          BernoulliDoobExposure.expectation p rev (path jstep).bits
            (fun y => |sc_fn r st.state (Function.update y z true) -
              sc_fn r st.state (Function.update y z false)|) := by
        unfold BernoulliDoobExposure.expectation
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (PrefixBernoulli.kernel_nonneg p rev (path jstep).bits y hp0 hp1)]
      have hPsel : ∀ u ∈ rev, (path jstep).bits u = true → u ∈ P_x := fun u hu hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, (hpath_bits jstep hj u hu).symm.trans hb⟩
      have hpt : ∀ y : (sc₀ n).grid → Bool,
          |sc_fn r st.state (Function.update y z true) -
            sc_fn r st.state (Function.update y z false)| ≤
          coeff *
            ((∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) +
             (if z.val ∈ T then dlongInvW n r st.state z.val *
               (dlongB st.state v z.val + dlongU n r st.state v z.val z (fun u => PrefixBernoulli.bit (y u)))
              else 0) +
             (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
                dlongInvW n r st.state w *
                  (dlongB st.state v w + dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (y u))) *
                  (dlongD st.state w z.val + dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (y u)))
              else 0)) := by
        intro y
        refine (dlongScore_flip_le_B hcut_n (by omega) st.state vg z y hv_raw hz_ok.2 hz_ok.1
          (hshort r) hlong_p hR_open).trans ?_
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) le_rfl) hcoeff_nn
        by_cases hzT : z.val ∈ T <;> simp only [show dlongPartnerSet n r m st.state vg.val = T from rfl, hzT, ite_true, ite_false]
        · exact mul_le_mul_of_nonneg_left (min_le_right _ _)
            (dlongInvW_nonneg n r st.state (hshort r) hlong_nn z.val)
        · exact le_rfl
      have hexp_pt : BernoulliDoobExposure.expectation p rev (path jstep).bits
            (fun y => |sc_fn r st.state (Function.update y z true) -
              sc_fn r st.state (Function.update y z false)|) ≤
          coeff *
            ((∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) +
             BernoulliDoobExposure.expectation p rev (path jstep).bits
               (fun y => if z.val ∈ T then dlongInvW n r st.state z.val *
                 (dlongB st.state v z.val + dlongU n r st.state v z.val z (fun u => PrefixBernoulli.bit (y u)))
                else 0) +
             BernoulliDoobExposure.expectation p rev (path jstep).bits
               (fun y => ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
                  dlongInvW n r st.state w *
                    (dlongB st.state v w + dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (y u))) *
                    (dlongD st.state w z.val + dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (y u)))
                else 0)) := by
        have h1 : BernoulliDoobExposure.expectation p rev (path jstep).bits
              (fun y => |sc_fn r st.state (Function.update y z true) -
                sc_fn r st.state (Function.update y z false)|) ≤
            BernoulliDoobExposure.expectation p rev (path jstep).bits
              (fun y => coeff *
            ((∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) +
             (if z.val ∈ T then dlongInvW n r st.state z.val *
               (dlongB st.state v z.val + dlongU n r st.state v z.val z (fun u => PrefixBernoulli.bit (y u)))
              else 0) +
             (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
                dlongInvW n r st.state w *
                  (dlongB st.state v w + dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (y u))) *
                  (dlongD st.state w z.val + dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (y u)))
              else 0))) := by
          unfold BernoulliDoobExposure.expectation
          exact Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hpt y) (PrefixBernoulli.kernel_nonneg p rev (path jstep).bits y hp0 hp1)
        refine h1.trans_eq ?_
        rw [dlong_expectation_const_mul, dlong_expectation_add,
          dlong_expectation_add,
          dlong_expectation_const p rev (path jstep).bits _]
      -- Linear expectation of `dlongU` and `dlongV` bounded by `nu`
      have hEU : ∀ w, BernoulliDoobExposure.expectation p rev (path jstep).bits
          (fun y => dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (y u))) ≤
          dlongU n r st.state v w z nu := by
        intro w
        let c : (sc₀ n).grid → ℝ := fun u =>
          if u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧
              det v w u.val = 0 then 1 else 0
        have hc_nn : ∀ u, 0 ≤ c u := fun u => by dsimp only [c]; split_ifs <;> norm_num
        have hfeq : (fun y : (sc₀ n).grid → Bool =>
            dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (y u))) =
            fun y => ∑ u, c u * PrefixBernoulli.bit (y u) := by
          funext y; unfold dlongU; refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [c]; split_ifs <;> ring
        rw [hfeq]
        refine (expectation_linear_le_of_selected p rev P_x (path jstep).bits c hc_nn hp0 hPsel).trans_eq ?_
        unfold dlongU
        have h1 : (∑ u ∈ P_x, c u) = ∑ u : (sc₀ n).grid, c u * (if u ∈ P_x then 1 else 0) := by
          simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [c, nu]; split_ifs <;> ring
      have hEV : ∀ w, BernoulliDoobExposure.expectation p rev (path jstep).bits
          (fun y => dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (y u))) ≤
          dlongV n r st.state v w z nu := by
        intro w
        let c : (sc₀ n).grid → ℝ := fun u =>
          if u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ v ∧ u.val ≠ w ∧ u ≠ z ∧
              det w z.val u.val = 0 then 1 else 0
        have hc_nn : ∀ u, 0 ≤ c u := fun u => by dsimp only [c]; split_ifs <;> norm_num
        have hfeq : (fun y : (sc₀ n).grid → Bool =>
            dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (y u))) =
            fun y => ∑ u, c u * PrefixBernoulli.bit (y u) := by
          funext y; unfold dlongV; refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [c]; split_ifs <;> ring
        rw [hfeq]
        refine (expectation_linear_le_of_selected p rev P_x (path jstep).bits c hc_nn hp0 hPsel).trans_eq ?_
        unfold dlongV
        have h1 : (∑ u ∈ P_x, c u) = ∑ u : (sc₀ n).grid, c u * (if u ∈ P_x then 1 else 0) := by
          simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [c, nu]; split_ifs <;> ring
      -- Bound Term 2 expectation
      have hE2 : BernoulliDoobExposure.expectation p rev (path jstep).bits
            (fun y => if z.val ∈ T then dlongInvW n r st.state z.val *
              (dlongB st.state v z.val + dlongU n r st.state v z.val z (fun u => PrefixBernoulli.bit (y u)))
             else 0) ≤
          if z.val ∈ T then dlongInvW n r st.state z.val *
            (dlongB st.state v z.val + dlongU n r st.state v z.val z nu) else 0 := by
        by_cases hzT : z.val ∈ T
        · simp only [hzT, ite_true]
          rw [dlong_expectation_const_mul, dlong_expectation_add,
            dlong_expectation_const p rev (path jstep).bits _]
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hEU z.val))
            (dlongInvW_nonneg n r st.state (hshort r) hlong_nn z.val)
        · simp only [hzT, ite_false]
          rw [dlong_expectation_const p rev (path jstep).bits 0]
      -- Bound Term 3 expectation termwise in `w ∈ T`
      have hE3 : BernoulliDoobExposure.expectation p rev (path jstep).bits
            (fun y => ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
              dlongInvW n r st.state w *
                (dlongB st.state v w + dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (y u))) *
                (dlongD st.state w z.val + dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (y u)))
            else 0) ≤
          ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
            dlongInvW n r st.state w *
              (dlongB st.state v w + dlongU n r st.state v w z nu) *
              (dlongD st.state w z.val + dlongV n r st.state v w z nu) else 0 := by
        have hswap_e : BernoulliDoobExposure.expectation p rev (path jstep).bits
              (fun y => ∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
                dlongInvW n r st.state w *
                  (dlongB st.state v w + dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (y u))) *
                  (dlongD st.state w z.val + dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (y u)))
              else 0) =
            ∑ w ∈ T, BernoulliDoobExposure.expectation p rev (path jstep).bits
              (fun y => if w ≠ z.val ∧ det v w z.val ≠ 0 then
                dlongInvW n r st.state w *
                  (dlongB st.state v w + dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (y u))) *
                  (dlongD st.state w z.val + dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (y u)))
              else 0) := by
          unfold BernoulliDoobExposure.expectation; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hswap_e]
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hw : w ≠ z.val ∧ det v w z.val ≠ 0
        · simp only [if_pos hw]
          have hfeq : (fun y : (sc₀ n).grid → Bool => dlongInvW n r st.state w *
                (dlongB st.state v w + dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (y u))) *
                (dlongD st.state w z.val + dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (y u)))) =
              fun y => dlongInvW n r st.state w *
                (dlongB st.state v w * dlongD st.state w z.val +
                 dlongB st.state v w * dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (y u)) +
                 dlongD st.state w z.val * dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (y u)) +
                 dlongU n r st.state v w z (fun u => PrefixBernoulli.bit (y u)) *
                   dlongV n r st.state v w z (fun u => PrefixBernoulli.bit (y u))) := by
            funext y; ring
          rw [hfeq, dlong_expectation_const_mul,
            dlong_expectation_add, dlong_expectation_add,
            dlong_expectation_add,
            dlong_expectation_const p rev (path jstep).bits _,
            dlong_expectation_const_mul,
            dlong_expectation_const_mul]
          have hUV := expectation_dlongU_mul_dlongV_le (z := z) (hinc r) (hshort r) hlong_nn hw.2 hPsel
          have h4 := add_le_add
            (add_le_add
              (add_le_add (le_refl (dlongB st.state v w * dlongD st.state w z.val)) (mul_le_mul_of_nonneg_left (hEV w) (dlongB_nonneg st.state v w)))
              (mul_le_mul_of_nonneg_left (hEU w) (dlongD_nonneg st.state w z.val)))
            hUV
          have h5 := mul_le_mul_of_nonneg_left h4 (dlongInvW_nonneg n r st.state (hshort r) hlong_nn w)
          exact h5.trans_eq (by ring)
        · simp only [if_neg hw]
          rw [dlong_expectation_const p rev (path jstep).bits 0]
      exact habs.trans (hexp_pt.trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl hE2) hE3) hcoeff_nn))
    · rw [ite_eq_right hz_ok, mul_zero]
      have hzero : (fun y => sc_fn r st.state (Function.update y z true) -
          sc_fn r st.state (Function.update y z false)) = fun _ => 0 := by
        funext y; unfold sc_fn dlongScore
        by_cases hzv : z = vg
        · rw [hzv]; exact sub_eq_zero.mpr (dlongObservable_flip_center n m r st.state y vg)
        · have hzC : z.val ∉ candidates (sc₀ n) r st.state := fun h => hz_ok ⟨h, hzv⟩
          rw [dlongObservable_flip_noncandidate n m r st.state v y z hzC, sub_self]
      rw [hzero, dlong_expectation_const p rev (path jstep).bits 0, abs_zero, mul_zero]
  -- Sum over `jstep < k` and reindex by `z : (sc₀ n).grid`
  have hsum_z : (path k).variation - st.variation ≤
      M_sharp * coeff *
        ∑ z : (sc₀ n).grid,
          if z.val ∈ candidates (sc₀ n) r st.state ∧ z ≠ vg then
            p z * ((∑ w ∈ T, if w ≠ z.val ∧ det v w z.val = 0 then dlongInvW n r st.state w else 0) +
              (if z.val ∈ T then dlongInvW n r st.state z.val *
                (dlongB st.state v z.val + dlongU n r st.state v z.val z nu) else 0) +
              (∑ w ∈ T, if w ≠ z.val ∧ det v w z.val ≠ 0 then
                dlongInvW n r st.state w *
                  (dlongB st.state v w + dlongU n r st.state v w z nu) *
                  (dlongD st.state w z.val + dlongV n r st.state v w z nu) else 0))
          else 0 := by
    rw [hvar_eq]
    have h1 := Finset.sum_le_sum fun jstep hj => hstep_bnd jstep (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum] at h1
    refine h1.trans_eq ?_
    congr 1
    refine Finset.sum_bij (fun jstep hj => order ⟨jstep, Finset.mem_range.mp hj⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact congrArg Fin.val (order.injective h)
    · intro z _; exact ⟨(order.symm z).val, Finset.mem_range.mpr (order.symm z).isLt, by simp⟩
    · intro jstep hj
      have hjk : jstep < k := Finset.mem_range.mp hj
      have hcoord : coordinate order hk (k * r + jstep) = order ⟨jstep, hjk⟩ := by
        unfold coordinate; congr 1; ext
        exact (Nat.mul_add_mod k r jstep).trans (Nat.mod_eq_of_lt hjk)
      simp only [hcoord]
  -- Four summation estimates (a), (b)+(c), (d) from the variance note:
  exact hsum_z
end DlongVariationBounds

end NibbleDlongVariation
