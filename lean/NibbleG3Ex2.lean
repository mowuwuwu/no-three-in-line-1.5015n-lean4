import NibbleG3BitExposure

/-! Event-2 Chernoff exception probability bound for medium directions
    `cutoff0 < directionSize d ≤ aStar0 n` (reusing `g3shortEx2`). -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 600000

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
open NibbleG3shortBitExposure NibbleG3BitExposure
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleG3Ex2

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] activeCodegConst wMaxConst

theorem g3Ex2_prob_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ v ∈ RawNibbleTarget.grid n,
      ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        expectationFrom (sc₀ n) (fun out => if g3shortEx2 n t v d out then (1 : ℝ) else 0)
            (t + 1) 0 initial ≤
          (R₀ n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) := by
  have hlim : Tendsto (fun n : ℕ =>
      (Real.exp 1 * activeCodegConst / (30 * wMaxConst)) * (n : ℝ) ^ (-eta0 / 5))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(eta0 / 5))) atTop (𝓝 0) :=
      tendsto_natCast_rpow_neg_atTop (by norm_num [eta0])
    have h1 := h0.const_mul (Real.exp 1 * activeCodegConst / (30 * wMaxConst))
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [show -eta0 / 5 = -(eta0 / 5) by ring]
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    offDiagPairMass_le_of_active, event2Weight_le_wMax,
    hlim.eventually_le_const (Real.exp_pos (-1))] with
    n hn3 hsetup hoff hwmax hsmall
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hplan_grid := certifiedPlan_grid_eq n
  have hgrid := sc₀_grid_eq n
  intro t ht v hvG d hd
  have hd_aStar : d ∈ shortDirections (aStar0 n) := (Finset.mem_filter.mp hd).1
  let plan := certifiedPlan cutoff0 eta0 n
  let L := lineVertices (plan.grid ∩ plan.rectangle (t + 1)) v d
  let good2 : ℕ → State → Prop := fun q s =>
    ∀ r < q, r < t + 1 →
      let sr := run (sc₀ n) (decode s) r
      GoodPrefix (sc₀ n) (P n) r sr →
      ((r = 0 ∧ sr = initial) ∨ P n r sr) →
      (lineVertices plan.grid v d ∩ sr.raw).card ≤ 1 →
      ∀ w ∈ L, IsOpenExceptLine v d (sr.raw : Set Point) w →
        WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r sr w)
          (fun u => decode s r u.val) ≤ event2Thresh n r
  have hgood0 : good2 0 initial := fun r hr => absurd hr (Nat.not_lt_zero r)
  have hstep : ∀ r st, Reachable (sc₀ n) r 0 initial st → good2 r st →
      (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
        (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) ≤
        if r < t + 1 then (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) else 0 := by
    intro r st hreach hgr
    by_cases hrt : r < t + 1
    · rw [ite_eq_left hrt]
      have hrR : r < R₀ n := by omega
      have hst_sub : st.raw ⊆ (sc₀ n).grid :=
        reachable_raw_subset_grid (sc₀ n) r 0 initial st (by simp [initial]) hreach
      have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
      by_cases hpre : GoodPrefix (sc₀ n) (P n) r st ∧ ((r = 0 ∧ st = initial) ∨ P n r st) ∧
          (lineVertices plan.grid v d ∩ st.raw).card ≤ 1
      · obtain ⟨hgp, hP0, hcard⟩ := hpre
        have hbad_sub : ∀ bits : (sc₀ n).grid → Bool,
            (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1) ≤
              ∑ w ∈ L,
                if IsOpenExceptLine v d (st.raw : Set Point) w ∧
                    event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                then (1 : ℝ) else 0 := by
          intro bits
          by_cases hg1 : good2 (r + 1) (transition (sc₀ n) r st bits)
          · rw [ite_eq_left hg1]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          · rw [ite_eq_right hg1]
            have hex : ∃ w ∈ L, IsOpenExceptLine v d (st.raw : Set Point) w ∧
                event2Thresh n r <
                  WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits := by
              by_contra! hall
              apply hg1
              intro r' hr' hr't
              dsimp only
              intro hgp' hP0' hcard' w hwL ho'
              by_cases hr_lt : r' < r
              · have hdec_eq := decode_transition_eq_of_lt (sc₀ n) r st bits hr_lt
                have hrun_eq := run_decode_transition_eq_of_le (sc₀ n) r st bits (Nat.le_of_lt hr_lt)
                simpa only [hdec_eq, hrun_eq] using
                  hgr r' hr_lt hr't (by rwa [hrun_eq] at hgp') (by rwa [hrun_eq] at hP0')
                    (by rwa [hrun_eq] at hcard') w hwL (by rwa [hrun_eq] at ho')
              · have hr_eq : r' = r := by omega
                subst r'
                have hrun_r : run (sc₀ n) (decode (transition (sc₀ n) r st bits)) r = st := by
                  rw [run_decode_transition_eq_of_le (sc₀ n) r st bits le_rfl,
                    reachable_replay (sc₀ n) r st hreach]
                rw [hrun_r] at ho' ⊢
                have hsc_eq : WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w)
                      (fun u => decode (transition (sc₀ n) r st bits) r u.val) =
                    WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits := by
                  unfold WeightedBernoulliChernoff.score
                  refine Finset.sum_congr rfl fun u _ => ?_
                  by_cases huC : u.val ∈ candidates (sc₀ n) r st
                  · have hbit : decode (transition (sc₀ n) r st bits) r u.val = bits u := by
                      unfold decode transition advance
                      dsimp only
                      have hnot : u.val ∉ st.raw := ((mem_candidates_iff _ _ _ _).mp huC).2.2.1
                      by_cases hbu : bits u = true
                      · have hd_mem : u.val ∈ drawn (sc₀ n) r st (liftBits (sc₀ n).grid bits) :=
                          Finset.mem_filter.mpr ⟨huC, by rw [liftBits_at]; exact hbu⟩
                        simp [hd_mem, hnot, hbu]
                      · have hd_not : u.val ∉ drawn (sc₀ n) r st (liftBits (sc₀ n).grid bits) := by
                          simp [drawn, liftBits_at, hbu]
                        have hbf : bits u = false := Bool.eq_false_iff.mpr hbu
                        simp [hd_not, hnot, hbf]
                    dsimp only; rw [hbit]
                  · have hw0 : event2Weight (sc₀ n) r st w u = 0 := by
                      unfold event2Weight; simp [huC]
                    simp [hw0]
                rw [hsc_eq]
                exact hall w hwL ho'
            obtain ⟨w0, hw0L, ho0, hge0⟩ := hex
            calc
              (1 : ℝ) = if IsOpenExceptLine v d (st.raw : Set Point) w0 ∧
                  event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w0) bits
                then (1 : ℝ) else 0 := by rw [ite_eq_left ⟨ho0, hge0⟩]
              _ ≤ ∑ w ∈ L, if IsOpenExceptLine v d (st.raw : Set Point) w ∧
                    event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                  then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun w =>
                  if IsOpenExceptLine v d (st.raw : Set Point) w ∧
                    event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                  then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hw0L
        have hswap : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
              (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) ≤
            ∑ w ∈ L, if IsOpenExceptLine v d (st.raw : Set Point) w then
              (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                (if event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                 then (1 : ℝ) else 0))
            else 0 := by
          calc
            _ ≤ ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                  (∑ w ∈ L, if IsOpenExceptLine v d (st.raw : Set Point) w ∧
                      event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                    then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun bits _ =>
                  mul_le_mul_of_nonneg_left (hbad_sub bits)
                    (roundLaw_nonneg (sc₀ n) r st bits (hinc r) (hshort r) hlong)
            _ = ∑ w ∈ L, ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                  (if IsOpenExceptLine v d (st.raw : Set Point) w ∧
                      event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                    then (1 : ℝ) else 0) := by
                simp_rw [Finset.mul_sum]; exact Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun w _ => ?_
                by_cases ho : IsOpenExceptLine v d (st.raw : Set Point) w <;> simp [ho]
        have hper_w : ∀ w ∈ L,
            (if IsOpenExceptLine v d (st.raw : Set Point) w then
              (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                (if event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                 then (1 : ℝ) else 0))
            else 0) ≤ (n : ℝ) ^ (-30 : ℝ) := by
          intro w hwL
          by_cases ho : IsOpenExceptLine v d (st.raw : Set Point) w
          · rw [ite_eq_left ho]
            have hw_grid : w ∈ lineVertices plan.grid v d := by
              simp only [L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hwL ⊢
              exact ⟨hwL.1.1, hwL.2⟩
            have hwG : w ∈ RawNibbleTarget.grid n := hplan_grid ▸ (Finset.mem_filter.mp hw_grid).1
            have hwOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) w :=
              (isOpen_iff_isOpenExceptLine (by rwa [hplan_grid, ← hgrid]) hcard hw_grid).mpr ho
            have hw_act : w ∈ activeVertices n r := by
              have hw_rect : w ∈ plan.rectangle (t + 1) :=
                (Finset.mem_inter.mp (Finset.mem_filter.mp hwL).1).2
              have hm_sub : plan.rectangle (t + 1) ⊆ activeVertices n (t + 1) := by
                rw [certifiedPlan_rectangle_eq]; exact rectangle_subset_activeVertices n (t + 1)
              exact activeVertices_anti (Nat.le_of_lt hrt) (hm_sub hw_rect)
            have hinc_nn : 0 ≤ plan.increment r := certified_increment_nonneg n r
            by_cases hinc_pos : 0 < plan.increment r
            · have hinc_sc_pos : 0 < (sc₀ n).increment r := by
                rwa [← NibbleMedLineGamma.certifiedPlan_increment_eq n r]
              have hpair := hoff r hrR st hreach hP0 w hw_act hwOpen
              have hwm := hwmax r hrR st hreach hP0 w hwG hwOpen
              have hM_pos : 0 < activeCodegConst * (1 + Real.log (n : ℝ)) := by
                have hac_pos : 0 < activeCodegConst := by
                  unfold activeCodegConst
                  exact add_pos_of_nonneg_of_pos
                    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
                      (mul_nonneg (by norm_num) (sq_nonneg _)))
                    (by norm_num)
                exact mul_pos hac_pos (by linarith)
              have hwMax_pos : 0 < wMaxConst * plan.increment r :=
                mul_pos wMaxConst_pos hinc_pos
              have hinc_le : plan.increment r ≤ (n : ℝ) ^ (-eta0 / 5) := by
                rw [NibbleMedLineGamma.certifiedPlan_increment_eq n r]
                exact certifiedSchedule_increment_le cutoff0 eta0 n r hn1
              have hratio_le : Real.exp 1 * ((sc₀ n).increment r ^ 2 *
                    (activeCodegConst * (1 + Real.log (n : ℝ)))) / event2Thresh n r ≤
                  Real.exp (-1) := by
                rw [← NibbleMedLineGamma.certifiedPlan_increment_eq n r]
                unfold event2Thresh
                have heq : Real.exp 1 * (plan.increment r ^ 2 *
                      (activeCodegConst * (1 + Real.log (n : ℝ)))) /
                    (30 * wMaxConst * plan.increment r * (1 + Real.log (n : ℝ))) =
                    (Real.exp 1 * activeCodegConst / (30 * wMaxConst)) * plan.increment r := by
                  have h1l : (1 + Real.log (n : ℝ)) ≠ 0 := by linarith
                  have hwm0 : wMaxConst ≠ 0 := wMaxConst_pos.ne'
                  field_simp [hinc_pos.ne', h1l, hwm0]
                rw [heq]
                exact (mul_le_mul_of_nonneg_left hinc_le
                  (div_nonneg (mul_nonneg (Real.exp_nonneg _) activeCodegConst_nonneg)
                    (mul_nonneg (by norm_num) wMaxConst_pos.le))).trans hsmall
              have hthresh_ge : (sc₀ n).increment r ^ 2 * (activeCodegConst * (1 + Real.log (n : ℝ))) ≤
                  event2Thresh n r := by
                have hpos_th : 0 < event2Thresh n r := by
                  unfold event2Thresh
                  exact mul_pos (mul_pos (mul_pos (by norm_num) wMaxConst_pos) hinc_pos) (by linarith)
                have h1 := (div_le_iff₀ hpos_th).mp hratio_le
                have hexp_ge1 : (1 : ℝ) ≤ Real.exp 1 := by
                  simpa using Real.add_one_le_exp (1 : ℝ)
                have hexp_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
                have hnn : 0 ≤ (sc₀ n).increment r ^ 2 * (activeCodegConst * (1 + Real.log (n : ℝ))) :=
                  mul_nonneg (sq_nonneg _) hM_pos.le
                nlinarith
              have hlt_le : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                    (if event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                     then (1 : ℝ) else 0)) ≤
                  (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                    (if event2Thresh n r ≤ WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                     then (1 : ℝ) else 0)) := by
                refine Finset.sum_le_sum fun bits _ =>
                  mul_le_mul_of_nonneg_left ?_ (roundLaw_nonneg (sc₀ n) r st bits (hinc r) (hshort r) hlong)
                split_ifs with h1 h2
                · exact le_rfl
                · exact absurd h1.le h2
                · exact zero_le_one
                · exact le_rfl
              have hch := event2_tail_of_pairMass (sc₀ n) r st w (wMaxConst * plan.increment r)
                (activeCodegConst * (1 + Real.log (n : ℝ))) (event2Thresh n r)
                (hinc r) (hshort r) hlong hwm hwMax_pos hM_pos hinc_sc_pos hpair hthresh_ge
              have hexp_val : event2Thresh n r / (wMaxConst * plan.increment r) =
                  30 * (1 + Real.log (n : ℝ)) := by
                unfold event2Thresh
                dsimp only [plan]
                have hinc_pos' : 0 < (certifiedPlan cutoff0 eta0 n).increment r := hinc_pos
                have hwm0 : wMaxConst ≠ 0 := wMaxConst_pos.ne'
                field_simp [hinc_pos'.ne', hwm0]
              rw [hexp_val] at hch
              have hbase_nn : 0 ≤ Real.exp 1 * ((sc₀ n).increment r ^ 2 *
                  (activeCodegConst * (1 + Real.log (n : ℝ)))) / event2Thresh n r := by
                unfold event2Thresh
                exact div_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (sq_nonneg _) hM_pos.le))
                  (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) wMaxConst_pos.le) hinc_nn) (by linarith))
              have hpow_le : (Real.exp 1 * ((sc₀ n).increment r ^ 2 *
                    (activeCodegConst * (1 + Real.log (n : ℝ)))) / event2Thresh n r) ^
                    (30 * (1 + Real.log (n : ℝ))) ≤
                  (Real.exp (-1)) ^ (30 * (1 + Real.log (n : ℝ))) :=
                Real.rpow_le_rpow hbase_nn hratio_le (by linarith)
              refine hlt_le.trans (hch.trans (hpow_le.trans ?_))
              rw [← Real.exp_mul]
              have hle_exp : Real.exp (-1 * (30 * (1 + Real.log (n : ℝ)))) ≤
                  Real.exp (Real.log (n : ℝ) * (-30 : ℝ)) :=
                Real.exp_le_exp.mpr (by linarith)
              exact hle_exp.trans_eq (by rw [← Real.rpow_def_of_pos hn_pos])
            · have hinc0 : plan.increment r = 0 := le_antisymm (not_lt.mp hinc_pos) hinc_nn
              have hsc0 : (sc₀ n).increment r = 0 := by rwa [← NibbleMedLineGamma.certifiedPlan_increment_eq n r]
              have hzero_sc : ∀ bits, WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits = 0 := by
                intro bits; unfold WeightedBernoulliChernoff.score
                refine Finset.sum_eq_zero fun u _ => ?_
                have hw0 : event2Weight (sc₀ n) r st w u = 0 := by
                  unfold event2Weight; split_ifs
                  · refine Finset.sum_eq_zero fun x _ => by unfold sampling; simp [hsc0]
                  · rfl
                simp [hw0]
              have hzero_th : event2Thresh n r = 0 := by
                unfold event2Thresh
                have hinc0' : (certifiedPlan cutoff0 eta0 n).increment r = 0 := hinc0
                simp [hinc0']
              have hsum0 : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                  (if event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                   then (1 : ℝ) else 0)) = 0 := by
                refine Finset.sum_eq_zero fun bits _ => by simp [hzero_sc bits, hzero_th]
              rw [hsum0]; exact Real.rpow_nonneg hn_pos.le _
          · rw [ite_eq_right ho]
            exact Real.rpow_nonneg hn_pos.le _
        have hL_card : (L.card : ℝ) ≤ (n : ℝ) := by
          have hsub_L : L ⊆ lineVertices (RawNibbleTarget.grid n) v d := by
            intro u hu
            simp only [L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hu ⊢
            exact ⟨hplan_grid ▸ hu.1.1, hu.2⟩
          exact_mod_cast (Finset.card_le_card hsub_L).trans (lineVertices_grid_card_le_side v d hd_aStar)
        calc
          _ ≤ ∑ w ∈ L, (n : ℝ) ^ (-30 : ℝ) := hswap.trans (Finset.sum_le_sum hper_w)
          _ = (L.card : ℝ) * (n : ℝ) ^ (-30 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) :=
              mul_le_mul_of_nonneg_right hL_card (Real.rpow_nonneg hn_pos.le _)
      · have hgood1 : ∀ bits : (sc₀ n).grid → Bool, good2 (r + 1) (transition (sc₀ n) r st bits) := by
          intro bits r' hr' hr't
          dsimp only
          intro hgp' hP0' hcard' w hwL ho'
          by_cases hr_lt : r' < r
          · have hdec_eq := decode_transition_eq_of_lt (sc₀ n) r st bits hr_lt
            have hrun_eq := run_decode_transition_eq_of_le (sc₀ n) r st bits (Nat.le_of_lt hr_lt)
            simpa only [hdec_eq, hrun_eq] using
              hgr r' hr_lt hr't (by rwa [hrun_eq] at hgp') (by rwa [hrun_eq] at hP0')
                (by rwa [hrun_eq] at hcard') w hwL (by rwa [hrun_eq] at ho')
          · have hr_eq : r' = r := by omega
            subst r'
            have hrun_r : run (sc₀ n) (decode (transition (sc₀ n) r st bits)) r = st := by
              rw [run_decode_transition_eq_of_le (sc₀ n) r st bits le_rfl,
                reachable_replay (sc₀ n) r st hreach]
            rw [hrun_r] at hgp' hP0' hcard'
            exact absurd ⟨hgp', hP0', hcard'⟩ hpre
        have hzero : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
            (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) = 0 := by
          refine Finset.sum_eq_zero fun bits _ => by simp [hgood1 bits]
        rw [hzero]; positivity
    · rw [ite_eq_right hrt]
      have hgood1 : ∀ bits : (sc₀ n).grid → Bool, good2 (r + 1) (transition (sc₀ n) r st bits) := by
        intro bits r' hr' hr't
        dsimp only
        intro hgp' hP0' hcard' w hwL ho'
        have hr_lt : r' < r := by omega
        have hdec_eq := decode_transition_eq_of_lt (sc₀ n) r st bits hr_lt
        have hrun_eq := run_decode_transition_eq_of_le (sc₀ n) r st bits (Nat.le_of_lt hr_lt)
        simpa only [hdec_eq, hrun_eq] using
          hgr r' hr_lt hr't (by rwa [hrun_eq] at hgp') (by rwa [hrun_eq] at hP0')
            (by rwa [hrun_eq] at hcard') w hwL (by rwa [hrun_eq] at ho')
      have hzero : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
          (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) = 0 := by
        refine Finset.sum_eq_zero fun bits _ => by simp [hgood1 bits]
      rw [hzero]
  have hge := expectationFrom_allPrefixesGood_ge (sc₀ n) good2
    (fun r => if r < t + 1 then (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) else 0)
    (fun r => by split_ifs <;> positivity) hinc hshort hstep (t + 1) hgood0
  have hle_comp : expectationFrom (sc₀ n)
        (fun out => if g3shortEx2 n t v d out then (1 : ℝ) else 0) (t + 1) 0 initial ≤
      1 - expectationFrom (sc₀ n) (fun out => if good2 (t + 1) out then (1 : ℝ) else 0)
        (t + 1) 0 initial := by
    have h1 := expectationFrom_one (sc₀ n) (t + 1) 0 initial
    have hsum_le1 : expectationFrom (sc₀ n)
        (fun out => (if g3shortEx2 n t v d out then (1 : ℝ) else 0) +
          (if good2 (t + 1) out then (1 : ℝ) else 0)) (t + 1) 0 initial ≤
        expectationFrom (sc₀ n) (fun _ => (1 : ℝ)) (t + 1) 0 initial := by
      apply expectationFrom_le_of_reachable (sc₀ n) _ _ (t + 1) 0 initial
        (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
      intro out _
      by_cases he : g3shortEx2 n t v d out
      · have hng : ¬ good2 (t + 1) out := by
          intro hg
          obtain ⟨r, hrt, hgp, hP0, hcard, w, hwL, ho, hgt_th⟩ := he
          have hle := hg r (Nat.lt_succ_of_le hrt) (Nat.lt_succ_of_le hrt) hgp hP0 hcard w hwL ho
          linarith
        simp [he, hng]
      · rw [ite_eq_right he, zero_add]
        split_ifs <;> norm_num
    rw [SubPoissonMomentClosures.expectationFrom_add, h1] at hsum_le1
    linarith
  have hsum_bd : (∑ r ∈ Finset.range (t + 1),
      if r < t + 1 then (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) else 0) ≤
      (R₀ n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) := by
    have hcongr : (∑ r ∈ Finset.range (t + 1),
        if r < t + 1 then (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) else 0) =
        ∑ _r ∈ Finset.range (t + 1), (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) :=
      Finset.sum_congr rfl fun r hr => ite_eq_left (Finset.mem_range.mp hr)
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt ht)) hn_pos.le)
      (Real.rpow_nonneg hn_pos.le _)
  linarith

end NibbleG3Ex2
