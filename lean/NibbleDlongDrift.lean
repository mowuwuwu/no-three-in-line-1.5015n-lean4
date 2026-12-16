import NibbleQlongAssembly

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

namespace NibbleDlongDrift

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

private theorem dlongPlan_cutoff (n : ℕ) : (certifiedPlan cutoff0 eta0 n).cutoff = cutoff0 := rfl

private theorem dlongSchedule_grid (plan : Plan) : (schedule plan).grid = plan.grid := rfl
private theorem dlongSchedule_side (plan : Plan) : (schedule plan).side = plan.side := rfl
private theorem dlongSchedule_increment (plan : Plan) (r : ℕ) :
    (schedule plan).increment r = plan.increment r := rfl
private theorem dlongSchedule_rectangle (plan : Plan) (r : ℕ) :
    (schedule plan).rectangle r = plan.rectangle r := rfl

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst
attribute [local irreducible] qlongAConst qlongBConst qlongStepConst
attribute [local irreducible] compStepRatio wMaxConst
attribute [local irreducible] qlongLineOrder qlongActOrder




/-- Leave-one-out long-neighborhood weight with the target rectangle held fixed. -/
noncomputable def dlongObservable (n m r : ℕ) (st : State) (v : Point) : ℝ :=
  leaveOutLongWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) r m st v ((sc₀ n).rectangle m)

/-- Deterministic accumulated load through round `r` on the final rectangle. -/
noncomputable def dlongTarget (n m r : ℕ) (v : Point) : ℝ :=
  discreteLongNeighborhoodAt (certifiedPlan cutoff0 eta0 n) (aStar0 n) v r m

theorem dlongObservable_initial (n m : ℕ) (v : Point) :
    dlongObservable n m 0 initial v = 0 :=
  leaveOutLongWeight_initial _ _ _ _ _

theorem dlongTarget_initial (n m : ℕ) (v : Point) :
    dlongTarget n m 0 v = 0 :=
  discreteLongNeighborhoodAt_zero _ _ _ _

theorem dlongTarget_succ (n m r : ℕ) (v : Point) :
    dlongTarget n m (r + 1) v = dlongTarget n m r v +
      (certifiedPlan cutoff0 eta0 n).increment r *
        discreteLongPairWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) v r m :=
  discreteLongNeighborhoodAt_succ _ _ _ _ _

theorem dlongTarget_nonneg (n m r : ℕ) (v : Point) : 0 ≤ dlongTarget n m r v := by
  unfold dlongTarget discreteLongNeighborhoodAt
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun i _ =>
    div_nonneg (mul_nonneg (certified_increment_nonneg n i) (Nat.cast_nonneg _)) (sq_nonneg _)

private theorem activeLongNeighborhood_terminal_subset (n m : ℕ) (st : State) (v : Point) :
    activeLongNeighborhood (sc₀ n) m st (aStar0 n) v ((sc₀ n).rectangle m) ⊆
      candidates (sc₀ n) m st := by
  intro w hw
  obtain ⟨hg, hr, ho⟩ := (mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw).1
  exact (mem_candidates_iff _ _ _ _).mpr ⟨hg, hr, ho⟩

theorem longNeighborhoodWeight_eq_zero_of_center_raw (n m : ℕ) (st : State) (v : Point)
    (hv : v ∈ st.raw) :
    longNeighborhoodWeight (sc₀ n) m st (aStar0 n) v = 0 := by
  have hempty : activeLongNeighborhood (sc₀ n) m st (aStar0 n) v ((sc₀ n).rectangle m) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨_, _, _, hc⟩ := Finset.mem_filter.mp hw
    obtain ⟨z, hz⟩ : (witnesses st v w).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hzraw, hzv, hdet⟩ := Finset.mem_filter.mp hz
    have hop := ((mem_candidates_iff _ _ _ _).mp (activeLongNeighborhood_terminal_subset n m st v hw)).2.2
    apply hop.2 v hv z hzraw hzv.symm
    unfold det at hdet ⊢
    linear_combination -hdet
  simp [longNeighborhoodWeight, hempty, hittingWeight, eligible]

theorem dlongObservable_terminal (n m : ℕ) (st : State) (v : Point) (hv : v ∉ st.raw) :
    dlongObservable n m m st v = longNeighborhoodWeight (sc₀ n) m st (aStar0 n) v := by
  unfold dlongObservable
  rw [leaveOutLongWeight_terminal _ _ _ _ _ _ hv, NibbleMedLineGamma.schedule_certifiedPlan_eq n]
  unfold longNeighborhoodWeight hittingWeight eligible
  rw [Finset.inter_eq_right.mpr (activeLongNeighborhood_terminal_subset n m st v)]

theorem dlongObservable_advance_congr (n m r : ℕ) (st : State) (v : Point)
    (x y : Point → Bool) (hxy : ∀ w ≠ v, x w = y w) :
    dlongObservable n m (r + 1) (advance (sc₀ n) r st x) v =
      dlongObservable n m (r + 1) (advance (sc₀ n) r st y) v := by
  unfold dlongObservable
  simpa only [NibbleMedLineGamma.schedule_certifiedPlan_eq n] using
    leaveOutLongWeight_advance_congr (certifiedPlan cutoff0 eta0 n) (aStar0 n) r m st
      v ((sc₀ n).rectangle m) x y hxy

/-- The checked Qlong deviation supplies the additive error on the deterministic
increment. The initial pair weight agrees with the deterministic count. -/
theorem dlong_pair_increment_le {n m r : ℕ} {st : State} {v : Point}
    (hrm : r ≤ m) (hm : m < R₀ n) (hv : v ∈ activeVertices n r)
    (hP : (r = 0 ∧ st = initial) ∨ P n r st) :
    (certifiedPlan cutoff0 eta0 n).increment r *
      twoHorizonLongWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) r r m st v r m ≤
        dlongTarget n m (r + 1) v - dlongTarget n m r v +
          (certifiedPlan cutoff0 eta0 n).increment r * (n : ℝ) ^ (-(eta0 / 18)) := by
  rw [dlongTarget_succ]
  have hinc := certified_increment_nonneg n r
  have he := Real.rpow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (-(eta0 / 18))
  have hp : twoHorizonLongWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) r r m st v r m ≤
      discreteLongPairWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) v r m +
        (n : ℝ) ^ (-(eta0 / 18)) := by
    rcases hP with ⟨rfl, rfl⟩ | hP
    · rw [twoHorizonLongWeight_initial]
      exact le_add_of_nonneg_right he
    · have h := P_qlong hP v hv r m m le_rfl hrm hrm (hrm.trans_lt hm) hm hm
      exact (sub_le_iff_le_add.mp ((le_abs_self _).trans h)).trans_eq (add_comm _ _)
  have h := mul_le_mul_of_nonneg_left hp hinc
  rw [mul_add] at h
  linarith only [h]

/-- A uniform power error multiplied by the round increment can be absorbed
into one quarter of the final tolerance. -/
theorem accumulated_dlong_drift_le_quarter (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ drift : ℕ → ℝ,
      (∀ r < m, drift r ≤
        (certifiedPlan cutoff0 eta0 n).increment r * (C * (n : ℝ) ^ (-(eta0 / 18)))) →
      (∑ r ∈ Finset.range m, drift r) ≤ (1 / 4) * (n : ℝ) ^ (-(eta0 / 20)) := by
  have hlim : Tendsto (fun n : ℕ => (B0 * C) * (n : ℝ) ^ (-(eta0 / 180))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_natCast_rpow_neg_atTop (c := eta0 / 180) (by norm_num [eta0])).const_mul (B0 * C)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hn hsmall
  intro m drift h
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : ∑ r ∈ Finset.range m, (certifiedPlan cutoff0 eta0 n).increment r ≤ B0 := by
    simpa only [NibbleMedLineGamma.certifiedPlan_increment_eq] using certifiedSchedule_prefix_increment_le_B0 n m hn
  calc
    _ ≤ ∑ r ∈ Finset.range m,
        (certifiedPlan cutoff0 eta0 n).increment r * (C * (n : ℝ) ^ (-(eta0 / 18))) :=
      Finset.sum_le_sum fun r hr => h r (Finset.mem_range.mp hr)
    _ ≤ B0 * (C * (n : ℝ) ^ (-(eta0 / 18))) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hB (mul_nonneg hC (Real.rpow_nonneg hn_pos.le _))
    _ = ((B0 * C) * (n : ℝ) ^ (-(eta0 / 180))) * (n : ℝ) ^ (-(eta0 / 20)) := by
      rw [mul_assoc (B0 * C), ← Real.rpow_add hn_pos, ← mul_assoc]
      congr 1
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hn_pos.le _)


open NibbleDirectionIndependence NibbleOverlapFactors

/-- A newly activated vertex had no old witness. Its unique witness can be
taken from this round's draw. -/
theorem dlong_new_witness {sc : Schedule} {r : ℕ} {st : State}
    {x : Point → Bool} {v w : Point}
    (hnew : (witnesses (advance sc r st x) v w).card = 1)
    (hold : (witnesses st v w).card ≠ 1) :
    (witnesses st v w).card = 0 ∧
      ∃ z ∈ drawn sc r st x, z ≠ v ∧ det v w z = 0 := by
  have hsub : witnesses st v w ⊆ witnesses (advance sc r st x) v w := by
    intro z hz
    obtain ⟨hzr, hzne, hdet⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hzr, hzne, hdet⟩
  have hcard := Finset.card_le_card hsub
  have hzero : (witnesses st v w).card = 0 := by omega
  have hempty := Finset.card_eq_zero.mp hzero
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (witnesses (advance sc r st x) v w).card by omega)
  obtain ⟨hzr, hzne, hdet⟩ := Finset.mem_filter.mp hz
  refine ⟨hzero, z, ?_, hzne, hdet⟩
  rcases Finset.mem_union.mp hzr with hzr | hzd
  · have hzold : z ∈ witnesses st v w := Finset.mem_filter.mpr ⟨hzr, hzne, hdet⟩
    exact False.elim (Finset.notMem_empty z (hempty ▸ hzold))
  · exact hzd

/-- A vertex removed from the leave-one-out coordinate does not affect its
weight. The probability of keeping that coordinate false factors out. -/
theorem dlong_expect_avoid_center (n m r : ℕ) (st : State) (v : (sc₀ n).grid) :
    NibbleRoundDriftProbability.expect (roundProbs (sc₀ n) r st)
      (fun x => PrefixBernoulli.bit (!(x v)) *
        dlongObservable n m (r + 1) (transition (sc₀ n) r st x) v.val) =
    (1 - roundProbs (sc₀ n) r st v) *
      NibbleRoundDriftProbability.expect (roundProbs (sc₀ n) r st)
        (fun x => dlongObservable n m (r + 1) (transition (sc₀ n) r st x) v.val) := by
  let p := roundProbs (sc₀ n) r st
  let f (x : (sc₀ n).grid → Bool) := PrefixBernoulli.bit (!(x v))
  let g (x : (sc₀ n).grid → Bool) := dlongObservable n m (r + 1) (transition (sc₀ n) r st x) v.val
  have hf : IsLocal {v} f := by
    intro x y h
    unfold f
    rw [h v (Finset.mem_singleton_self _)]
  have hg : IsLocal (Finset.univ.erase v) g := by
    intro x y h
    exact dlongObservable_advance_congr n m r st v.val _ _ (by
      intro w hw
      unfold liftBits
      split_ifs with hmem
      · exact h ⟨w, hmem⟩ (Finset.mem_erase.mpr
          ⟨fun heq => hw (congrArg Subtype.val heq), Finset.mem_univ _⟩)
      · rfl)
  have hd : Disjoint ({v} : Finset (sc₀ n).grid) (Finset.univ.erase v) := by simp
  have hf_exp : NibbleRoundDriftProbability.expect p f = 1 - p v := by
    have he : f = fun x => 1 - PrefixBernoulli.bit (x v) := by
      funext x
      unfold f
      cases x v <;> norm_num [PrefixBernoulli.bit]
    rw [he, ← NibbleRoundDriftProbability.expect_sub, NibbleRoundDriftProbability.expect_const,
      NibbleRoundDriftProbability.expect_bit]
  change NibbleRoundDriftProbability.expect p (fun x => f x * g x) = _
  rw [show NibbleRoundDriftProbability.expect p (fun x => f x * g x) =
      NibbleRoundDriftProbability.expect p f * NibbleRoundDriftProbability.expect p g from
    law_expect_mul_of_disjoint p {v} (Finset.univ.erase v) f g hd hf hg, hf_exp]

/-- The one-vertex proxy controls the one-sided drift for every open vertex
of the future rectangle. This shares the short-factor estimates with Qlong. -/
theorem dlong_vertexProxy_expect_le :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st → GoodPrefix (sc₀ n) (P n) r st →
      ∀ m, r < m → ∀ w ∈ activeVertices n r, OpenFlipWitness.IsOpen (st.raw : Set Point) w →
      let plan := certifiedPlan cutoff0 eta0 n
      (∑ x, roundLaw (schedule plan) r st x * vertexProxy plan r m st w x) ≤
        vertexHarmonic plan st.raw r m w +
          qlongBConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    sampling_le_of_P_or_zero, longSurvival_pos_of_goodPrefix,
    eventually_g3ShortErrCoeff_eq] with n hn3 hcut hsamp hlong_pos herr_eq
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hcut_n : cutoff0 ≤ n := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  intro r hrR st hreach hgood m hrm w hwAct hwOpen
  have hst : (r = 0 ∧ st = initial) ∨ P n r st := by
    cases r with
    | zero =>
      left
      exact ⟨rfl, (reachable_replay (sc₀ n) 0 st hreach).symm⟩
    | succ q =>
      right
      have hdec := reachable_replay (sc₀ n) (q + 1) st hreach
      have hp := hgood q (Nat.lt_succ_self q)
      rwa [hdec] at hp
  have hlong_p : ∀ w, 0 < st.longSurvival w := hlong_pos r st hreach hgood
  let plan := certifiedPlan cutoff0 eta0 n
  have hinc_nn : 0 ≤ plan.increment r := certified_increment_nonneg n r
  have hinc_le : plan.increment r ≤ (n : ℝ) ^ (-eta0 / 5) := by
    rw [NibbleMedLineGamma.certifiedPlan_increment_eq]
    exact certifiedSchedule_increment_le cutoff0 eta0 n r hn1
  have hcap_p : ∀ z : (sc₀ n).grid, sampling (sc₀ n) r st z.val ≤
      plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) :=
    fun z => (hsamp r st hst).1 z.val
  have hcap_half : ∀ z : (sc₀ n).grid, sampling (sc₀ n) r st z.val ≤ 1 / 2 :=
    fun z => (hsamp r st hst).2 z.val
  have hR_ne : ∀ z, longRatio plan r st z ≠ 0 :=
    longRatio_ne_zero_of_sampling_le_half hcap_half
  let pmax : ℝ := plan.increment r * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)
  have hpmax_nn : 0 ≤ pmax := mul_nonneg hinc_nn (Real.rpow_nonneg hn_pos.le _)
  let δ_val : ℝ := 2 * (Real.exp UShort + 1) * plan.increment r * g3ShortErrCoeff n r + pmax
  have hδ_bound : ∀ z, z ∈ activeVertices n r → OpenFlipWitness.IsOpen (st.raw : Set Point) z →
      ∀ d ∈ shortDirections cutoff0,
        |shortSampleMass plan r st z d -
          shortLoadStep plan r z d / Bench.Tier1ODE.psi (clock (load plan z d r))| ≤ δ_val := by
    intro z hzAct hzOpen d hd
    have hmax_le2 : max (((lineVertices (plan.grid ∩ plan.rectangle r) z d).card : ℝ) / plan.side)
        (g3Floor n) ≤ 2 := by
      refine max_le ?_ ((Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])).trans (by norm_num))
      rw [certifiedPlan_grid_eq, certifiedPlan_side_eq]
      exact lineVertices_rect_card_div_le_two hn1 hcut_n (plan.rectangle r) z d hd
    rcases hst with ⟨rfl, rfl⟩ | hP
    · have h0_direct : |shortSampleMass plan 0 initial z d -
          shortLoadStep plan 0 z d / Bench.Tier1ODE.psi (clock (load plan z d 0))| ≤ pmax := by
        have hpsi0 : Bench.Tier1ODE.psi (clock (load plan z d 0)) = 1 := by
          simp [load, clock_zero, Bench.Tier1ODE.psi]
        have hhit0 : hittingWeight (sc₀ n) 0 initial (lineVertices plan.grid z d) =
            ((lineVertices (plan.grid ∩ plan.rectangle 0) z d).card : ℝ) / plan.side := by
          unfold hittingWeight eligible
          have helig : candidates (sc₀ n) 0 initial ∩ lineVertices plan.grid z d =
              lineVertices (plan.grid ∩ plan.rectangle 0) z d := by
            ext x
            simp only [plan, Finset.mem_inter, mem_candidates_iff, lineVertices, Finset.mem_filter,
              sc₀_grid_eq, certifiedPlan_grid_eq, certifiedPlan_rectangle_eq]
            have ho0 : OpenFlipWitness.IsOpen (initial.raw : Set Point) x :=
              ⟨by simp [initial], fun a ha _ _ _ _ => by simp [initial] at ha⟩
            tauto
          rw [helig]
          have hcomp : ∀ x ∈ lineVertices (plan.grid ∩ plan.rectangle 0) z d,
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial x) = 1 / (plan.side : ℝ) := by
            intro x _
            have hc : compensator (sc₀ n) 0 initial x = 1 := by
              rw [show sc₀ n = schedule (certifiedPlan cutoff0 eta0 n) from (NibbleMedLineGamma.schedule_certifiedPlan_eq n).symm]
              exact NibbleClockWeights.schedule_compensator_initial (certifiedPlan cutoff0 eta0 n) x
            rw [hc, mul_one, sc₀_side_eq, certifiedPlan_side_eq]
          rw [Finset.sum_congr rfl hcomp, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hmass : shortSampleMass plan 0 initial z d =
            plan.increment 0 * hittingWeight (sc₀ n) 0 initial (lineVertices plan.grid z d) -
              (if z ∈ candidates (sc₀ n) 0 initial then sampling (sc₀ n) 0 initial z else 0) :=
          shortSampleMass_eq_increment_mul_hittingWeight_sub hn1 initial z d hcap_half
        rw [hmass, hhit0, hpsi0, div_one]
        have heq : plan.increment 0 *
            (((lineVertices (plan.grid ∩ plan.rectangle 0) z d).card : ℝ) / plan.side) =
            shortLoadStep plan 0 z d := by unfold shortLoadStep; ring
        rw [heq, sub_sub_cancel_left, abs_neg]
        split_ifs with hzC
        · have hs_nn : 0 ≤ sampling (sc₀ n) 0 initial z :=
            sampling_nonneg _ _ _ _ (by rw [← NibbleMedLineGamma.certifiedPlan_increment_eq]; exact hinc_nn)
              (by
                rw [show sc₀ n = schedule (certifiedPlan cutoff0 eta0 n) from (NibbleMedLineGamma.schedule_certifiedPlan_eq n).symm]
                exact schedule_shortSurvival_nonneg _ _ _) (by simp [initial])
          rw [abs_of_nonneg hs_nn]
          exact (hsamp 0 initial (Or.inl ⟨rfl, rfl⟩)).1 z
        · rw [abs_zero]; exact hpmax_nn
      exact h0_direct.trans (le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity : 0 ≤ Real.exp UShort + 1)) hinc_nn)
          (g3ShortErrCoeff_nonneg n 0)))
    · have hzG : z ∈ RawNibbleTarget.grid n := activeVertices_subset_grid n r hzAct
      have hg3 := shortSampleMass_abs_sub_le_of_P hcut_n hP hzG hd hzOpen (hlong_p z).le hcap_half
      dsimp only at hg3
      have h1 : (Real.exp UShort + 1) * plan.increment r * g3ShortErrCoeff n r *
          max (((lineVertices (plan.grid ∩ plan.rectangle r) z d).card : ℝ) / plan.side) (g3Floor n) ≤
          2 * (Real.exp UShort + 1) * plan.increment r * g3ShortErrCoeff n r := by
        have hnn : 0 ≤ (Real.exp UShort + 1) * plan.increment r * g3ShortErrCoeff n r :=
          mul_nonneg (mul_nonneg (by positivity) hinc_nn) (g3ShortErrCoeff_nonneg n r)
        have hm := mul_le_mul_of_nonneg_left hmax_le2 hnn
        linarith only [hm]
      exact hg3.trans (h1.trans (le_add_of_nonneg_right hpmax_nn))
  have herr_r_le : g3ShortErrCoeff n r ≤
      Real.exp (g3ShortGronwallConst * B0) * (n : ℝ) ^ (-(eta0 / 8)) := by
    rw [herr_eq r]
    have hB0 : ∑ j ∈ Finset.range r, plan.increment j ≤ B0 := by
      simpa only [plan, NibbleMedLineGamma.certifiedPlan_increment_eq] using
        NibbleMedLineGamma.certifiedSchedule_prefix_increment_le_B0 n r hn1
    have hexp : Real.exp (g3ShortGronwallConst * ∑ j ∈ Finset.range r, plan.increment j) ≤
        Real.exp (g3ShortGronwallConst * B0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB0 NibbleG3shortClosure.g3ShortGronwallConst_nonneg)
    have hpow : (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) ≤ (n : ℝ) ^ (-(eta0 / 8)) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
    calc
      (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) *
          Real.exp (g3ShortGronwallConst * ∑ j ∈ Finset.range r, plan.increment j)
        ≤ (n : ℝ) ^ (-(eta0 / 8)) * Real.exp (g3ShortGronwallConst * B0) :=
          mul_le_mul hpow hexp (Real.exp_nonneg _) (Real.rpow_nonneg hn_pos.le _)
      _ = Real.exp (g3ShortGronwallConst * B0) * (n : ℝ) ^ (-(eta0 / 8)) := by ring
  have hp_le : pmax ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
    have hpow : (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) ≤ (n : ℝ) ^ (-(eta0 / 8)) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
    have hnn : 0 ≤ plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) :=
      mul_nonneg hinc_nn (Real.rpow_nonneg hn_pos.le _)
    calc
      pmax ≤ plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := mul_le_mul_of_nonneg_left hpow hinc_nn
      _ ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by nlinarith only [h1log, hnn]
  have hE_bound : ∀ z, z ∈ activeVertices n r → OpenFlipWitness.IsOpen (st.raw : Set Point) z →
      certifiedShortProductError n r st z (fun _ => δ_val) ≤
        qlongBConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
    intro z hzAct hzOpen
    unfold certifiedShortProductError
    have hterm : ∀ d' ∈ shortDirections cutoff0,
        shortFactorError plan r st z d' δ_val ≤
          shortFactorCap *
            ((2 * (4 * Real.exp UShort + 3) ^ 2 +
              (2 + UShort) * (2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) + 1 + 4 / cShortGap ^ 3)) *
              plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8))) := by
      intro d' hd'
      obtain ⟨hsize', hprim', hor'⟩ := mem_shortDirections_iff.mp hd'
      unfold shortFactorError
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans one_le_shortFactorCap)
      have hvu : clock (load plan z d' (r + 1)) - clock (load plan z d' r) ≤ UShort := by
        have hU := certifiedPlan_clock_le_U (t := r + 1) hcut_n z d' hsize' hprim' hor'
        have h0 := clock_nonneg (load plan z d' r)
        linarith only [hU, h0]
      have hload_step : shortLoadStep plan r z d' ≤ 2 * plan.increment r := by
        unfold shortLoadStep
        have hdiv := lineVertices_rect_card_div_le_two hn1 hcut_n (plan.rectangle r) z d' hd'
        rw [certifiedPlan_grid_eq, certifiedPlan_side_eq, mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left hdiv hinc_nn).trans_eq (by ring)
      have hload_nn : 0 ≤ shortLoadStep plan r z d' := by
        unfold shortLoadStep
        exact div_nonneg (mul_nonneg hinc_nn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have hpow_inc : (n : ℝ) ^ (-eta0 / 5) ≤ (n : ℝ) ^ (-(eta0 / 8)) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
      have hload_sq : shortLoadStep plan r z d' ^ 2 / cShortGap ^ 3 ≤
          (4 / cShortGap ^ 3) * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
        have hsq : shortLoadStep plan r z d' ^ 2 ≤ 4 * plan.increment r ^ 2 := by
          have hsq0 := pow_le_pow_left₀ hload_nn hload_step 2
          rw [mul_pow] at hsq0
          linarith only [hsq0]
        have hsq2 : 4 * plan.increment r ^ 2 ≤ 4 * plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := by
          rw [sq]
          have hm := mul_le_mul_of_nonneg_left (hinc_le.trans hpow_inc) hinc_nn
          linarith only [hm]
        have hpos : 0 < cShortGap ^ 3 := pow_pos cShortGap_pos 3
        have hnn : 0 ≤ (4 / cShortGap ^ 3) * plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := by positivity
        calc
          shortLoadStep plan r z d' ^ 2 / cShortGap ^ 3
            ≤ (4 * plan.increment r * (n : ℝ) ^ (-(eta0 / 8))) / cShortGap ^ 3 :=
                div_le_div_of_nonneg_right (hsq.trans hsq2) hpos.le
          _ = (4 / cShortGap ^ 3) * plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := by ring
          _ ≤ _ := by nlinarith only [h1log, hnn]
      have hsm_le : shortSampleMass plan r st z d' ≤ (4 * Real.exp UShort + 3) * plan.increment r := by
        have hδz := hδ_bound z hzAct hzOpen d' hd'
        have hpsi_lo : Real.exp (-UShort) ≤ Bench.Tier1ODE.psi (clock (load plan z d' r)) := by
          have hU := certifiedPlan_clock_le_U (t := r) hcut_n z d' hsize' hprim' hor'
          calc
            Real.exp (-UShort) ≤ Real.exp (-(clock (load plan z d' r))) :=
              Real.exp_le_exp.mpr (neg_le_neg hU)
            _ ≤ Bench.Tier1ODE.psi (clock (load plan z d' r)) := by
              unfold Bench.Tier1ODE.psi
              simpa only [one_mul] using mul_le_mul_of_nonneg_right
                (show (1 : ℝ) ≤ 1 + clock (load plan z d' r) by linarith [clock_nonneg (load plan z d' r)])
                (Real.exp_nonneg _)
        have hpsi_pos : 0 < Bench.Tier1ODE.psi (clock (load plan z d' r)) :=
          (Real.exp_pos _).trans_le hpsi_lo
        have hinv : (Bench.Tier1ODE.psi (clock (load plan z d' r)))⁻¹ ≤ Real.exp UShort := by
          rw [inv_le_comm₀ hpsi_pos (Real.exp_pos UShort)]; simpa [Real.exp_neg] using hpsi_lo
        have hdiv_le : shortLoadStep plan r z d' / Bench.Tier1ODE.psi (clock (load plan z d' r)) ≤
            2 * Real.exp UShort * plan.increment r := by
          rw [div_eq_mul_inv]
          calc
            shortLoadStep plan r z d' * (Bench.Tier1ODE.psi (clock (load plan z d' r)))⁻¹
              ≤ (2 * plan.increment r) * Real.exp UShort :=
                  mul_le_mul hload_step hinv (inv_nonneg.mpr hpsi_pos.le) (by linarith only [hinc_nn])
            _ = _ := by ring
        have hδ_le : δ_val ≤ (2 * Real.exp UShort + 3) * plan.increment r := by
          have hg1 : g3ShortErrCoeff n r ≤ 1 := g3ShortErrCoeff_le_one n r
          have hp1 : pmax ≤ plan.increment r := by
            have hpow1 : (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow1 hinc_nn
          dsimp only [δ_val]
          have hnn : 0 ≤ 2 * (Real.exp UShort + 1) * plan.increment r := by positivity
          have hm1 := mul_le_mul_of_nonneg_left hg1 hnn
          linarith only [hm1, hp1]
        linarith only [(abs_le.mp hδz).2, hdiv_le, hδ_le]
      have hsm_nn : 0 ≤ shortSampleMass plan r st z d' := by
        unfold shortSampleMass
        exact Finset.sum_nonneg fun w _ => roundProbs_nonneg _ _ _
          (by rw [NibbleMedLineGamma.schedule_certifiedPlan_eq, ← NibbleMedLineGamma.certifiedPlan_increment_eq]; exact hinc_nn)
          (fun x => schedule_shortSurvival_nonneg plan r x) (fun x => (hlong_p x).le) w
      have hsm_sq : 2 * shortSampleMass plan r st z d' ^ 2 ≤
          2 * (4 * Real.exp UShort + 3) ^ 2 * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
        have hsq := pow_le_pow_left₀ hsm_nn hsm_le 2
        have h1 : 2 * shortSampleMass plan r st z d' ^ 2 ≤
            2 * (4 * Real.exp UShort + 3) ^ 2 * plan.increment r ^ 2 := by
          rw [mul_pow] at hsq; linarith only [hsq]
        have h2 : plan.increment r ^ 2 ≤ plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
          rw [sq]
          have hstep1 := mul_le_mul_of_nonneg_left (hinc_le.trans hpow_inc) hinc_nn
          have hnn : 0 ≤ plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) :=
            mul_nonneg hinc_nn (Real.rpow_nonneg hn_pos.le _)
          nlinarith only [hstep1, h1log, hnn]
        exact h1.trans (by
          have hm2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (4 * Real.exp UShort + 3) ^ 2 by positivity)
          linarith only [hm2])
      have hδ_pos : 0 ≤ δ_val + shortLoadStep plan r z d' ^ 2 / cShortGap ^ 3 := by
        have h1 : 0 ≤ δ_val := add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity)) hinc_nn) (g3ShortErrCoeff_nonneg n r))
          hpmax_nn
        have h2 : 0 ≤ shortLoadStep plan r z d' ^ 2 / cShortGap ^ 3 :=
          div_nonneg (sq_nonneg _) (pow_nonneg cShortGap_pos.le 3)
        exact add_nonneg h1 h2
      have hδ_err : δ_val ≤ (2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) + 1) *
          plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
        have h1 : 2 * (Real.exp UShort + 1) * plan.increment r * g3ShortErrCoeff n r ≤
            2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) *
              plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
          have hnn : 0 ≤ 2 * (Real.exp UShort + 1) * plan.increment r :=
            mul_nonneg (mul_nonneg zero_le_two (add_nonneg (Real.exp_nonneg _) zero_le_one)) hinc_nn
          have hm := mul_le_mul_of_nonneg_left herr_r_le hnn
          have hnn2 : 0 ≤ 2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) *
              plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
              (add_nonneg (Real.exp_nonneg _) zero_le_one)) (Real.exp_nonneg _)) hinc_nn)
              (Real.rpow_nonneg hn_pos.le _)
          calc
            2 * (Real.exp UShort + 1) * plan.increment r * g3ShortErrCoeff n r
              ≤ 2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) *
                  plan.increment r * (n : ℝ) ^ (-(eta0 / 8)) := by linarith only [hm]
            _ ≤ _ := by nlinarith only [h1log, hnn2]
        dsimp only [δ_val]; linarith only [h1, hp_le]
      have hfac : (2 + (clock (load plan z d' (r + 1)) - clock (load plan z d' r))) *
          (δ_val + shortLoadStep plan r z d' ^ 2 / cShortGap ^ 3) ≤
          (2 + UShort) * (2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) + 1 + 4 / cShortGap ^ 3) *
            plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
        have h1 := mul_le_mul_of_nonneg_right
          (show 2 + (clock (load plan z d' (r + 1)) - clock (load plan z d' r)) ≤ 2 + UShort by linarith only [hvu]) hδ_pos
        have h2 : δ_val + shortLoadStep plan r z d' ^ 2 / cShortGap ^ 3 ≤
            (2 * (Real.exp UShort + 1) * Real.exp (g3ShortGronwallConst * B0) + 1 + 4 / cShortGap ^ 3) *
              plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by linarith only [hδ_err, hload_sq]
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by linarith only [UShort_nonneg])).trans_eq (by ring))
      linarith only [hsm_sq, hfac]
    have hsum_e := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_e
    have hid_e : ∀ (pF c s K inc l p : ℝ),
        pF * (c * (s * (K * inc * l * p))) = (c * pF * s * K) * inc * l * p :=
      fun _ _ _ _ _ _ _ => by ring
    have hmul := mul_le_mul_of_nonneg_left hsum_e
      (pow_nonneg (zero_le_one.trans one_le_shortFactorCap) (shortDirections cutoff0).card)
    unfold qlongBConst
    exact hmul.trans_eq (hid_e _ _ _ _ _ _ _)
  have H := certified_shortProduct_drift_le hcut_n (Nat.succ_le_of_lt hrm) st w hwOpen
    (fun z => (hlong_p z).le) (fun _ => δ_val) (hδ_bound w hwAct hwOpen)
  have hprod := (abs_le.mp H).2.trans (hE_bound w hwAct hwOpen)
  change (∑ x, roundLaw (schedule plan) r st x * vertexProxy plan r m st w x) ≤ _
  rw [vertexProxy_expect plan r m st w (hR_ne w)]
  have hcut_plan : plan.cutoff = cutoff0 := dlongPlan_cutoff n
  rw [hcut_plan]
  exact sub_le_iff_le_add.mp hprod |>.trans_eq (add_comm _ _)


private theorem stepSize_reverse (v w : Point) : stepSize w v = stepSize v w := by
  unfold stepSize displacementGCD directionSize
  rw [show v.1 - w.1 = -(w.1 - v.1) by omega, show v.2 - w.2 = -(w.2 - v.2) by omega]
  simp only [Int.gcd, Int.natAbs_neg]

private theorem stepSize_of_short_line {A : ℕ} {w z d : Point}
    (hd : d ∈ shortDirections A) (hwz : w ≠ z) (hz : detFromLine w d z = 0) :
    stepSize w z ≤ A := by
  obtain ⟨hdA, hprim, _, hdne⟩ := shortDirection_data hd
  have hne : w ≠ pointAt w d 1 := by
    intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp [pointAt] at h₁ h₂
    exact hdne (Prod.ext (by omega) (by omega))
  have hdet : det w z (pointAt w d 1) = 0 := by
    rw [det_swap_two, ← detFromLine_eq_det_pointAt_one, hz, neg_zero]
  rw [NibbleGammaSystem.stepSize_eq_of_det_zero hwz hne hdet]
  simpa [stepSize, displacementGCD, pointAt, hprim] using hdA

/-- The unique new witness cannot enter the proxy of its newly activated
vertex. Its line is too long for the short factors and has no old witness. -/
theorem dlong_new_witness_not_mem_proxySupport {plan : Plan} {r A : ℕ} {st : State}
    {v w : Point} {z : (schedule plan).grid}
    (hA : plan.cutoff ≤ A) (hv : v ∉ st.raw) (hvw : v ≠ w)
    (hwz : w ≠ z.val) (hcol : det v w z.val = 0) (hstep : A < stepSize v w)
    (hold : (witnesses st v w).card = 0) :
    z ∉ proxySupport plan r st w := by
  have hwv_col : det w v z.val = 0 := by
    unfold det at hcol ⊢
    linear_combination -hcol
  have hstepw : A < stepSize w z.val := by
    rw [← NibbleGammaSystem.stepSize_eq_of_det_zero hvw.symm hwz hwv_col, stepSize_reverse]
    exact hstep
  intro hz
  rcases Finset.mem_union.mp hz with hz | hz
  · have hblock := (mem_liftGrid _ _ _).mp hz
    have hcount := (Finset.mem_filter.mp hblock).2.2.2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (witnesses st w z.val).card by omega)
    obtain ⟨hur, _, hud⟩ := Finset.mem_filter.mp hu
    have hdet : det v w u = 0 :=
      (det_collinear_trans hvw hwz (det_self_right _ _) hcol).1 hud
    have hum : u ∈ witnesses st v w := Finset.mem_filter.mpr
      ⟨hur, fun h => hv (h ▸ hur), hdet⟩
    exact Finset.notMem_empty u (Finset.card_eq_zero.mp hold ▸ hum)
  · obtain ⟨d, hd, hzd⟩ := Finset.mem_biUnion.mp hz
    have hdet := (Finset.mem_filter.mp (Finset.mem_filter.mp hzd).2).2
    exact (not_le_of_gt hstepw) ((stepSize_of_short_line hd hwz hdet).trans hA)

/-- When the newly drawn witness is outside the vertex proxy's support,
its bit and the compensated vertex weight factor exactly. -/
theorem dlong_expect_new_witness (plan : Plan) (r m : ℕ) (st : State)
    (w : Point) (z : (schedule plan).grid)
    (hz : z ∉ proxySupport plan r st w) :
    expect (roundProbs (schedule plan) r st)
      (fun x => PrefixBernoulli.bit (x z) * vertexProxy plan r m st w x) =
    roundProbs (schedule plan) r st z *
      expect (roundProbs (schedule plan) r st) (vertexProxy plan r m st w) := by
  rw [show expect (roundProbs (schedule plan) r st)
        (fun x => PrefixBernoulli.bit (x z) * vertexProxy plan r m st w x) =
      expect (roundProbs (schedule plan) r st) (fun x => PrefixBernoulli.bit (x z)) *
        expect (roundProbs (schedule plan) r st) (vertexProxy plan r m st w) from
    law_expect_mul_of_disjoint _ {z} (proxySupport plan r st w) _ _
      (by simpa using hz)
      (fun x y h => congrArg PrefixBernoulli.bit (h z (Finset.mem_singleton_self _)))
      (vertexProxy_local plan r m st w)]
  rw [expect_bit]

/-- The terminal rectangle at or beyond the last scheduled round is empty. -/
theorem longNeighborhoodWeight_eq_zero_of_rounds_le (n m : ℕ) (st : State) (v : Point)
    (hm : R₀ n ≤ m) :
    longNeighborhoodWeight (sc₀ n) m st (aStar0 n) v = 0 := by
  have he : (sc₀ n).rectangle m = ∅ :=
    certifiedSchedule_rectangle_eq_empty_of_rounds_le n m hm
  simp [longNeighborhoodWeight, hittingWeight, eligible, activeLongNeighborhood, openInRectangle, he]

private noncomputable def dlongFreshPairs (plan : Plan) (A r : ℕ) (st : State)
    (v : Point) (rect : Finset Point) : Finset ((schedule plan).grid × Point) :=
  ((Finset.univ : Finset (schedule plan).grid) ×ˢ openInRectangle (schedule plan) st rect).filter fun q =>
    q.1.val ∈ candidates (schedule plan) r st ∧ q.1.val ≠ v ∧ q.2 ≠ v ∧ q.2 ≠ q.1.val ∧
      A < stepSize v q.2 ∧ det v q.2 q.1.val = 0 ∧ (witnesses st v q.2).card = 0

private noncomputable def dlongScale (plan : Plan) (r : ℕ) (st : State) (w : Point) : ℝ :=
  1 / (((schedule plan).side : ℝ) * compensator (schedule plan) r st w)

private theorem dlongScale_nonneg (plan : Plan) (r : ℕ) (st : State)
    (hlong : ∀ w, 0 ≤ st.longSurvival w) (w : Point) : 0 ≤ dlongScale plan r st w :=
  div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (schedule_shortSurvival_nonneg plan r w) (hlong w)))

private theorem dlong_post_weight_eq (plan : Plan) (r m : ℕ) (st : State)
    (bits : (schedule plan).grid → Bool) (w : Point)
    (hlong : st.longSurvival w ≠ 0) (hR : longRatio plan r st w ≠ 0)
    (hopen : OpenFlipWitness.IsOpen ((transition (schedule plan) r st bits).raw : Set Point) w) :
    vertexHarmonic plan (transition (schedule plan) r st bits).raw (r + 1) m w /
      (((schedule plan).side : ℝ) * compensator (schedule plan) (r + 1) (transition (schedule plan) r st bits) w) =
        dlongScale plan r st w * vertexProxy plan r m st w bits := by
  have hh := actualVertex_eq_proxy_of_open plan r m st w bits hlong hR hopen
  unfold actualVertex at hh
  rw [ite_eq_left hopen] at hh
  have hpos : compensator (schedule plan) r st w ≠ 0 := by
    unfold compensator
    rw [schedule_shortSurvival_eq]
    exact mul_ne_zero (shortWeight_pos plan r w).ne' hlong
  rw [← hh]
  unfold dlongScale
  have hid (a b c d : ℝ) (hb : b ≠ 0) : a / (c * d) = (1 / (c * b)) * (a * (b / d)) := by
    simp only [div_eq_mul_inv, mul_inv, one_mul]
    calc
      a * (c⁻¹ * d⁻¹) = c⁻¹ * (b⁻¹ * b) * (a * d⁻¹) := by rw [inv_mul_cancel₀ hb, mul_one]; ring
      _ = _ := by ring
  exact hid _ _ _ _ hpos

private theorem dlong_step_split (plan : Plan) (A r m : ℕ) (st : State)
    (v : (schedule plan).grid) (rect : Finset Point) (bits : (schedule plan).grid → Bool)
    (hv : v.val ∉ (transition (schedule plan) r st bits).raw)
    (hlong : ∀ w, 0 < st.longSurvival w)
    (hR : ∀ w, longRatio plan r st w ≠ 0)
    (hproxy : ∀ w ∈ openInRectangle (schedule plan) st rect,
      0 ≤ vertexProxy plan r m st w bits) :
    leaveOutLongWeight plan A (r + 1) m (transition (schedule plan) r st bits) v.val rect ≤
      (∑ w ∈ activeLongNeighborhood (schedule plan) r st A v.val rect,
        dlongScale plan r st w * vertexProxy plan r m st w bits) +
      ∑ q ∈ dlongFreshPairs plan A r st v.val rect,
        PrefixBernoulli.bit (bits q.1) * (dlongScale plan r st q.2 * vertexProxy plan r m st q.2 bits) := by
  let sc := schedule plan
  let out := transition sc r st bits
  let old := activeLongNeighborhood sc r st A v.val rect
  let post := activeLongNeighborhood sc (r + 1) out A v.val rect
  let fresh := post.filter (fun w => (witnesses st v.val w).card ≠ 1)
  let kept := post.filter (fun w => (witnesses st v.val w).card = 1)
  let f : Point → ℝ := fun w => dlongScale plan r st w * vertexProxy plan r m st w bits
  have hraw : st.raw ⊆ out.raw := fun w hw => Finset.mem_union_left _ hw
  have hold_open : ∀ w ∈ post, w ∈ openInRectangle sc st rect := by
    intro w hw
    obtain ⟨hg, hr, ho⟩ := (mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw).1
    exact (mem_openInRectangle _ _ _ _).mpr ⟨hg, hr,
      OpenFlipWitness.isOpen_of_subset (fun _ hu => hraw hu) ho⟩
  have hf (w : Point) (hw : w ∈ openInRectangle sc st rect) : 0 ≤ f w :=
    mul_nonneg (dlongScale_nonneg plan r st (fun x => (hlong x).le) w) (hproxy w hw)
  have harg : leaveOutLongWeight plan A (r + 1) m out v.val rect = ∑ w ∈ post, f w := by
    have he : (leaveOutState out v.val).raw = out.raw := Finset.erase_eq_of_notMem hv
    have hN : activeLongNeighborhood sc (r + 1) (leaveOutState out v.val) A v.val rect = post := by
      ext w
      simp only [post, activeLongNeighborhood, Finset.mem_filter, mem_openInRectangle, he]
      have hw : witnesses (leaveOutState out v.val) v.val w = witnesses out v.val w := by
        unfold witnesses
        rw [he]
      rw [hw]
    unfold leaveOutLongWeight
    change (∑ w ∈ activeLongNeighborhood sc (r + 1) (leaveOutState out v.val) A v.val rect, _) = _
    rw [hN]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [he]
    have ho := ((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw).1).2.2
    exact dlong_post_weight_eq plan r m st bits w (hlong w).ne' (hR w) ho
  rw [harg, ← Finset.sum_filter_add_sum_filter_not post (fun w => (witnesses st v.val w).card = 1)]
  change (∑ w ∈ kept, f w) + (∑ w ∈ fresh, f w) ≤ _
  apply add_le_add
  · have hsub : kept ⊆ old := by
      intro w hw
      obtain ⟨hw, hcard⟩ := Finset.mem_filter.mp hw
      have hw' := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨hold_open w hw, hw'.1, hw'.2.1, hcard⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hf w (Finset.mem_filter.mp hw).1
  · have hwitness : ∀ w ∈ fresh, ∃ z : sc.grid, (z, w) ∈ dlongFreshPairs plan A r st v.val rect ∧ bits z = true := by
      intro w hw
      obtain ⟨hpost, hold⟩ := Finset.mem_filter.mp hw
      obtain ⟨hopost, hwv, hstep, hwit⟩ := Finset.mem_filter.mp hpost
      obtain ⟨hzero, z, hz, hzv, hdet⟩ := dlong_new_witness hwit hold
      obtain ⟨hzc, hbit⟩ := Finset.mem_filter.mp hz
      let z' : sc.grid := ⟨z, ((mem_candidates_iff _ _ _ _).mp hzc).1⟩
      have hwo := ((mem_openInRectangle _ _ _ _).mp hopost).2.2
      have hwz : w ≠ z := fun h => hwo.1 (h.symm ▸ Finset.mem_union_right _ hz)
      refine ⟨z', Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hold_open w hpost⟩,
        hzc, hzv, hwv, hwz, hstep, hdet, hzero⟩, ?_⟩
      exact (liftBits_at sc.grid bits z').symm.trans hbit
    let e (w : Point) : sc.grid × Point :=
      if hw : w ∈ fresh then ((hwitness w hw).choose, w) else (v, w)
    have he (w : Point) (hw : w ∈ fresh) : e w ∈ dlongFreshPairs plan A r st v.val rect ∧ bits (e w).1 = true := by
      simp only [e, dite_eq_left hw]
      exact (hwitness w hw).choose_spec
    refine Finset.sum_le_sum_of_injOn e ?_ ?_ ?_ ?_
    · intro a ha b hb hab
      have h := congrArg Prod.snd hab
      have ha' : e a = ((hwitness a ha).choose, a) := dite_eq_left ha
      have hb' : e b = ((hwitness b hb).choose, b) := dite_eq_left hb
      rw [ha', hb'] at h
      exact h
    · intro q hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      exact (he w hw).1
    · intro w hw
      have hb := (he w hw).2
      rw [hb]
      simp [PrefixBernoulli.bit, e, dite_eq_left hw, f]
    · intro q hq _
      exact mul_nonneg (NibbleRoundDriftProbability.bit_nonneg _) (hf q.2 (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2)

private theorem dlongFreshLoad_le (n m r : ℕ) (st : State) (v : Point)
    (hlong : ∀ w, 0 ≤ st.longSurvival w) (hrm : r ≤ m)
    (hv : v ∈ RawNibbleTarget.grid n) (hcut : cutoff0 ≤ n) :
    let plan := certifiedPlan cutoff0 eta0 n
    let sc := schedule plan
    (∑ q ∈ dlongFreshPairs plan (aStar0 n) r st v (plan.rectangle m),
      roundProbs sc r st q.1 * (dlongScale plan r st q.2 * vertexHarmonic plan st.raw r m q.2)) ≤
      plan.increment r * twoHorizonLongWeight plan (aStar0 n) r r m st v r m := by
  intro plan sc
  let D := (shortDirections plan.side).filter (fun d => aStar0 n < directionSize d)
  let B (d : Point) := (roundLinePairs plan v d r m).filter fun p =>
    OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧ OpenFlipWitness.IsOpen (st.raw : Set Point) p.2
  let f (p : Point × Point) :=
    plan.increment r * (dlongScale plan r st p.1 * (dlongScale plan r st p.2 *
      max 0 (vertexHarmonic plan st.raw r m p.2)))
  have hincr := certified_increment_nonneg n r
  have hnn (p : Point × Point) : 0 ≤ f p :=
    mul_nonneg hincr (mul_nonneg (dlongScale_nonneg plan r st hlong p.1)
      (mul_nonneg (dlongScale_nonneg plan r st hlong p.2) (le_max_left _ _)))
  have hsubset : (dlongFreshPairs plan (aStar0 n) r st v (plan.rectangle m)).image
      (fun q => (q.1.val, q.2)) ⊆ D.biUnion B := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hqprod, hc, hzv, hwv, hwz, hstep, hdet, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨zg, zr, zo⟩ := (mem_candidates_iff _ _ _ _).mp hc
    obtain ⟨wg, wr, wo⟩ := (mem_openInRectangle _ _ _ _).mp (Finset.mem_product.mp hqprod).2
    obtain ⟨d, hd_s, hd_nd, hd_det⟩ := canonical_dir_of_pair v q.2 hwv
    obtain ⟨_, hdprim, _, hdne⟩ := shortDirection_data hd_s
    have hwG : q.2 ∈ RawNibbleTarget.grid n := certifiedPlan_grid_eq n ▸ ((dlongSchedule_grid plan) ▸ wg)
    have hsize : directionSize d < n := hd_nd ▸ directionSize_normalizedDirection_lt
      ((RawNibbleTarget.mem_grid_iff n v).mp hv) ((RawNibbleTarget.mem_grid_iff n q.2).mp hwG) hwv
    have hsize_eq : directionSize d = stepSize v q.2 := by
      rw [hd_nd, directionSize_normalizedDirection_eq_stepSize]
    have hd_mem : d ∈ shortDirections plan.side := by
      change d ∈ shortDirections ((certifiedPlan cutoff0 eta0 n).side)
      rw [certifiedPlan_side_eq]
      exact mem_shortDirections_iff.mpr ⟨hsize.le, hdprim, (mem_shortDirections_iff.mp hd_s).2.2⟩
    have hzdet : detFromLine v d q.1.val = 0 :=
      (det_eq_zero_iff_detFromLine_eq_zero hdne hwv hd_det _).mp hdet
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨hd_mem, by rw [hsize_eq]; exact hstep⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨?_, zo, wo⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(dlongSchedule_grid plan) ▸ zg, (dlongSchedule_rectangle plan r) ▸ zr⟩, hzdet⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(dlongSchedule_grid plan) ▸ wg, wr⟩, hd_det⟩⟩, hzv, hwv, hwz.symm⟩
  calc
    _ ≤ ∑ p ∈ D.biUnion B, f p := by
      refine Finset.sum_le_sum_of_injOn (fun q => (q.1.val, q.2)) ?_ hsubset ?_ (fun p _ _ => hnn p)
      · intro a _ b _ h
        exact Prod.ext (Subtype.ext (congrArg (Prod.fst : Point × Point → Point) h)) (congrArg (Prod.snd : Point × Point → Point) h)
      · intro q hq
        have hq_open := ((mem_openInRectangle _ _ _ _).mp
          (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2).2.2
        have hg : 0 ≤ vertexHarmonic plan st.raw r m q.2 :=
          certifiedHarmonicLower_pos.le.trans (certified_vertexHarmonic_bounds hcut hrm st q.2 hq_open).1
        have hz := sampling_le_increment_mul_inverse sc r st q.1.val
          (by change 0 ≤ (schedule plan).increment r; rwa [dlongSchedule_increment]) (schedule_shortSurvival_nonneg plan r q.1.val) (hlong _)
        unfold f
        rw [max_eq_right hg]
        unfold dlongScale roundProbs
        exact (mul_le_mul_of_nonneg_right hz (mul_nonneg (dlongScale_nonneg plan r st hlong q.2) hg)).trans_eq
          (by dsimp only [sc]; rw [dlongSchedule_increment, mul_assoc]; rfl)
    _ ≤ ∑ d ∈ D, ∑ p ∈ B d, f p := by
      exact sum_biUnion_le_of_nonneg D B f hnn
    _ = _ := by
      rw [twoHorizonLongWeight_first_terminal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hg : 0 ≤ vertexHarmonic plan st.raw r m p.2 :=
        certifiedHarmonicLower_pos.le.trans
          (certified_vertexHarmonic_bounds hcut hrm st p.2 (Finset.mem_filter.mp hp).2.2).1
      unfold f dlongScale
      rw [max_eq_right hg]
      have hid (s a b c : ℝ) :
          (1 / (s * a)) * ((1 / (s * b)) * c) = c / (s ^ 2 * a * b) := by ring
      rw [hid, dlongSchedule_side]

/-- Conditional mean before removing the single center-bit factor. The
factor is the same for old and newly activated terms. -/
private theorem dlong_step_expect_weighted_le (n r m : ℕ) (st : State)
    (v : (schedule (certifiedPlan cutoff0 eta0 n)).grid) (hc : ℝ)
    (hv : v.val ∉ st.raw) (hrm : r ≤ m) (hcutn : cutoff0 ≤ n) (hcut : cutoff0 ≤ aStar0 n)
    (hc_nn : 0 ≤ hc) (hlong : ∀ w, 0 < st.longSurvival w)
    (hR : ∀ w, longRatio (certifiedPlan cutoff0 eta0 n) r st w ≠ 0)
    (hproxy : ∀ w ∈ openInRectangle (schedule (certifiedPlan cutoff0 eta0 n)) st
          ((certifiedPlan cutoff0 eta0 n).rectangle m), ∀ x,
        0 ≤ vertexProxy (certifiedPlan cutoff0 eta0 n) r m st w x)
    (hmean : ∀ w ∈ openInRectangle (schedule (certifiedPlan cutoff0 eta0 n)) st
          ((certifiedPlan cutoff0 eta0 n).rectangle m),
        expect (roundProbs (schedule (certifiedPlan cutoff0 eta0 n)) r st)
          (vertexProxy (certifiedPlan cutoff0 eta0 n) r m st w) ≤
        hc * vertexHarmonic (certifiedPlan cutoff0 eta0 n) st.raw r m w) :
    let plan := certifiedPlan cutoff0 eta0 n
    let sc := schedule plan
    (1 - roundProbs sc r st v) *
      expect (roundProbs sc r st)
        (fun x => leaveOutLongWeight plan (aStar0 n) (r + 1) m (transition sc r st x)
          v.val (plan.rectangle m)) ≤
      hc * (dlongObservable n m r st v.val +
        plan.increment r * twoHorizonLongWeight plan (aStar0 n) r r m st v.val r m) := by
  intro plan sc
  let p := roundProbs sc r st
  let O := activeLongNeighborhood sc r st (aStar0 n) v.val (plan.rectangle m)
  let N := dlongFreshPairs plan (aStar0 n) r st v.val (plan.rectangle m)
  let f (w : Point) (x : sc.grid → Bool) := dlongScale plan r st w * vertexProxy plan r m st w x
  let g (q : sc.grid × Point) (x : sc.grid → Bool) := PrefixBernoulli.bit (x q.1) * f q.2 x
  have hp0 := roundProbs_nonneg sc r st (by rw [dlongSchedule_increment]; exact certified_increment_nonneg n r)
    (schedule_shortSurvival_nonneg plan r) (fun w => (hlong w).le)
  have hp1 := roundProbs_le_one sc r st
  have hsc : sc = sc₀ n := NibbleMedLineGamma.schedule_certifiedPlan_eq n
  have hrect : plan.rectangle m = (sc₀ n).rectangle m := certifiedPlan_rectangle_eq n m
  have hfactor : (1 - p v) * expect p (fun x => leaveOutLongWeight plan (aStar0 n) (r + 1) m
      (transition sc r st x) v.val (plan.rectangle m)) =
      expect p (fun x => PrefixBernoulli.bit (!(x v)) *
        leaveOutLongWeight plan (aStar0 n) (r + 1) m (transition sc r st x) v.val (plan.rectangle m)) := by
    have hf_exp : expect p (fun x => PrefixBernoulli.bit (!(x v))) = 1 - p v := by
      have he : (fun x : sc.grid → Bool => PrefixBernoulli.bit (!(x v))) =
          fun x => 1 - PrefixBernoulli.bit (x v) := by
        funext x
        cases x v <;> norm_num [PrefixBernoulli.bit]
      rw [he, ← expect_sub, expect_const, expect_bit]
    have hg : IsLocal (Finset.univ.erase v)
        (fun x : sc.grid → Bool => leaveOutLongWeight plan (aStar0 n) (r + 1) m
          (transition sc r st x) v.val (plan.rectangle m)) := by
      intro x y h
      exact leaveOutLongWeight_advance_congr plan _ r m st v.val (plan.rectangle m)
        (liftBits sc.grid x) (liftBits sc.grid y) (by
          intro w hw
          unfold liftBits
          split_ifs with hmem
          · exact h ⟨w, hmem⟩ (Finset.mem_erase.mpr
              ⟨fun heq => hw (congrArg Subtype.val heq), Finset.mem_univ _⟩)
          · rfl)
    rw [← hf_exp]
    exact (law_expect_mul_of_disjoint p {v} (Finset.univ.erase v) _ _ (by simp)
      (fun x y h => congrArg (fun b => PrefixBernoulli.bit (!b)) (h v (Finset.mem_singleton_self _))) hg).symm
  change (1 - p v) * _ ≤ _
  rw [hfactor]
  have hsplit : ∀ x : sc.grid → Bool,
      PrefixBernoulli.bit (!(x v)) * leaveOutLongWeight plan (aStar0 n) (r + 1) m
        (transition sc r st x) v.val (plan.rectangle m) ≤
      (∑ w ∈ O, f w x) + ∑ q ∈ N, g q x := by
    intro x
    by_cases hb : x v = true
    · simp only [hb, Bool.not_true, PrefixBernoulli.bit, Bool.false_eq_true, ite_false, zero_mul]
      refine add_nonneg (Finset.sum_nonneg fun w hw => ?_) (Finset.sum_nonneg fun q hq => ?_)
      · exact mul_nonneg (dlongScale_nonneg plan r st (fun w => (hlong w).le) w)
          (hproxy w (Finset.mem_filter.mp hw).1 x)
      · exact mul_nonneg (bit_nonneg _) (mul_nonneg (dlongScale_nonneg plan r st (fun w => (hlong w).le) q.2)
          (hproxy q.2 (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2 x))
    · have hb' : x v = false := Bool.eq_false_iff.mpr hb
      have hnot : v.val ∉ (transition sc r st x).raw := by
        intro hr
        rcases Finset.mem_union.mp hr with hr | hdr
        · exact hv hr
        · have h := (Finset.mem_filter.mp hdr).2
          rw [liftBits_at sc.grid x v] at h
          exact hb h
      simp only [hb', Bool.not_false, PrefixBernoulli.bit, ite_true, one_mul]
      exact dlong_step_split plan _ r m st v (plan.rectangle m) x hnot hlong hR (fun w hw => hproxy w hw x)
  refine (expect_mono p hp0 hp1 hsplit).trans ?_
  have hex_add (f g : (sc.grid → Bool) → ℝ) :
      expect p (fun x => f x + g x) = expect p f + expect p g := by
    simp [expect, Finset.sum_add_distrib, mul_add]
  have hsep : expect p (fun x => (∑ w ∈ O, f w x) + (∑ q ∈ N, g q x)) =
      (∑ w ∈ O, expect p (f w)) + (∑ q ∈ N, expect p (g q)) :=
    (hex_add (fun x => ∑ w ∈ O, f w x) (fun x => ∑ q ∈ N, g q x)).trans
      (congrArg₂ (· + ·) (expect_sum p O f) (expect_sum p N g))
  refine hsep.le.trans ?_
  rw [mul_add]
  apply add_le_add
  · have he : dlongObservable n m r st v.val =
        ∑ w ∈ O, dlongScale plan r st w * vertexHarmonic plan st.raw r m w := by
      have he : (leaveOutState st v.val).raw = st.raw := Finset.erase_eq_of_notMem hv
      have hO : activeLongNeighborhood sc r (leaveOutState st v.val) (aStar0 n) v.val (plan.rectangle m) = O := by
        ext w
        simp only [O, activeLongNeighborhood, Finset.mem_filter, mem_openInRectangle, he]
        have hw : witnesses (leaveOutState st v.val) v.val w = witnesses st v.val w := by unfold witnesses; rw [he]
        rw [hw]
      unfold dlongObservable
      rw [← hrect]
      unfold leaveOutLongWeight
      change (∑ w ∈ activeLongNeighborhood sc r (leaveOutState st v.val) (aStar0 n) v.val (plan.rectangle m), _) = _
      rw [hO]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [he]
      change vertexHarmonic plan st.raw r m w /
        (((schedule plan).side : ℝ) * compensator (schedule plan) r st w) = _
      unfold dlongScale
      ring
    rw [he, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    dsimp only [f]
    rw [expect_const_mul p (vertexProxy plan r m st w) (dlongScale plan r st w)]
    have h := mul_le_mul_of_nonneg_left (hmean w (Finset.mem_filter.mp hw).1)
      (dlongScale_nonneg plan r st (fun w => (hlong w).le) w)
    exact h.trans_eq (by ring)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (dlongFreshLoad_le n m r st v.val (fun w => (hlong w).le) hrm
        (certifiedPlan_grid_eq n ▸ ((dlongSchedule_grid plan) ▸ v.property)) hcutn) hc_nn)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hq0, _, _, hwv, hwz, hstep, hdet, hold⟩ := Finset.mem_filter.mp hq
    have hz := dlong_new_witness_not_mem_proxySupport (plan := plan) (r := r)
      ((dlongPlan_cutoff n).trans_le hcut) hv hwv.symm hwz hdet hstep hold
    have hqO := (Finset.mem_product.mp hq0).2
    have hg : g q = fun x => dlongScale plan r st q.2 *
        (PrefixBernoulli.bit (x q.1) * vertexProxy plan r m st q.2 x) := by
      funext x
      unfold g f
      ring
    rw [hg, expect_const_mul p
      (fun x => PrefixBernoulli.bit (x q.1) * vertexProxy plan r m st q.2 x)
      (dlongScale plan r st q.2), dlong_expect_new_witness plan r m st q.2 q.1 hz]
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmean q.2 hqO) (hp0 q.1))
      (dlongScale_nonneg plan r st (fun w => (hlong w).le) q.2)
    exact h.trans_eq (by ring)

/-- One-sided conditional drift up to a logarithmic observable cap. -/
theorem dlongObservable_step_drift_le (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r m, r < m → m < R₀ n → ∀ st,
        Reachable (sc₀ n) r 0 initial st → GoodPrefix (sc₀ n) (P n) r st →
        ∀ v ∈ activeVertices n r, v ∉ st.raw →
          dlongObservable n m r st v ≤ C₀ * (1 + Real.log (n : ℝ)) →
          expect (roundProbs (sc₀ n) r st)
            (fun x => dlongObservable n m (r + 1) (transition (sc₀ n) r st x) v) -
              dlongObservable n m r st v -
              (dlongTarget n m (r + 1) v - dlongTarget n m r v) ≤
            (certifiedPlan cutoff0 eta0 n).increment r * (C * (n : ℝ) ^ (-(eta0 / 18))) := by
  let K := qlongBConst / certifiedHarmonicLower
  have hK : 0 ≤ K := div_nonneg qlongBConst_nonneg certifiedHarmonicLower_pos.le
  let C := 2 * (K + 1) * (C₀ + 17) + 1
  refine ⟨C, add_nonneg (mul_nonneg (mul_nonneg zero_le_two (add_nonneg hK zero_le_one))
    (add_nonneg hC₀ (by norm_num))) zero_le_one, ?_⟩
  let b : ℝ := 5 / 72 * eta0
  have hb : 0 < b := by norm_num [b, eta0]
  have hlim : Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-b)) atTop (𝓝 0) := by
    have h0 := tendsto_natCast_rpow_neg_atTop hb
    have h1 := tendsto_log_pow_mul_rpow_neg_atTop 1 hb
    have h2 := tendsto_log_pow_mul_rpow_neg_atTop 2 hb
    have h := (h0.add (h1.const_mul 2)).add h2
    rw [mul_zero, add_zero, add_zero] at h
    refine h.congr fun n => ?_
    rw [pow_one]
    ring
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    dlong_vertexProxy_expect_le, sampling_le_of_P_or_zero, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active, hlim.eventually_le_const zero_lt_one] with
    n hn3 hcut hproxyExp hsamp hlongPos hlongRatio hlogpow
  intro r m hrm hm st hreach hgp v hv hvraw hobs
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hrR : r < R₀ n := hrm.trans hm
  have hcutn := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hP0 : (r = 0 ∧ st = initial) ∨ P n r st := by
    cases r with
    | zero => exact Or.inl ⟨rfl, (reachable_replay (sc₀ n) 0 st hreach).symm⟩
    | succ r =>
      have h := hgp r (Nat.lt_succ_self r)
      rw [reachable_replay (sc₀ n) (r + 1) st hreach] at h
      exact Or.inr h
  let plan := certifiedPlan cutoff0 eta0 n
  let sc := schedule plan
  have hsc : sc = sc₀ n := NibbleMedLineGamma.schedule_certifiedPlan_eq n
  have hrect : plan.rectangle m = (sc₀ n).rectangle m := certifiedPlan_rectangle_eq n m
  let L := 1 + Real.log (n : ℝ)
  have hL : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg hnR]
  let a := plan.increment r
  have ha : 0 ≤ a := certified_increment_nonneg n r
  have ha1 : a ≤ 1 := by
    rw [show a = (sc₀ n).increment r from NibbleMedLineGamma.certifiedPlan_increment_eq n r]
    exact (certifiedSchedule_increment_le cutoff0 eta0 n r hn1).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
  let Pwr := (n : ℝ) ^ (-(eta0 / 8))
  have hPwr : 0 ≤ Pwr := Real.rpow_nonneg hn_pos.le _
  let ε := K * (a * L * Pwr)
  have hε : 0 ≤ ε := mul_nonneg hK (mul_nonneg (mul_nonneg ha (zero_le_one.trans hL)) hPwr)
  have hlong := hlongPos r st hreach hgp
  have hhalf : ∀ z : (sc₀ n).grid, sampling (sc₀ n) r st z.val ≤ 1 / 2 :=
    fun z => (hsamp r st hP0).2 z.val
  have hR := longRatio_ne_zero_of_sampling_le_half hhalf
  have hact (w : Point) (hw : w ∈ openInRectangle sc st (plan.rectangle m)) :
      w ∈ activeVertices n r ∧ OpenFlipWitness.IsOpen (st.raw : Set Point) w := by
    obtain ⟨_, hwm, ho⟩ := (mem_openInRectangle _ _ _ _).mp hw
    rw [hrect] at hwm
    exact ⟨activeVertices_anti hrm.le (rectangle_subset_activeVertices n m hwm), ho⟩
  have hproxy (w : Point) (hw : w ∈ openInRectangle sc st (plan.rectangle m)) (x : sc.grid → Bool) :
      0 ≤ vertexProxy plan r m st w x :=
    (certified_vertexProxy_range hcutn hrm st w
      (hlongRatio r hrR st hreach hP0 w (hact w hw).1 (hact w hw).2) x).1
  have hmean (w : Point) (hw : w ∈ openInRectangle sc st (plan.rectangle m)) :
      expect (roundProbs sc r st) (vertexProxy plan r m st w) ≤
        (1 + ε) * vertexHarmonic plan st.raw r m w := by
    have h := hproxyExp r hrR st hreach hgp m hrm w (hact w hw).1 (hact w hw).2
    have hwH := (certified_vertexHarmonic_bounds hcutn hrm.le st w (hact w hw).2).1
    have hε' := mul_le_mul_of_nonneg_left hwH hε
    have hid : ε * certifiedHarmonicLower = qlongBConst * a * L * Pwr := by
      dsimp only [ε, K]
      have hdiv := div_mul_cancel₀ qlongBConst certifiedHarmonicLower_pos.ne'
      calc
        _ = (qlongBConst / certifiedHarmonicLower * certifiedHarmonicLower) * a * L * Pwr := by ring
        _ = _ := by rw [hdiv]
    rw [hid] at hε'
    change expect (roundProbs sc r st) (vertexProxy plan r m st w) ≤
      vertexHarmonic plan st.raw r m w + qlongBConst * a * L * Pwr at h
    rw [add_mul, one_mul]
    exact h.trans (add_le_add_right hε' _)
  let v' : sc.grid := ⟨v, (dlongSchedule_grid plan).symm ▸ (certifiedPlan_grid_eq n).symm ▸
    activeVertices_subset_grid n r hv⟩
  let Q := twoHorizonLongWeight plan (aStar0 n) r r m st v r m
  let X := dlongObservable n m r st v + a * Q
  let p := sampling (sc₀ n) r st v
  let E := expect (roundProbs (sc₀ n) r st)
    (fun x => dlongObservable n m (r + 1) (transition (sc₀ n) r st x) v)
  have hweighted := dlong_step_expect_weighted_le n r m st v' (1 + ε) hvraw hrm.le hcutn hcut
    (add_nonneg zero_le_one hε) hlong hR hproxy hmean
  have hweighted' : (1 - p) * E ≤ (1 + ε) * X := by
    let ob (sched : Schedule) := expect (roundProbs sched r st)
      (fun x => leaveOutLongWeight plan (aStar0 n) (r + 1) m (transition sched r st x) v (plan.rectangle m))
    change (1 - sampling sc r st v) * ob sc ≤ (1 + ε) * X at hweighted
    rw [hsc] at hweighted
    simpa only [ob, E, p, dlongObservable, hrect] using hweighted
  have hp0 : 0 ≤ p := sampling_nonneg _ _ _ _
    (by rw [← NibbleMedLineGamma.certifiedPlan_increment_eq n r]; exact ha)
    (by rw [← hsc]; exact schedule_shortSurvival_nonneg plan r v) (hlong v).le
  have hp1 : p ≤ 1 / 2 := (hsamp r st hP0).2 v
  have hp : p ≤ a * L * Pwr := by
    have hpw : (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) ≤ Pwr :=
      Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
    exact ((hsamp r st hP0).1 v).trans ((mul_le_mul_of_nonneg_left hpw ha).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha hL) hPwr))
  have hQ : Q ≤ 17 * L := by
    have hd := discreteLongPairWeight_le_16_qlong hn1
      (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1) v r m
    have hP1 : (n : ℝ) ^ (-(eta0 / 18)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
    rcases hP0 with ⟨rfl, rfl⟩ | hP
    · unfold Q
      rw [twoHorizonLongWeight_initial]
      exact hd.trans (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hL))
    · have h := P_qlong hP v hv r m m le_rfl hrm.le hrm.le hrR hm hm
      have h' : Q - discreteLongPairWeight plan (aStar0 n) v r m ≤ (n : ℝ) ^ (-(eta0 / 18)) :=
        (le_abs_self _).trans h
      change _ ≤ 16 * L at hd
      linarith only [h', hd, hP1, hL]
  have hX : X ≤ (C₀ + 17) * L := by
    have hQ' := (mul_le_mul_of_nonneg_left hQ ha).trans
      (mul_le_of_le_one_left (mul_nonneg (by norm_num) (zero_le_one.trans hL)) ha1)
    change dlongObservable n m r st v ≤ C₀ * L at hobs
    dsimp only [X]
    rw [add_mul]
    exact add_le_add hobs hQ'
  have hErr : (ε + p) * X ≤ (K + 1) * (C₀ + 17) * (a * (L ^ 2 * Pwr)) := by
    have hεp : ε + p ≤ (K + 1) * (a * L * Pwr) := by
      dsimp only [ε]
      rw [add_mul, one_mul]
      exact add_le_add_right hp _
    calc
      _ ≤ (ε + p) * ((C₀ + 17) * L) :=
        mul_le_mul_of_nonneg_left hX (add_nonneg hε hp0)
      _ ≤ (K + 1) * (a * L * Pwr) * ((C₀ + 17) * L) :=
        mul_le_mul_of_nonneg_right hεp (mul_nonneg (add_nonneg hC₀ (by norm_num)) (zero_le_one.trans hL))
      _ = _ := by ring
  have hrpow : L ^ 2 * Pwr ≤ (n : ℝ) ^ (-(eta0 / 18)) := by
    have heq : Pwr = (n : ℝ) ^ (-b) * (n : ℝ) ^ (-(eta0 / 18)) := by
      rw [← Real.rpow_add hn_pos]
      dsimp only [Pwr, b]
      congr 1
      ring
    rw [heq, ← mul_assoc]
    change L ^ 2 * (n : ℝ) ^ (-b) ≤ 1 at hlogpow
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hlogpow (Real.rpow_nonneg hn_pos.le _)
  let err := (K + 1) * (C₀ + 17) * (a * (n : ℝ) ^ (-(eta0 / 18)))
  have herr_nn : 0 ≤ err := mul_nonneg (mul_nonneg (add_nonneg hK zero_le_one)
    (add_nonneg hC₀ (by norm_num))) (mul_nonneg ha (Real.rpow_nonneg hn_pos.le _))
  have hErr' : (ε + p) * X ≤ err :=
    hErr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow ha)
      (mul_nonneg (add_nonneg hK zero_le_one) (add_nonneg hC₀ (by norm_num))))
  have hE : E - X ≤ 2 * err := by
    have h := (show (1 - p) * (E - X) ≤ (ε + p) * X by linarith only [hweighted']).trans hErr'
    have hp' : 0 < 1 - p := by linarith only [hp1]
    apply le_of_mul_le_mul_left _ hp'
    refine h.trans ?_
    nlinarith only [mul_nonneg (show 0 ≤ 1 / 2 - p by linarith only [hp1]) herr_nn]
  have hQstep := dlong_pair_increment_le hrm.le hm hv hP0
  change a * Q ≤ _ at hQstep
  change E - _ - _ ≤ _
  dsimp only [X] at hE
  calc
    _ ≤ 2 * err + a * (n : ℝ) ^ (-(eta0 / 18)) := by linarith only [hE, hQstep]
    _ = _ := by dsimp only [C, err]; ring


end NibbleDlongDrift
