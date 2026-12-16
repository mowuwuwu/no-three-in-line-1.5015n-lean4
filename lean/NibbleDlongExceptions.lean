import NibbleDlongBitExposure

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
open NibbleQlongJumpBounds NibbleDlongDrift NibbleDlongBitExposure
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleDlongExceptions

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

section GenericStoppedRoundUnion

private theorem expectationFrom_split_steps (sc : Schedule) (f : State → ℝ) :
    ∀ (a b k : ℕ) (st : State),
      expectationFrom sc f (a + b) k st =
        expectationFrom sc (fun s => expectationFrom sc f b (k + a) s) a k st := by
  intro a
  induction a with
  | zero =>
    intro b k st
    simp [expectationFrom]
  | succ a ih =>
    intro b k st
    rw [Nat.succ_add]
    simp only [expectationFrom]
    refine Finset.sum_congr rfl fun bits _ => ?_
    congr 1
    have h1 := ih b (k + 1) (transition sc k st bits)
    rwa [show k + 1 + a = k + (a + 1) by omega] at h1

private theorem expectationFrom_const_one (sc : Schedule)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v) :
    ∀ (m k : ℕ) (st : State), (∀ v, 0 ≤ st.longSurvival v) →
      expectationFrom sc (fun _ => (1 : ℝ)) m k st = 1 := by
  intro m
  induction m with
  | zero => intro _ _ _; rfl
  | succ m ih =>
    intro k st hlong
    simp only [expectationFrom]
    have hstep : ∀ bits : sc.grid → Bool,
        expectationFrom sc (fun _ => (1 : ℝ)) m (k + 1) (transition sc k st bits) = 1 := by
      intro bits
      exact ih (k + 1) (transition sc k st bits)
        (transition_longSurvival_nonneg sc k st hlong bits)
    simp_rw [hstep, mul_one]
    exact roundLaw_sum sc k st

private theorem decode_transition_at_candidate (sc : Schedule) (r : ℕ) (st : State)
    (bits : sc.grid → Bool) (u : sc.grid) (huC : u.val ∈ candidates sc r st) :
    decode (transition sc r st bits) r u.val = bits u := by
  unfold decode transition advance
  dsimp only
  have hnot : u.val ∉ st.raw := ((mem_candidates_iff _ _ _ _).mp huC).2.2.1
  by_cases hbu : bits u = true
  · have hd_mem : u.val ∈ drawn sc r st (liftBits sc.grid bits) :=
      Finset.mem_filter.mpr ⟨huC, by rw [liftBits_at]; exact hbu⟩
    simp [hd_mem, hnot, hbu]
  · have hd_not : u.val ∉ drawn sc r st (liftBits sc.grid bits) := by
      simp [drawn, liftBits_at, hbu]
    have hbf : bits u = false := Bool.eq_false_iff.mpr hbu
    simp [hd_not, hnot, hbf]

/-- Generic stopped union bound for a per-round bad event under `roundLaw`. -/
private theorem stopped_round_union_prob_le (sc : Schedule) (t : ℕ)
    (pre : ℕ → State → Prop) (bad : ℕ → State → (sc.grid → Bool) → Prop)
    (ind : ℕ → State → (sc.grid → Bool) → ℝ) (B : ℝ)
    (hB : 0 ≤ B)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (hind : ∀ r st bits, (bad r st bits → ind r st bits = 1) ∧ (¬ bad r st bits → ind r st bits = 0))
    (hcongr : ∀ r ≤ t, ∀ st bits,
      bad r st (fun u => decode (transition sc r st bits) r u.val) ↔ bad r st bits)
    (hstep : ∀ r ≤ t, ∀ st, Reachable sc r 0 initial st → pre r st →
      (∑ bits : sc.grid → Bool, roundLaw sc r st bits * ind r st bits) ≤ B)
    (outPred : State → Prop)
    (hout : ∀ out, outPred out →
      ∃ r ≤ t, pre r (run sc (decode out) r) ∧
        bad r (run sc (decode out) r) (fun u => decode out r u.val)) :
    expectationFrom sc (fun out => if outPred out then (1 : ℝ) else 0)
      (t + 1) 0 initial ≤ ((t + 1 : ℕ) : ℝ) * B := by
  let good : ℕ → State → Prop := fun q s =>
    ∀ r < q, r ≤ t →
      ¬ (pre r (run sc (decode s) r) ∧ bad r (run sc (decode s) r) (fun u => decode s r u.val))
  have hmain : ∀ q ≤ t + 1,
      expectationFrom sc (fun out => if good q out then (0 : ℝ) else 1) q 0 initial ≤
        (q : ℝ) * B := by
    intro q
    induction q with
    | zero =>
      intro _
      have hg0 : good 0 initial := fun r hr => absurd hr (Nat.not_lt_zero r)
      simp [expectationFrom, hg0]
    | succ q ih =>
      intro hqt1
      have hqt : q ≤ t := by omega
      rw [show q + 1 = q + 1 from rfl, expectationFrom_split_steps sc _ q 1 0 initial]
      have hpoint : ∀ st, Reachable sc q 0 initial st →
          expectationFrom sc (fun out => if good (q + 1) out then (0 : ℝ) else 1) 1 (0 + q) st ≤
            (if good q st then (0 : ℝ) else 1) + B := by
        intro st hreach
        rw [Nat.zero_add]
        simp only [expectationFrom]
        have hlong := reachable_longSurvival_nonneg sc q 0 initial st hreach (fun _ => zero_le_one)
        by_cases hgq : good q st
        · rw [ite_eq_left hgq, zero_add]
          by_cases hpre : pre q st
          · refine (Finset.sum_le_sum fun bits _ => ?_).trans (hstep q hqt st hreach hpre)
            refine mul_le_mul_of_nonneg_left ?_ (roundLaw_nonneg sc q st bits (hinc q) (hshort q) hlong)
            by_cases hbad : bad q st bits
            · rw [(hind q st bits).1 hbad]; split_ifs <;> norm_num
            · rw [(hind q st bits).2 hbad]
              have hg1 : good (q + 1) (transition sc q st bits) := by
                intro r hr hrt
                by_cases hrq : r < q
                · rw [run_decode_transition_eq_of_le sc q st bits hrq.le,
                    decode_transition_eq_of_lt sc q st bits hrq]
                  exact hgq r hrq hrt
                · have heq : r = q := by omega
                  subst r
                  rw [run_decode_transition_eq_of_le sc q st bits le_rfl,
                    reachable_replay sc q st hreach, hcongr q hqt st bits]
                  exact fun h => hbad h.2
              rw [ite_eq_left hg1]
          · have hzero : ∀ bits : sc.grid → Bool,
                (if good (q + 1) (transition sc q st bits) then (0 : ℝ) else 1) = 0 := by
              intro bits
              have hg1 : good (q + 1) (transition sc q st bits) := by
                intro r hr hrt
                by_cases hrq : r < q
                · rw [run_decode_transition_eq_of_le sc q st bits hrq.le,
                    decode_transition_eq_of_lt sc q st bits hrq]
                  exact hgq r hrq hrt
                · have heq : r = q := by omega
                  subst r
                  rw [run_decode_transition_eq_of_le sc q st bits le_rfl,
                    reachable_replay sc q st hreach]
                  exact fun h => hpre h.1
              rw [ite_eq_left hg1]
            simp only [hzero, mul_zero, Finset.sum_const_zero]
            exact hB
        · rw [ite_eq_right hgq]
          calc
            _ ≤ ∑ bits : sc.grid → Bool, roundLaw sc q st bits * 1 := by
              refine Finset.sum_le_sum fun bits _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                  (roundLaw_nonneg sc q st bits (hinc q) (hshort q) hlong)
            _ = 1 := by simp_rw [mul_one]; exact roundLaw_sum sc q st
            _ ≤ 1 + B := le_add_of_nonneg_right hB
      have h1 := expectationFrom_le_of_reachable sc _ _ q 0 initial
        (fun r _ _ => hinc r) (fun r _ _ => hshort r) (fun _ => zero_le_one) hpoint
      rw [SubPoissonMomentClosures.expectationFrom_add] at h1
      have hconst : expectationFrom sc (fun _ => B) q 0 initial = B := by
        have hz : (fun _ : State => B) = fun _ => B * (1 : ℝ) := funext fun _ => (mul_one B).symm
        rw [hz, SubPoissonMomentClosures.expectationFrom_const_mul,
          expectationFrom_const_one sc hinc hshort q 0 initial (fun _ => zero_le_one), mul_one]
      rw [hconst] at h1
      have ih' := ih (by omega)
      push_cast
      linarith
  have hfinal := hmain (t + 1) le_rfl
  refine (expectationFrom_le_of_le sc _ _ (t + 1) 0 initial
    (fun r _ _ => hinc r) (fun r _ _ => hshort r) (fun _ => zero_le_one) ?_).trans hfinal
  intro out
  by_cases hex : outPred out
  · rw [ite_eq_left hex]
    have hng : ¬ good (t + 1) out := by
      intro hg
      obtain ⟨r, hrt, hpr, hbr⟩ := hout out hex
      exact hg r (by omega) hrt ⟨hpr, hbr⟩
    rw [ite_eq_right hng]
  · rw [ite_eq_right hex]
    split_ifs <;> norm_num

end GenericStoppedRoundUnion

section LineAndInputBounds

private theorem cq_initial (n : ℕ) : Cq n 0 initial := by
  intro j _
  have h0 : (hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2) ∩
      initial.raw).card = 0 := by
    simp [initial]
  rw [h0, Nat.cast_zero]
  exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- Inverse compensator bound on `openInRectangle` of any future rectangle `m ≥ r`. -/
theorem dlong_inv_compensator_le_of_P0 {n r m : ℕ} {st : State}
    (hn1 : 1 ≤ n) (hrm : r ≤ m)
    (hP0 : (r = 0 ∧ st = initial) ∨ P n r st) :
    ∀ w ∈ openInRectangle (sc₀ n) st ((sc₀ n).rectangle m),
      1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) ≤ (n : ℝ) ^ (-(9 * eta0 / 10)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hside := sc₀_side_eq n
  intro w hw
  rcases hP0 with ⟨rfl, rfl⟩ | hP
  · have hc : compensator (sc₀ n) 0 initial w = 1 := by
      change compensator (certifiedSchedule cutoff0 eta0 n) 0 initial w = 1
      rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n]
      exact schedule_compensator_initial _ _
    rw [hc, mul_one, hside, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
  · have hw_rect : w ∈ (sc₀ n).rectangle m := ((mem_openInRectangle _ _ _ _).mp hw).2.1
    have hact : w ∈ activeVertices n r :=
      activeVertices_anti hrm (rectangle_subset_activeVertices n m hw_rect)
    have hδ : (sc₀ n).increment r ≤ ((sc₀ n).side : ℝ) ^ (-eta0 / 5) := by
      rw [hside]
      exact certifiedSchedule_increment_le cutoff0 eta0 n r hn1
    have h := NibbleReplayBridge.G4_inv_compensator_le (sc₀ n) r st w
      (by rw [hside]; exact hnR) eta0_pos alpha_le_one_sub_eta0 hδ
      (by rw [hside]; exact P_g2 hP w hact)
    simpa only [hside] using h

/-- If a line has an open eligible point, it contains at most one raw point. -/
private theorem line_raw_card_le_one_of_eligible_nonempty {n r : ℕ} {st : State}
    {z d : Point} (hd_ne : d ≠ (0, 0))
    (hne : (eligible (sc₀ n) r st (lineVertices (sc₀ n).grid z d)).Nonempty) :
    (lineVertices (certifiedPlan cutoff0 eta0 n).grid z d ∩ st.raw).card ≤ 1 := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨huC, huL⟩ := Finset.mem_inter.mp hu
  have hu_open : OpenFlipWitness.IsOpen (st.raw : Set Point) u :=
    ((mem_candidates_iff _ _ _ _).mp huC).2.2
  have hud : detFromLine z d u = 0 := (Finset.mem_filter.mp huL).2
  by_contra! hbad
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hbad)
  obtain ⟨haL, haR⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbL, hbR⟩ := Finset.mem_inter.mp hb
  have hau : a ≠ u := fun h => hu_open.1 (h ▸ haR)
  have hbu : b ≠ u := fun h => hu_open.1 (h ▸ hbR)
  have had : detFromLine z d a = 0 := (Finset.mem_filter.mp haL).2
  have hbd : detFromLine z d b = 0 := (Finset.mem_filter.mp hbL).2
  have hda : detFromLine u d a = 0 := by
    unfold detFromLine at hud had ⊢; linear_combination had - hud
  have hdb : detFromLine u d b = 0 := by
    unfold detFromLine at hud hbd ⊢; linear_combination hbd - hud
  have hdet : det u a b = 0 :=
    (det_eq_zero_iff_detFromLine_eq_zero hd_ne hau hda b).mpr hdb
  exact hu_open.2 a haR b hbR hab hdet

/-- Uniform hitting-weight bound for any direction `d` through any grid point `z`
(without requiring `z` to be open). -/
theorem dlong_line_hittingWeight_le :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st →
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      ∀ z ∈ RawNibbleTarget.grid n, ∀ d ∈ shortDirections n,
        hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d) ≤ wMaxConst ∧
        (cutoff0 < directionSize d → directionSize d ≤ aStar0 n →
          hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d) ≤
            2 * g3K / (directionSize d : ℝ) + g3Floor n) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0] with n hn3 hcut hsetup
  obtain ⟨_, _, _, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have haStar_n : aStar0 n ≤ n := NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1
  have hcut_n : cutoff0 ≤ n := hcut.trans haStar_n
  have hgrid := sc₀_grid_eq n
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  intro r hr st hreach hst z hzG d hd_mem
  obtain ⟨hd_le_n, hd_prim, hd_pos, hd_ne⟩ := shortDirection_data hd_mem
  have hd_or := (mem_shortDirections_iff.mp hd_mem).2.2
  have ha1 : (1 : ℝ) ≤ directionSize d := by exact_mod_cast hd_pos
  have h2_le_w : 2 ≤ wMaxConst := by
    unfold wMaxConst
    have : 2 ≤ 2 * g3K + 1 := by unfold g3K; linarith [eta0_pos]
    linarith [le_max_right (2 * g3ShortK + 2 * Real.exp UShort) (2 * g3K + 1)]
  have h2_le_2g3K : 2 ≤ 2 * g3K := by unfold g3K; linarith [eta0_pos]
  rcases (eligible (sc₀ n) r st (lineVertices (sc₀ n).grid z d)).eq_empty_or_nonempty with hemp | hne
  · have hw0 : hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d) = 0 := by
      unfold hittingWeight; rw [hemp, Finset.sum_empty]
    rw [hw0]
    refine ⟨wMaxConst_pos.le, fun _ _ => add_nonneg (div_nonneg (by linarith [g3K_nonneg]) (Nat.cast_nonneg _)) (g3Floor_nonneg n)⟩
  · rcases hst with ⟨rfl, rfl⟩ | hP
    · have h0 : hittingWeight (sc₀ n) 0 initial (lineVertices (sc₀ n).grid z d) ≤
          2 / (directionSize d : ℝ) := by
        unfold hittingWeight eligible
        have hcomp : ∀ u ∈ candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid z d,
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial u) = 1 / (n : ℝ) := by
          intro u _
          have hc : compensator (sc₀ n) 0 initial u = 1 := by
            change compensator (certifiedSchedule cutoff0 eta0 n) 0 initial u = 1
            rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n]
            exact schedule_compensator_initial _ _
          rw [hc, mul_one, sc₀_side_eq]
        rw [Finset.sum_congr rfl hcomp, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hsub0 : candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid z d ⊆
            lineVertices (RawNibbleTarget.grid n ∩ (sc₀ n).rectangle 0) z d := by
          intro u hu
          obtain ⟨huC, huL⟩ := Finset.mem_inter.mp hu
          have hC := (mem_candidates_iff _ _ _ _).mp huC
          exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hgrid ▸ hC.1, hC.2.1⟩, (Finset.mem_filter.mp huL).2⟩
        exact (div_le_div_of_nonneg_right
          (show ((candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid z d).card : ℝ) ≤
              (lineVertices (RawNibbleTarget.grid n ∩ (sc₀ n).rectangle 0) z d).card by
            exact_mod_cast Finset.card_le_card hsub0)
          (Nat.cast_nonneg n)).trans
          (lineVertices_rect_card_div_le_dir hn1 ((sc₀ n).rectangle 0) z d hd_prim hd_pos hd_le_n)
      refine ⟨h0.trans ((div_le_self (by norm_num) ha1).trans h2_le_w), fun _ _ => ?_⟩
      have h2g : 2 / (directionSize d : ℝ) ≤ 2 * g3K / (directionSize d : ℝ) :=
        div_le_div_of_nonneg_right h2_le_2g3K (Nat.cast_nonneg _)
      exact h0.trans (h2g.trans (le_add_of_nonneg_right (g3Floor_nonneg n)))
    · have hcard_le1 := line_raw_card_le_one_of_eligible_nonempty hd_ne hne
      by_cases hds : directionSize d ≤ cutoff0
      · have hd_cut : d ∈ shortDirections cutoff0 := mem_shortDirections_iff.mpr ⟨hds, hd_prim, hd_or⟩
        have hcap := hittingWeight_le_of_G3short hcut_n (P_g3short hP) hzG hd_cut hcard_le1
        rw [mul_div_assoc] at hcap
        have hdiv : ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
            (certifiedPlan cutoff0 eta0 n).rectangle r) z d).card : ℝ) /
            (certifiedPlan cutoff0 eta0 n).side ≤ 2 := by
          rw [hplan_grid, hplan_side]
          exact lineVertices_rect_card_div_le_two hn1 hcut_n
            ((certifiedPlan cutoff0 eta0 n).rectangle r) z d hd_cut
        have hfl_le : g3ShortFloor n ≤ 2 * Real.exp UShort := by
          unfold g3ShortFloor g3Floor
          have hle1 : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
          nlinarith [Real.exp_pos UShort]
        refine ⟨?_, fun hgt _ => absurd hds (not_le_of_gt hgt)⟩
        rw [hgrid, ← hplan_grid]
        have hstep1 : hittingWeight (sc₀ n) r st (lineVertices (certifiedPlan cutoff0 eta0 n).grid z d) ≤
            g3ShortK * 2 + 2 * Real.exp UShort :=
          hcap.trans (add_le_add (mul_le_mul_of_nonneg_left hdiv g3ShortK_nonneg) hfl_le)
        have hstep2 : g3ShortK * 2 + 2 * Real.exp UShort ≤ wMaxConst := by
          unfold wMaxConst
          exact (show g3ShortK * 2 + 2 * Real.exp UShort = 2 * g3ShortK + 2 * Real.exp UShort by ring).le.trans
            ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
        exact hstep1.trans hstep2
      · by_cases hdm : directionSize d ≤ aStar0 n
        · have hd_med : d ∈ (shortDirections (aStar0 n)).filter (fun x => cutoff0 < directionSize x) :=
            Finset.mem_filter.mpr ⟨mem_shortDirections_iff.mpr ⟨hdm, hd_prim, hd_or⟩, by omega⟩
          have hcap := P_g3 hP z hzG d hd_med hcard_le1
          rw [mul_div_assoc] at hcap
          have hdiv : ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
              (certifiedPlan cutoff0 eta0 n).rectangle r) z d).card : ℝ) /
              (certifiedPlan cutoff0 eta0 n).side ≤ 2 / (directionSize d : ℝ) := by
            rw [hplan_grid, hplan_side]
            exact lineVertices_rect_card_div_le_dir hn1
              ((certifiedPlan cutoff0 eta0 n).rectangle r) z d hd_prim hd_pos (hdm.trans haStar_n)
          have hmed_bound : hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d) ≤
              2 * g3K / (directionSize d : ℝ) + g3Floor n := by
            rw [hgrid, ← hplan_grid]
            have h1 := mul_le_mul_of_nonneg_left hdiv g3K_nonneg
            have h2 : g3K * (2 / (directionSize d : ℝ)) = 2 * g3K / (directionSize d : ℝ) := by ring
            rw [h2] at h1
            exact hcap.trans (add_le_add h1 le_rfl)
          have hfl1 : g3Floor n ≤ 1 := by
            unfold g3Floor
            exact Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
          have hdiv2 : 2 * g3K / (directionSize d : ℝ) ≤ 2 * g3K :=
            div_le_self (by linarith [g3K_nonneg]) ha1
          refine ⟨?_, fun _ _ => hmed_bound⟩
          have hstep2 : 2 * g3K + 1 ≤ wMaxConst := by
            unfold wMaxConst; exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
          exact (hmed_bound.trans (add_le_add hdiv2 hfl1)).trans hstep2
        · refine ⟨?_, fun _ hle => absurd hle hdm⟩
          obtain ⟨u, hu⟩ := hne
          obtain ⟨huC, huL⟩ := Finset.mem_inter.mp hu
          have huG : u ∈ RawNibbleTarget.grid n := hgrid ▸ ((mem_candidates_iff _ _ _ _).mp huC).1
          by_cases huz : u = z
          · -- Only `z` can be on the line if all other points fail, wait: pick any point ≠ z if possible
            by_cases hall : ∀ x ∈ eligible (sc₀ n) r st (lineVertices (sc₀ n).grid z d), x = z
            · unfold hittingWeight
              have hsub1 : eligible (sc₀ n) r st (lineVertices (sc₀ n).grid z d) ⊆ {z} := fun x hx =>
                Finset.mem_singleton.mpr (hall x hx)
              have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
              have hinv_z : 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st z) ≤ 1 := by
                have hz_rect : z ∈ (sc₀ n).rectangle r := huz ▸ ((mem_candidates_iff _ _ _ _).mp huC).2.1
                have hinv := dlong_inv_compensator_le_of_P0 hn1 le_rfl (Or.inr hP) z
                  (by rw [openInRectangle_current]; exact huz ▸ huC)
                exact hinv.trans (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
              calc
                _ ≤ ∑ x ∈ ({z} : Finset Point),
                    1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st x) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun x _ _ =>
                    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r x) (hlong x)))
                _ = 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st z) := Finset.sum_singleton _ _
                _ ≤ 1 := hinv_z
                _ ≤ wMaxConst := by linarith
            · push Not at hall
              obtain ⟨x, hx, hxz⟩ := hall
              obtain ⟨hxC, hxL⟩ := Finset.mem_inter.mp hx
              have hxG : x ∈ RawNibbleTarget.grid n := hgrid ▸ ((mem_candidates_iff _ _ _ _).mp hxC).1
              have hxd : detFromLine z d x = 0 := (Finset.mem_filter.mp hxL).2
              have hstep_eq : stepSize z x = directionSize d := by
                obtain ⟨d', hd'_s, hd'_nd, hd'_det⟩ := canonical_dir_of_pair z x hxz
                obtain ⟨_, hd'_prim, hd'_or⟩ := mem_shortDirections_iff.mp hd'_s
                have h1' : d'.1 * (x.2 - z.2) = d'.2 * (x.1 - z.1) := by unfold detFromLine at hd'_det; linarith
                have h2' : d.1 * (x.2 - z.2) = d.2 * (x.1 - z.1) := by unfold detFromLine at hxd; linarith
                have hcross : d'.1 * d.2 = d'.2 * d.1 := by
                  have ha : (x.1 - z.1) * (d'.1 * d.2 - d'.2 * d.1) = 0 := by linear_combination d.1 * h1' - d'.1 * h2'
                  have hb : (x.2 - z.2) * (d'.1 * d.2 - d'.2 * d.1) = 0 := by linear_combination d.2 * h1' - d'.2 * h2'
                  rcases mul_eq_zero.mp ha with hzx | hc
                  · rcases mul_eq_zero.mp hb with hzy | hc
                    · exfalso; apply hxz; ext <;> omega
                    · linarith
                  · linarith
                have hmul : d'.1.natAbs * d.2.natAbs = d'.2.natAbs * d.1.natAbs := by
                  have := congrArg Int.natAbs hcross; simpa [Int.natAbs_mul] using this
                have hd'_cop : Nat.Coprime d'.1.natAbs d'.2.natAbs :=
                  Nat.coprime_iff_gcd_eq_one.mpr hd'_prim
                have hd_cop : Nat.Coprime d.1.natAbs d.2.natAbs :=
                  Nat.coprime_iff_gcd_eq_one.mpr hd_prim
                have hx_nat : d'.1.natAbs = d.1.natAbs :=
                  Nat.dvd_antisymm (hd'_cop.dvd_of_dvd_mul_left ⟨d.2.natAbs, by linarith⟩)
                    (hd_cop.dvd_of_dvd_mul_left ⟨d'.2.natAbs, by linarith⟩)
                have hy_nat : d'.2.natAbs = d.2.natAbs :=
                  Nat.dvd_antisymm (hd'_cop.symm.dvd_of_dvd_mul_left ⟨d.1.natAbs, by linarith⟩)
                    (hd_cop.symm.dvd_of_dvd_mul_left ⟨d'.1.natAbs, by linarith⟩)
                have hd_eq : d' = d := by
                  rcases hd'_or with hx1 | rfl <;> rcases hd_or with hx1' | rfl
                  · have h1eq : d'.1 = d.1 := by omega
                    have h2eq : d'.2 = d.2 := mul_left_cancel₀ (by omega : d'.1 ≠ 0) (by rw [← h1eq] at hcross; linarith)
                    exact Prod.ext h1eq h2eq
                  · exfalso; simp at hx_nat hy_nat; omega
                  · exfalso; simp at hx_nat hy_nat; omega
                  · rfl
                rw [← directionSize_normalizedDirection_eq_stepSize, ← hd'_nd, hd_eq]
              have hline_eq : lineVertices (sc₀ n).grid z d = NibbleConcreteG2Closure.g2Line n (z, x) := by
                ext y
                simp only [lineVertices, NibbleConcreteG2Closure.g2Line, Finset.mem_filter, hgrid]
                exact and_congr_right fun _ => (det_eq_zero_iff_detFromLine_eq_zero hd_ne hxz hxd y).symm
              rw [hline_eq]
              have hcap := P_g2line hP (z, x) (Finset.mem_product.mpr ⟨hzG, hxG⟩) (by rw [hstep_eq]; omega)
              exact hcap.trans ((Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])).trans (by linarith))
          · have hud : detFromLine z d u = 0 := (Finset.mem_filter.mp huL).2
            have hstep_eq : stepSize z u = directionSize d := by
              obtain ⟨d', hd'_s, hd'_nd, hd'_det⟩ := canonical_dir_of_pair z u huz
              obtain ⟨_, hd'_prim, hd'_or⟩ := mem_shortDirections_iff.mp hd'_s
              have h1' : d'.1 * (u.2 - z.2) = d'.2 * (u.1 - z.1) := by unfold detFromLine at hd'_det; linarith
              have h2' : d.1 * (u.2 - z.2) = d.2 * (u.1 - z.1) := by unfold detFromLine at hud; linarith
              have hcross : d'.1 * d.2 = d'.2 * d.1 := by
                have ha : (u.1 - z.1) * (d'.1 * d.2 - d'.2 * d.1) = 0 := by linear_combination d.1 * h1' - d'.1 * h2'
                have hb : (u.2 - z.2) * (d'.1 * d.2 - d'.2 * d.1) = 0 := by linear_combination d.2 * h1' - d'.2 * h2'
                rcases mul_eq_zero.mp ha with hzx | hc
                · rcases mul_eq_zero.mp hb with hzy | hc
                  · exfalso; apply huz; ext <;> omega
                  · linarith
                · linarith
              have hmul : d'.1.natAbs * d.2.natAbs = d'.2.natAbs * d.1.natAbs := by
                have := congrArg Int.natAbs hcross; simpa [Int.natAbs_mul] using this
              have hd'_cop : Nat.Coprime d'.1.natAbs d'.2.natAbs :=
                Nat.coprime_iff_gcd_eq_one.mpr hd'_prim
              have hd_cop : Nat.Coprime d.1.natAbs d.2.natAbs :=
                Nat.coprime_iff_gcd_eq_one.mpr hd_prim
              have hx_nat : d'.1.natAbs = d.1.natAbs :=
                Nat.dvd_antisymm (hd'_cop.dvd_of_dvd_mul_left ⟨d.2.natAbs, by linarith⟩)
                  (hd_cop.dvd_of_dvd_mul_left ⟨d'.2.natAbs, by linarith⟩)
              have hy_nat : d'.2.natAbs = d.2.natAbs :=
                Nat.dvd_antisymm (hd'_cop.symm.dvd_of_dvd_mul_left ⟨d.1.natAbs, by linarith⟩)
                  (hd_cop.symm.dvd_of_dvd_mul_left ⟨d'.1.natAbs, by linarith⟩)
              have hd_eq : d' = d := by
                rcases hd'_or with hx1 | rfl <;> rcases hd_or with hx1' | rfl
                · have h1eq : d'.1 = d.1 := by omega
                  have h2eq : d'.2 = d.2 := mul_left_cancel₀ (by omega : d'.1 ≠ 0) (by rw [← h1eq] at hcross; linarith)
                  exact Prod.ext h1eq h2eq
                · exfalso; simp at hx_nat hy_nat; omega
                · exfalso; simp at hx_nat hy_nat; omega
                · rfl
              rw [← directionSize_normalizedDirection_eq_stepSize, ← hd'_nd, hd_eq]
            have hline_eq : lineVertices (sc₀ n).grid z d = NibbleConcreteG2Closure.g2Line n (z, u) := by
              ext y
              simp only [lineVertices, NibbleConcreteG2Closure.g2Line, Finset.mem_filter, hgrid]
              exact and_congr_right fun _ => (det_eq_zero_iff_detFromLine_eq_zero hd_ne huz hud y).symm
            rw [hline_eq]
            have hcap := P_g2line hP (z, u) (Finset.mem_product.mpr ⟨hzG, huG⟩) (by rw [hstep_eq]; omega)
            exact hcap.trans ((Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])).trans (by linarith))

/-- Current-round sampling mass along any line `L(z, w)` is bounded by `inc r * wMaxConst`. -/
theorem dlong_current_line_sample_le :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st →
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      ∀ z w : Point, z ∈ RawNibbleTarget.grid n → w ∈ RawNibbleTarget.grid n → z ≠ w →
        (∑ u ∈ (candidates (sc₀ n) r st).filter (fun u => u ≠ z ∧ u ≠ w ∧ det z w u = 0),
          sampling (sc₀ n) r st u) ≤ (sc₀ n).increment r * wMaxConst := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    dlong_line_hittingWeight_le] with n hn3 hsetup hhit
  obtain ⟨_, hgrid, hinc, hshort⟩ := hsetup
  intro r hr st hreach hP0 z w hzG hwG hzw
  have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
  obtain ⟨d, hd_s, hd_nd, hd_det⟩ := canonical_dir_of_pair z w hzw.symm
  obtain ⟨_, hd_prim, _, hd_ne⟩ := shortDirection_data hd_s
  have hd_lt : directionSize d < n := hd_nd ▸ directionSize_normalizedDirection_lt
    ((RawNibbleTarget.mem_grid_iff n z).mp hzG) ((RawNibbleTarget.mem_grid_iff n w).mp hwG) hzw.symm
  have hd_n : d ∈ shortDirections n :=
    mem_shortDirections_iff.mpr ⟨hd_lt.le, hd_prim, (mem_shortDirections_iff.mp hd_s).2.2⟩
  have hsub : (candidates (sc₀ n) r st).filter (fun u => u ≠ z ∧ u ≠ w ∧ det z w u = 0) ⊆
      eligible (sc₀ n) r st (lineVertices (sc₀ n).grid z d) := by
    intro u hu
    obtain ⟨huC, _, _, hdet⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_inter.mpr ⟨huC, Finset.mem_filter.mpr
      ⟨((mem_candidates_iff _ _ _ _).mp huC).1,
        (det_eq_zero_iff_detFromLine_eq_zero hd_ne hzw.symm hd_det u).mp hdet⟩⟩
  calc
    _ ≤ ∑ u ∈ (candidates (sc₀ n) r st).filter (fun u => u ≠ z ∧ u ≠ w ∧ det z w u = 0),
          (sc₀ n).increment r * (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st u)) :=
      Finset.sum_le_sum fun u _ => sampling_le_increment_mul_inverse _ _ _ _ (hinc r) (hshort r u) (hlong u)
    _ ≤ (sc₀ n).increment r * hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d) := by
      unfold hittingWeight; rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
        mul_nonneg (hinc r) (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r u) (hlong u))))
    _ ≤ (sc₀ n).increment r * wMaxConst :=
      mul_le_mul_of_nonneg_left (hhit r hr st hreach hP0 z hzG d hd_n).1 (hinc r)

private theorem activeLongNeighborhood_weight_le_futureActiveWeight {n r m : ℕ} {st : State}
    (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w) (hlong : ∀ w, 0 ≤ st.longSurvival w)
    (v : Point) :
    (∑ w ∈ activeLongNeighborhood (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m),
      1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)) ≤
      futureActiveWeight n r st m v := by
  unfold futureActiveWeight
  have hsub : activeLongNeighborhood (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m) ⊆
      (sc₀ n).grid ∩ (sc₀ n).rectangle m := fun w hw =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
  refine (Finset.sum_congr rfl fun w hw => ?_).le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => by
      split_ifs
      · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
      · exact le_rfl)
  obtain ⟨hwO, hwv, _, hcard⟩ := Finset.mem_filter.mp hw
  have ho := (Finset.mem_filter.mp hwO).2
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (witnesses st v w).card by omega)
  obtain ⟨huR, huv, hdet⟩ := Finset.mem_filter.mp hu
  have huw : u ≠ w := fun h => ho.1 (h ▸ huR)
  have hdet' : det w v u = 0 := by unfold det at hdet ⊢; linear_combination -hdet
  exact (ite_eq_left ⟨ho, hwv, u, huR, huw, huv, hdet'⟩).symm

private theorem activeNeighborhood_weight_le_futureActiveWeight {n r m : ℕ} {st : State}
    (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w) (hlong : ∀ w, 0 ≤ st.longSurvival w)
    (z : Point) :
    (∑ w ∈ activeNeighborhood (sc₀ n) r st z ((sc₀ n).rectangle m),
      1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)) ≤
      futureActiveWeight n r st m z := by
  unfold futureActiveWeight
  have hsub : activeNeighborhood (sc₀ n) r st z ((sc₀ n).rectangle m) ⊆
      (sc₀ n).grid ∩ (sc₀ n).rectangle m := fun w hw =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
  refine (Finset.sum_congr rfl fun w hw => ?_).le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => by
      split_ifs
      · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
      · exact le_rfl)
  obtain ⟨hwO, hwz, hcard⟩ := Finset.mem_filter.mp hw
  have ho := (Finset.mem_filter.mp hwO).2
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (witnesses st z w).card by omega)
  obtain ⟨huR, huz, hdet⟩ := Finset.mem_filter.mp hu
  have huw : u ≠ w := fun h => ho.1 (h ▸ huR)
  have hdet' : det w z u = 0 := by unfold det at hdet ⊢; linear_combination -hdet
  exact (ite_eq_left ⟨ho, hwz, u, huR, huw, huz, hdet'⟩).symm

end LineAndInputBounds

section Event4Exception

/-- Threshold for Event 4 (`dlongEx4`): `(1 + log n)^2 * n^(-eta0/8)`. -/
noncomputable def event4Thresh (n : ℕ) : ℝ :=
  (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8))

/-- Stopped Event 4 exception for `Comp.dlong` at horizon `t + 1` and target rectangle `m`. -/
def dlongEx4 (n t m : ℕ) (out : State) : Prop :=
  ∃ r ≤ t,
    let sr := run (sc₀ n) (decode out) r
    GoodPrefix (sc₀ n) (P n) r sr ∧
    ((r = 0 ∧ sr = initial) ∨ P n r sr) ∧
    qlongFutureGood n r m m sr ∧
    ∃ v ∈ RawNibbleTarget.grid n, ∃ z ∈ RawNibbleTarget.grid n,
      event4Thresh n <
        WeightedBernoulliChernoff.score
          (event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z)
          (fun u => decode out r u.val)

/-- Conditional first-moment bound for `event4Weight`. -/
theorem dlong_event4_mean_le :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st →
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      ∀ m, r ≤ m → m < R₀ n →
        qlongFutureGood n r m m st →
        ∀ v ∈ RawNibbleTarget.grid n, ∀ z ∈ RawNibbleTarget.grid n,
          (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r st u *
              event4Weight (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m) z u) ≤
            wMaxConst * (sc₀ n).increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    dlong_current_line_sample_le] with n hn3 hsetup hline
  obtain ⟨_, hgrid, hinc, hshort⟩ := hsetup
  intro r hr st hreach hP0 m hrm hmR hfg v hvG z hzG
  have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
  let Nv := activeLongNeighborhood (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m)
  let invW : Point → ℝ := fun w => 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)
  have hinv_nn : ∀ w, 0 ≤ invW w := fun w =>
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r w) (hlong w)))
  have hp_nn : ∀ u, 0 ≤ sampling (sc₀ n) r st u := fun u =>
    sampling_nonneg (sc₀ n) r st u (hinc r) (hshort r u) (hlong u)
  have hexch : (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r st u *
        event4Weight (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m) z u) =
      ∑ w ∈ Nv, invW w *
        (if w ≠ z then
          ∑ u ∈ (candidates (sc₀ n) r st).filter (fun u => u ≠ z ∧ u ≠ w ∧ det z w u = 0),
            sampling (sc₀ n) r st u
        else 0) := by
    have h1 : ∀ u : (sc₀ n).grid,
        roundProbs (sc₀ n) r st u * event4Weight (sc₀ n) r st (aStar0 n) v ((sc₀ n).rectangle m) z u =
        ∑ w ∈ Nv, if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ z ∧ w ≠ z ∧ w ≠ u.val ∧ det z u.val w = 0
          then invW w * sampling (sc₀ n) r st u.val else 0 := by
      intro u
      unfold roundProbs event4Weight
      by_cases hc : u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ z
      · rw [ite_eq_left hc, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : w ≠ z ∧ w ≠ u.val ∧ det z u.val w = 0
        · rw [ite_eq_left hw, ite_eq_left ⟨hc.1, hc.2, hw⟩, mul_comm]
        · rw [ite_eq_right hw]; symm; exact ite_eq_right (fun h => hw h.2.2)
      · rw [ite_eq_right hc, mul_zero]
        symm
        exact Finset.sum_eq_zero fun w _ => ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hwz : w ≠ z
    · rw [ite_eq_left hwz, Finset.mul_sum]
      rw [Finset.univ_eq_attach, Finset.sum_attach (sc₀ n).grid
        (fun u => if u ∈ candidates (sc₀ n) r st ∧ u ≠ z ∧ w ≠ z ∧ w ≠ u ∧ det z u w = 0
          then invW w * sampling (sc₀ n) r st u else 0)]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, huC, huz, _, hwu, hdet⟩
        exact ⟨huC, huz, hwu.symm, by rw [NibbleGammaSystem.det_swap_two, hdet, neg_zero]⟩
      · rintro ⟨huC, huz, huw, hdet⟩
        exact ⟨((mem_candidates_iff _ _ _ _).mp huC).1, huC, huz, hwz, huw.symm,
          by rw [NibbleGammaSystem.det_swap_two, hdet, neg_zero]⟩
    · rw [ite_eq_right hwz, mul_zero]
      exact Finset.sum_eq_zero fun u _ => ite_eq_right (fun h => hwz h.2.2.1)
  rw [hexch]
  have hinner : ∀ w ∈ Nv,
      invW w * (if w ≠ z then
          ∑ u ∈ (candidates (sc₀ n) r st).filter (fun u => u ≠ z ∧ u ≠ w ∧ det z w u = 0),
            sampling (sc₀ n) r st u
        else 0) ≤ invW w * ((sc₀ n).increment r * wMaxConst) := by
    intro w hw
    refine mul_le_mul_of_nonneg_left ?_ (hinv_nn w)
    split_ifs with hwz
    · have hwG : w ∈ RawNibbleTarget.grid n :=
        hgrid ▸ ((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw).1).1
      exact hline r hr st hreach hP0 z w hzG hwG hwz.symm
    · exact mul_nonneg (hinc r) wMaxConst_pos.le
  calc
    _ ≤ ∑ w ∈ Nv, invW w * ((sc₀ n).increment r * wMaxConst) := Finset.sum_le_sum hinner
    _ = (∑ w ∈ Nv, invW w) * ((sc₀ n).increment r * wMaxConst) := by rw [← Finset.sum_mul]
    _ ≤ futureActiveWeight n r st m v * ((sc₀ n).increment r * wMaxConst) :=
      mul_le_mul_of_nonneg_right (activeLongNeighborhood_weight_le_futureActiveWeight (hshort r) hlong v)
        (mul_nonneg (hinc r) wMaxConst_pos.le)
    _ ≤ ((1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400)) * ((sc₀ n).increment r * wMaxConst) :=
      mul_le_mul_of_nonneg_right (hfg.2.2 m (Or.inl rfl) v hvG) (mul_nonneg (hinc r) wMaxConst_pos.le)
    _ = wMaxConst * (sc₀ n).increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by ring

/-- Union tail bound for `dlongEx4` at horizon `t + 1`. -/
theorem dlongEx4_prob_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ m : ℕ, t + 1 ≤ m → m < R₀ n →
      expectationFrom (sc₀ n) (fun out => if dlongEx4 n t m out then (1 : ℝ) else 0)
          (t + 1) 0 initial ≤
        (R₀ n : ℝ) * (n : ℝ) ^ 4 * (n : ℝ) ^ (-35 : ℝ) := by
  have hcher := NibbleGammaSystem.eventually_chernoff_log_cube_le
    (C := Real.exp 1 * wMaxConst) (β := (29 : ℝ) / 400 * eta0) (c := 1) (A := 35)
    (by norm_num [eta0]) zero_lt_one (by norm_num)
  have hμ_small : Tendsto (fun n : ℕ => wMaxConst * (n : ℝ) ^ (-((29 : ℝ) / 400 * eta0))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop
      (show 0 < (29 : ℝ) / 400 * eta0 by norm_num [eta0])).const_mul wMaxConst
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    dlong_event4_mean_le, hcher, hμ_small.eventually_le_const zero_lt_one] with
    n hn3 hsetup hmean hcher_n hsmall
  obtain ⟨_, hgrid, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have h1log_pos : 0 < 1 + Real.log (n : ℝ) := zero_lt_one.trans_le h1log
  intro t ht m htm hmR
  let G := RawNibbleTarget.grid n
  let pre : ℕ → State → Prop := fun r sr =>
    GoodPrefix (sc₀ n) (P n) r sr ∧ ((r = 0 ∧ sr = initial) ∨ P n r sr) ∧ qlongFutureGood n r m m sr
  let bad : ℕ → State → ((sc₀ n).grid → Bool) → Prop := fun r sr bits =>
    ∃ v ∈ G, ∃ z ∈ G,
      event4Thresh n < WeightedBernoulliChernoff.score
        (event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z) bits
  have hcongr : ∀ r ≤ t, ∀ sr bits,
      bad r sr (fun u => decode (transition (sc₀ n) r sr bits) r u.val) ↔ bad r sr bits := by
    intro r _ sr bits
    have hsc (v z : Point) :
        WeightedBernoulliChernoff.score
          (event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z)
          (fun u => decode (transition (sc₀ n) r sr bits) r u.val) =
        WeightedBernoulliChernoff.score
          (event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z) bits := by
      unfold WeightedBernoulliChernoff.score
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases huC : u.val ∈ candidates (sc₀ n) r sr
      · dsimp only; rw [decode_transition_at_candidate (sc₀ n) r sr bits u huC]
      · simp [event4Weight, huC]
    simp only [bad, hsc]
  have hstep : ∀ r ≤ t, ∀ sr, Reachable (sc₀ n) r 0 initial sr → pre r sr →
      (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits * (if bad r sr bits then (1 : ℝ) else 0)) ≤
        (n : ℝ) ^ 4 * (n : ℝ) ^ (-35 : ℝ) := by
    intro r hrt sr hreach ⟨_, hP0, hfg⟩
    have hrR : r < R₀ n := by omega
    have hrm : r ≤ m := by omega
    have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial sr hreach (fun _ => zero_le_one)
    have hraw : sr.raw ⊆ (sc₀ n).grid :=
      reachable_raw_subset_grid (sc₀ n) r 0 initial sr (by simp [initial]) hreach
    have hCq : Cq n r sr := by
      rcases hP0 with ⟨rfl, rfl⟩ | hP
      · exact cq_initial n
      · exact P_cq hP
    have hinv := dlong_inv_compensator_le_of_P0 hn1 hrm hP0
    have hpt : ∀ bits : (sc₀ n).grid → Bool,
        (if bad r sr bits then (1 : ℝ) else 0) ≤
          ∑ v ∈ G, ∑ z ∈ G,
            if event4Thresh n ≤ WeightedBernoulliChernoff.score
                (event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z) bits
            then (1 : ℝ) else 0 := by
      intro bits
      by_cases hb : bad r sr bits
      · rw [ite_eq_left hb]
        obtain ⟨v, hvG, z, hzG, hgt⟩ := hb
        have h1 : (1 : ℝ) ≤ ∑ z' ∈ G, if event4Thresh n ≤ WeightedBernoulliChernoff.score
            (event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z') bits then (1 : ℝ) else 0 := by
          have hmem := Finset.single_le_sum
            (f := fun z' => if event4Thresh n ≤ WeightedBernoulliChernoff.score
                (event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z') bits then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hzG
          rwa [ite_eq_left hgt.le] at hmem
        refine h1.trans (Finset.single_le_sum
          (f := fun v' => ∑ z' ∈ G, if event4Thresh n ≤ WeightedBernoulliChernoff.score
              (event4Weight (sc₀ n) r sr (aStar0 n) v' ((sc₀ n).rectangle m) z') bits then (1 : ℝ) else 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hvG)
      · rw [ite_eq_right hb]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hper : ∀ v ∈ G, ∀ z ∈ G,
        (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
          (if event4Thresh n ≤ WeightedBernoulliChernoff.score
              (event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z) bits
            then (1 : ℝ) else 0)) ≤ (n : ℝ) ^ (-35 : ℝ) := by
      intro v hvG z hzG
      let wMax : ℝ := (n : ℝ) ^ (-(eta0 / 8))
      let μ₀ : ℝ := wMaxConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-((79 : ℝ) / 400 * eta0))
      have hwMax_pos : 0 < wMax := Real.rpow_pos_of_pos hn_pos _
      have hμ₀_pos : 0 < μ₀ := mul_pos (mul_pos wMaxConst_pos h1log_pos) (Real.rpow_pos_of_pos hn_pos _)
      have hinc_le : (sc₀ n).increment r ≤ (n : ℝ) ^ (-(eta0 / 5)) := by
        simpa only [neg_div] using certifiedSchedule_increment_le cutoff0 eta0 n r hn1
      have hmean_le : (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r sr u *
          event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z u) ≤ μ₀ := by
        refine (hmean r hrR sr hreach hP0 m hrm hmR hfg v hvG z hzG).trans ?_
        have h1 : wMaxConst * (sc₀ n).increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) ≤
            wMaxConst * (n : ℝ) ^ (-(eta0 / 5)) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
          have := mul_le_mul_of_nonneg_left hinc_le wMaxConst_pos.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this h1log_pos.le) (Real.rpow_nonneg hn_pos.le _)
        refine h1.trans_eq ?_
        have hexp : (n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (eta0 / 400) = (n : ℝ) ^ (-((79 : ℝ) / 400 * eta0)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        dsimp only [μ₀]
        calc
          _ = wMaxConst * (1 + Real.log (n : ℝ)) * ((n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (eta0 / 400)) := by ring
          _ = _ := by rw [hexp]
      have hdiv_eq : μ₀ / event4Thresh n =
          (wMaxConst / (1 + Real.log (n : ℝ))) * (n : ℝ) ^ (-((29 : ℝ) / 400 * eta0)) := by
        dsimp only [μ₀, event4Thresh]
        have hpow : (n : ℝ) ^ (-((79 : ℝ) / 400 * eta0)) / (n : ℝ) ^ (-(eta0 / 8)) =
            (n : ℝ) ^ (-((29 : ℝ) / 400 * eta0)) := by
          rw [← Real.rpow_sub hn_pos]; congr 1; ring
        rw [← hpow]
        field_simp [h1log_pos.ne', (Real.rpow_pos_of_pos hn_pos (-(eta0 / 8))).ne']
      have hμ_le_t : μ₀ ≤ event4Thresh n := by
        have ht_pos : 0 < event4Thresh n := mul_pos (pow_pos h1log_pos 2) hwMax_pos
        rw [← div_le_one ht_pos, hdiv_eq]
        have h1 : wMaxConst / (1 + Real.log (n : ℝ)) ≤ wMaxConst := div_le_self wMaxConst_pos.le h1log
        exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)).trans hsmall
      have htail := event4_tail_le (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z
        wMax μ₀ (event4Thresh n) (hinc r) (hshort r) hlong
        (fun u => dlong_event4_weight_le n r m sr v z u hn1 (hgrid.symm ▸ hvG) (hgrid.symm ▸ hzG)
          hraw hCq (hshort r) hlong hfg hinv)
        hwMax_pos hμ₀_pos hμ_le_t hmean_le
      refine htail.trans ?_
      have hb_le : Real.exp 1 * μ₀ / event4Thresh n ≤
          (Real.exp 1 * wMaxConst) * (n : ℝ) ^ (-((29 : ℝ) / 400 * eta0)) := by
        rw [mul_div_assoc, hdiv_eq]
        have h1 : wMaxConst / (1 + Real.log (n : ℝ)) ≤ wMaxConst := div_le_self wMaxConst_pos.le h1log
        calc
          _ ≤ Real.exp 1 * (wMaxConst * (n : ℝ) ^ (-((29 : ℝ) / 400 * eta0))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)) (Real.exp_pos 1).le
          _ = _ := by ring
      have hk_ge : 1 * (Real.log (n : ℝ)) ^ 2 ≤ event4Thresh n / wMax := by
        dsimp only [event4Thresh, wMax]
        rw [mul_div_cancel_right₀ _ hwMax_pos.ne', one_mul]
        exact pow_le_pow_left₀ hlog_nn (by linarith) 2
      exact hcher_n (div_nonneg (mul_nonneg (Real.exp_pos 1).le hμ₀_pos.le)
        (mul_pos (pow_pos h1log_pos 2) hwMax_pos).le) hb_le hk_ge
    calc
      _ ≤ ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
            (∑ v ∈ G, ∑ z ∈ G, if event4Thresh n ≤ WeightedBernoulliChernoff.score
                (event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z) bits
              then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun bits _ =>
          mul_le_mul_of_nonneg_left (hpt bits) (roundLaw_nonneg (sc₀ n) r sr bits (hinc r) (hshort r) hlong)
      _ = ∑ v ∈ G, ∑ z ∈ G, ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
            (if event4Thresh n ≤ WeightedBernoulliChernoff.score
                (event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z) bits
              then (1 : ℝ) else 0) := by
        calc
          _ = ∑ bits : (sc₀ n).grid → Bool, ∑ v ∈ G, roundLaw (sc₀ n) r sr bits *
                ∑ z ∈ G, if event4Thresh n ≤ WeightedBernoulliChernoff.score
                    (event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z) bits
                  then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun bits _ => Finset.mul_sum _ _ _
          _ = ∑ v ∈ G, ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
                ∑ z ∈ G, if event4Thresh n ≤ WeightedBernoulliChernoff.score
                    (event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z) bits
                  then (1 : ℝ) else 0 := Finset.sum_comm
          _ = ∑ v ∈ G, ∑ bits : (sc₀ n).grid → Bool, ∑ z ∈ G, roundLaw (sc₀ n) r sr bits *
                (if event4Thresh n ≤ WeightedBernoulliChernoff.score
                    (event4Weight (sc₀ n) r sr (aStar0 n) v ((sc₀ n).rectangle m) z) bits
                  then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun bits _ => Finset.mul_sum _ _ _
          _ = _ := Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ ≤ ∑ _v ∈ G, ∑ _z ∈ G, (n : ℝ) ^ (-35 : ℝ) :=
        Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun z hz => hper v hv z hz
      _ = (n : ℝ) ^ 4 * (n : ℝ) ^ (-35 : ℝ) := by
        have hGc : (G.card : ℝ) = (n : ℝ) ^ 2 := by
          have : G.card = n ^ 2 := by simp [G, RawNibbleTarget.grid, sq]
          exact_mod_cast this
        simp only [Finset.sum_const, nsmul_eq_mul, hGc]; ring
  have hbound := stopped_round_union_prob_le (sc₀ n) t pre bad
    (fun r sr bits => if bad r sr bits then (1 : ℝ) else 0)
    ((n : ℝ) ^ 4 * (n : ℝ) ^ (-35 : ℝ))
    (mul_nonneg (pow_nonneg hn_pos.le 4) (Real.rpow_nonneg hn_pos.le _)) hinc hshort
    (fun _ _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩) hcongr hstep
    (dlongEx4 n t m) (fun out ⟨r, hrt, h1, h2, h3, h4⟩ => ⟨r, hrt, ⟨h1, h2, h3⟩, h4⟩)
  have hle_R : ((t + 1 : ℕ) : ℝ) ≤ (R₀ n : ℝ) := by exact_mod_cast (show t + 1 ≤ R₀ n by omega)
  exact hbound.trans ((mul_le_mul_of_nonneg_right hle_R
    (mul_nonneg (pow_nonneg hn_pos.le 4) (Real.rpow_nonneg hn_pos.le _))).trans_eq (mul_assoc _ _ _).symm)

end Event4Exception

section Event5aException

/-- Threshold for Event 5a (`dlongEx5a`): `(1 + log n)^2 * n^(-eta0/8)`. -/
noncomputable def event5aThresh (n : ℕ) : ℝ :=
  (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8))

/-- Stopped Event 5a exception for `Comp.dlong` at horizon `t + 1` and target rectangle `m`. -/
def dlongEx5a (n t m : ℕ) (out : State) : Prop :=
  ∃ r ≤ t,
    let sr := run (sc₀ n) (decode out) r
    GoodPrefix (sc₀ n) (P n) r sr ∧
    ((r = 0 ∧ sr = initial) ∨ P n r sr) ∧
    qlongFutureGood n r m m sr ∧
    ∃ v ∈ RawNibbleTarget.grid n, ∃ z ∈ RawNibbleTarget.grid n,
      event5aThresh n <
        WeightedBernoulliChernoff.score
          (event5aWeight (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m))
          (fun u => decode out r u.val)

/-- Conditional first-moment bound for `event5aWeight`. -/
theorem dlong_event5a_mean_le :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st →
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      ∀ m, r ≤ m → m < R₀ n →
        qlongFutureGood n r m m st →
        ∀ v ∈ RawNibbleTarget.grid n, ∀ z ∈ RawNibbleTarget.grid n,
          (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r st u *
              event5aWeight (sc₀ n) r st (aStar0 n) v z ((sc₀ n).rectangle m) u) ≤
            (sc₀ n).increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    dlong_current_long_line_sample_le] with n hn3 hsetup hlong_line
  obtain ⟨_, hgrid, hinc, hshort⟩ := hsetup
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  intro r hr st hreach hP0 m hrm hmR hfg v hvG z hzG
  have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
  let Nz := activeNeighborhood (sc₀ n) r st z ((sc₀ n).rectangle m)
  let invW : Point → ℝ := fun w => 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)
  have hinv_nn : ∀ w, 0 ≤ invW w := fun w =>
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r w) (hlong w)))
  have hp_nn : ∀ u, 0 ≤ sampling (sc₀ n) r st u := fun u =>
    sampling_nonneg (sc₀ n) r st u (hinc r) (hshort r u) (hlong u)
  have hexch : (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r st u *
        event5aWeight (sc₀ n) r st (aStar0 n) v z ((sc₀ n).rectangle m) u) ≤
      ∑ w ∈ Nz, invW w *
        (if w ≠ v ∧ aStar0 n < stepSize v w then
          ∑ u ∈ (candidates (sc₀ n) r st).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0),
            sampling (sc₀ n) r st u
        else 0) := by
    have h1 : ∀ u : (sc₀ n).grid,
        roundProbs (sc₀ n) r st u * event5aWeight (sc₀ n) r st (aStar0 n) v z ((sc₀ n).rectangle m) u ≤
        ∑ w ∈ Nz, if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ w ≠ v ∧ w ≠ u.val ∧
            aStar0 n < stepSize v w ∧ det v w u.val = 0
          then invW w * sampling (sc₀ n) r st u.val else 0 := by
      intro u
      unfold roundProbs event5aWeight
      by_cases hc : u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ z ∧ aStar0 n < stepSize v u.val
      · rw [ite_eq_left hc, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hw : w ≠ v ∧ w ≠ u.val ∧ det v u.val w = 0
        · have hstep_vw : stepSize v w = stepSize v u.val :=
            NibbleGammaSystem.stepSize_eq_of_det_zero hw.1.symm hc.2.1.symm
              (by rw [NibbleGammaSystem.det_swap_two, hw.2.2, neg_zero])
          have hdet_vwu : det v w u.val = 0 := by
            rw [NibbleGammaSystem.det_swap_two, hw.2.2, neg_zero]
          rw [ite_eq_left hw, ite_eq_left ⟨hc.1, hc.2.1, hw.1, hw.2.1, hstep_vw ▸ hc.2.2.2, hdet_vwu⟩, mul_comm]
        · rw [ite_eq_right hw]
          split
          · exact mul_nonneg (hinv_nn w) (hp_nn u.val)
          · exact le_rfl
      · rw [ite_eq_right hc, mul_zero]
        exact Finset.sum_nonneg fun w _ => by
          split
          · exact mul_nonneg (hinv_nn w) (hp_nn u.val)
          · exact le_rfl
    refine (Finset.sum_le_sum fun u _ => h1 u).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hwv : w ≠ v ∧ aStar0 n < stepSize v w
    · rw [ite_eq_left hwv, Finset.mul_sum]
      rw [Finset.univ_eq_attach, Finset.sum_attach (sc₀ n).grid
        (fun u => if u ∈ candidates (sc₀ n) r st ∧ u ≠ v ∧ w ≠ v ∧ w ≠ u ∧
            aStar0 n < stepSize v w ∧ det v w u = 0
          then invW w * sampling (sc₀ n) r st u else 0)]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, huC, huv, _, hwu, _, hdet⟩
        exact ⟨huC, huv, hwu.symm, hdet⟩
      · rintro ⟨huC, huv, huw, hdet⟩
        exact ⟨((mem_candidates_iff _ _ _ _).mp huC).1, huC, huv, hwv.1, huw.symm, hwv.2, hdet⟩
    · rw [ite_eq_right hwv, mul_zero]
      exact Finset.sum_eq_zero fun u _ => ite_eq_right (fun h => hwv ⟨h.2.2.1, h.2.2.2.2.1⟩)
  refine hexch.trans ?_
  have hinner : ∀ w ∈ Nz,
      invW w * (if w ≠ v ∧ aStar0 n < stepSize v w then
          ∑ u ∈ (candidates (sc₀ n) r st).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0),
            sampling (sc₀ n) r st u
        else 0) ≤ invW w * ((sc₀ n).increment r * (n : ℝ) ^ (-(eta0 / 8))) := by
    intro w hw
    refine mul_le_mul_of_nonneg_left ?_ (hinv_nn w)
    split_ifs with hwv
    · have hwG : w ∈ RawNibbleTarget.grid n :=
        hgrid ▸ ((mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw).1).1
      exact hlong_line r st hP0 hlong v w hvG hwG hwv.2
    · exact mul_nonneg (hinc r) (Real.rpow_nonneg hn_pos.le _)
  calc
    _ ≤ ∑ w ∈ Nz, invW w * ((sc₀ n).increment r * (n : ℝ) ^ (-(eta0 / 8))) := Finset.sum_le_sum hinner
    _ = (∑ w ∈ Nz, invW w) * ((sc₀ n).increment r * (n : ℝ) ^ (-(eta0 / 8))) := by rw [← Finset.sum_mul]
    _ ≤ futureActiveWeight n r st m z * ((sc₀ n).increment r * (n : ℝ) ^ (-(eta0 / 8))) :=
      mul_le_mul_of_nonneg_right (activeNeighborhood_weight_le_futureActiveWeight (hshort r) hlong z)
        (mul_nonneg (hinc r) (Real.rpow_nonneg hn_pos.le _))
    _ ≤ ((1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400)) * ((sc₀ n).increment r * (n : ℝ) ^ (-(eta0 / 8))) :=
      mul_le_mul_of_nonneg_right (hfg.2.2 m (Or.inl rfl) z hzG)
        (mul_nonneg (hinc r) (Real.rpow_nonneg hn_pos.le _))
    _ = (sc₀ n).increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) := by
      have hexp : (n : ℝ) ^ (eta0 / 400) * (n : ℝ) ^ (-(eta0 / 8)) = (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      calc
        _ = (sc₀ n).increment r * (1 + Real.log (n : ℝ)) * ((n : ℝ) ^ (eta0 / 400) * (n : ℝ) ^ (-(eta0 / 8))) := by ring
        _ = _ := by rw [hexp]

/-- Union tail bound for `dlongEx5a` at horizon `t + 1`. -/
theorem dlongEx5a_prob_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ m : ℕ, t + 1 ≤ m → m < R₀ n →
      expectationFrom (sc₀ n) (fun out => if dlongEx5a n t m out then (1 : ℝ) else 0)
          (t + 1) 0 initial ≤
        (R₀ n : ℝ) * (n : ℝ) ^ 4 * (n : ℝ) ^ (-35 : ℝ) := by
  have hcher := NibbleGammaSystem.eventually_chernoff_log_cube_le
    (C := Real.exp 1) (β := (79 : ℝ) / 400 * eta0) (c := 1) (A := 35)
    (by norm_num [eta0]) zero_lt_one (by norm_num)
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    dlong_event5a_mean_le, hcher] with n hn3 hsetup hmean hcher_n
  obtain ⟨_, hgrid, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have h1log_pos : 0 < 1 + Real.log (n : ℝ) := zero_lt_one.trans_le h1log
  intro t ht m htm hmR
  let G := RawNibbleTarget.grid n
  let pre : ℕ → State → Prop := fun r sr =>
    GoodPrefix (sc₀ n) (P n) r sr ∧ ((r = 0 ∧ sr = initial) ∨ P n r sr) ∧ qlongFutureGood n r m m sr
  let bad : ℕ → State → ((sc₀ n).grid → Bool) → Prop := fun r sr bits =>
    ∃ v ∈ G, ∃ z ∈ G,
      event5aThresh n < WeightedBernoulliChernoff.score
        (event5aWeight (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
  have hcongr : ∀ r ≤ t, ∀ sr bits,
      bad r sr (fun u => decode (transition (sc₀ n) r sr bits) r u.val) ↔ bad r sr bits := by
    intro r _ sr bits
    have hsc (v z : Point) :
        WeightedBernoulliChernoff.score
          (event5aWeight (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m))
          (fun u => decode (transition (sc₀ n) r sr bits) r u.val) =
        WeightedBernoulliChernoff.score
          (event5aWeight (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits := by
      unfold WeightedBernoulliChernoff.score
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases huC : u.val ∈ candidates (sc₀ n) r sr
      · dsimp only; rw [decode_transition_at_candidate (sc₀ n) r sr bits u huC]
      · simp [event5aWeight, huC]
    simp only [bad, hsc]
  have hstep : ∀ r ≤ t, ∀ sr, Reachable (sc₀ n) r 0 initial sr → pre r sr →
      (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits * (if bad r sr bits then (1 : ℝ) else 0)) ≤
        (n : ℝ) ^ 4 * (n : ℝ) ^ (-35 : ℝ) := by
    intro r hrt sr hreach ⟨_, hP0, hfg⟩
    have hrR : r < R₀ n := by omega
    have hrm : r ≤ m := by omega
    have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial sr hreach (fun _ => zero_le_one)
    have hpt : ∀ bits : (sc₀ n).grid → Bool,
        (if bad r sr bits then (1 : ℝ) else 0) ≤
          ∑ v ∈ G, ∑ z ∈ G,
            if event5aThresh n ≤ WeightedBernoulliChernoff.score
                (event5aWeight (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
            then (1 : ℝ) else 0 := by
      intro bits
      by_cases hb : bad r sr bits
      · rw [ite_eq_left hb]
        obtain ⟨v, hvG, z, hzG, hgt⟩ := hb
        have h1 : (1 : ℝ) ≤ ∑ z' ∈ G, if event5aThresh n ≤ WeightedBernoulliChernoff.score
            (event5aWeight (sc₀ n) r sr (aStar0 n) v z' ((sc₀ n).rectangle m)) bits then (1 : ℝ) else 0 := by
          have hmem := Finset.single_le_sum
            (f := fun z' => if event5aThresh n ≤ WeightedBernoulliChernoff.score
                (event5aWeight (sc₀ n) r sr (aStar0 n) v z' ((sc₀ n).rectangle m)) bits then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hzG
          rwa [ite_eq_left hgt.le] at hmem
        refine h1.trans (Finset.single_le_sum
          (f := fun v' => ∑ z' ∈ G, if event5aThresh n ≤ WeightedBernoulliChernoff.score
              (event5aWeight (sc₀ n) r sr (aStar0 n) v' z' ((sc₀ n).rectangle m)) bits then (1 : ℝ) else 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hvG)
      · rw [ite_eq_right hb]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hper : ∀ v ∈ G, ∀ z ∈ G,
        (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
          (if event5aThresh n ≤ WeightedBernoulliChernoff.score
              (event5aWeight (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
            then (1 : ℝ) else 0)) ≤ (n : ℝ) ^ (-35 : ℝ) := by
      intro v hvG z hzG
      let wMax : ℝ := (n : ℝ) ^ (-(eta0 / 8))
      let μ₀ : ℝ := (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-((129 : ℝ) / 400 * eta0))
      have hwMax_pos : 0 < wMax := Real.rpow_pos_of_pos hn_pos _
      have hμ₀_pos : 0 < μ₀ := mul_pos h1log_pos (Real.rpow_pos_of_pos hn_pos _)
      have hinc_le : (sc₀ n).increment r ≤ (n : ℝ) ^ (-(eta0 / 5)) := by
        simpa only [neg_div] using certifiedSchedule_increment_le cutoff0 eta0 n r hn1
      have hmean_le : (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r sr u *
          event5aWeight (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m) u) ≤ μ₀ := by
        refine (hmean r hrR sr hreach hP0 m hrm hmR hfg v hvG z hzG).trans ?_
        have h1 : (sc₀ n).increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) ≤
            (n : ℝ) ^ (-(eta0 / 5)) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinc_le h1log_pos.le) (Real.rpow_nonneg hn_pos.le _)
        refine h1.trans_eq ?_
        have hexp : (n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) =
            (n : ℝ) ^ (-((129 : ℝ) / 400 * eta0)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        dsimp only [μ₀]
        calc
          _ = (1 + Real.log (n : ℝ)) * ((n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0))) := by ring
          _ = _ := by rw [hexp]
      have hdiv_eq : μ₀ / event5aThresh n =
          (1 / (1 + Real.log (n : ℝ))) * (n : ℝ) ^ (-((79 : ℝ) / 400 * eta0)) := by
        dsimp only [μ₀, event5aThresh]
        have hpow : (n : ℝ) ^ (-((129 : ℝ) / 400 * eta0)) / (n : ℝ) ^ (-(eta0 / 8)) =
            (n : ℝ) ^ (-((79 : ℝ) / 400 * eta0)) := by
          rw [← Real.rpow_sub hn_pos]; congr 1; ring
        rw [← hpow]
        field_simp [h1log_pos.ne', (Real.rpow_pos_of_pos hn_pos (-(eta0 / 8))).ne']
      have hμ_le_t : μ₀ ≤ event5aThresh n := by
        have ht_pos : 0 < event5aThresh n := mul_pos (pow_pos h1log_pos 2) hwMax_pos
        rw [← div_le_one ht_pos, hdiv_eq]
        have h1 : 1 / (1 + Real.log (n : ℝ)) ≤ 1 := div_le_one_of_le₀ h1log h1log_pos.le
        have h2 : (n : ℝ) ^ (-((79 : ℝ) / 400 * eta0)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
        exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)).trans
          ((one_mul _).le.trans h2)
      have htail := event5a_tail_le (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)
        wMax μ₀ (event5aThresh n) (hinc r) (hshort r) hlong
        (fun u => dlong_event5a_weight_le n r m sr v z u hvG (hshort r) hlong hfg)
        hwMax_pos hμ₀_pos hμ_le_t hmean_le
      refine htail.trans ?_
      have hb_le : Real.exp 1 * μ₀ / event5aThresh n ≤
          Real.exp 1 * (n : ℝ) ^ (-((79 : ℝ) / 400 * eta0)) := by
        rw [mul_div_assoc, hdiv_eq]
        have h1 : 1 / (1 + Real.log (n : ℝ)) ≤ 1 := div_le_one_of_le₀ h1log h1log_pos.le
        calc
          _ ≤ Real.exp 1 * (1 * (n : ℝ) ^ (-((79 : ℝ) / 400 * eta0))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)) (Real.exp_pos 1).le
          _ = _ := by ring
      have hk_ge : 1 * (Real.log (n : ℝ)) ^ 2 ≤ event5aThresh n / wMax := by
        dsimp only [event5aThresh, wMax]
        rw [mul_div_cancel_right₀ _ hwMax_pos.ne', one_mul]
        exact pow_le_pow_left₀ hlog_nn (by linarith) 2
      exact hcher_n (div_nonneg (mul_nonneg (Real.exp_pos 1).le hμ₀_pos.le)
        (mul_pos (pow_pos h1log_pos 2) hwMax_pos).le) hb_le hk_ge
    calc
      _ ≤ ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
            (∑ v ∈ G, ∑ z ∈ G, if event5aThresh n ≤ WeightedBernoulliChernoff.score
                (event5aWeight (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
              then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun bits _ =>
          mul_le_mul_of_nonneg_left (hpt bits) (roundLaw_nonneg (sc₀ n) r sr bits (hinc r) (hshort r) hlong)
      _ = ∑ v ∈ G, ∑ z ∈ G, ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
            (if event5aThresh n ≤ WeightedBernoulliChernoff.score
                (event5aWeight (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
              then (1 : ℝ) else 0) := by
        calc
          _ = ∑ bits : (sc₀ n).grid → Bool, ∑ v ∈ G, roundLaw (sc₀ n) r sr bits *
                ∑ z ∈ G, if event5aThresh n ≤ WeightedBernoulliChernoff.score
                    (event5aWeight (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
                  then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun bits _ => Finset.mul_sum _ _ _
          _ = ∑ v ∈ G, ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
                ∑ z ∈ G, if event5aThresh n ≤ WeightedBernoulliChernoff.score
                    (event5aWeight (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
                  then (1 : ℝ) else 0 := Finset.sum_comm
          _ = ∑ v ∈ G, ∑ bits : (sc₀ n).grid → Bool, ∑ z ∈ G, roundLaw (sc₀ n) r sr bits *
                (if event5aThresh n ≤ WeightedBernoulliChernoff.score
                    (event5aWeight (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
                  then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun bits _ => Finset.mul_sum _ _ _
          _ = _ := Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ ≤ ∑ _v ∈ G, ∑ _z ∈ G, (n : ℝ) ^ (-35 : ℝ) :=
        Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun z hz => hper v hv z hz
      _ = (n : ℝ) ^ 4 * (n : ℝ) ^ (-35 : ℝ) := by
        have hGc : (G.card : ℝ) = (n : ℝ) ^ 2 := by
          have : G.card = n ^ 2 := by simp [G, RawNibbleTarget.grid, sq]
          exact_mod_cast this
        simp only [Finset.sum_const, nsmul_eq_mul, hGc]; ring
  have hbound := stopped_round_union_prob_le (sc₀ n) t pre bad
    (fun r sr bits => if bad r sr bits then (1 : ℝ) else 0)
    ((n : ℝ) ^ 4 * (n : ℝ) ^ (-35 : ℝ))
    (mul_nonneg (pow_nonneg hn_pos.le 4) (Real.rpow_nonneg hn_pos.le _)) hinc hshort
    (fun _ _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩) hcongr hstep
    (dlongEx5a n t m) (fun out ⟨r, hrt, h1, h2, h3, h4⟩ => ⟨r, hrt, ⟨h1, h2, h3⟩, h4⟩)
  have hle_R : ((t + 1 : ℕ) : ℝ) ≤ (R₀ n : ℝ) := by exact_mod_cast (show t + 1 ≤ R₀ n by omega)
  exact hbound.trans ((mul_le_mul_of_nonneg_right hle_R
    (mul_nonneg (pow_nonneg hn_pos.le 4) (Real.rpow_nonneg hn_pos.le _))).trans_eq (mul_assoc _ _ _).symm)

end Event5aException

section Event5bException

/-- Threshold for Event 5b (`dlongEx5b`): `n^(eta0/10)`. -/
noncomputable def event5bThresh (n : ℕ) : ℝ := (n : ℝ) ^ (eta0 / 10)

/-- Constant for Event 5b mean bound. -/
noncomputable def event5bMeanConst : ℝ :=
  ((shortDirections cutoff0).card : ℝ) * wMaxConst + 16 * g3K + 16

theorem event5bMeanConst_pos : 0 < event5bMeanConst := by
  unfold event5bMeanConst
  have h1 : 0 ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst :=
    mul_nonneg (Nat.cast_nonneg _) wMaxConst_pos.le
  linarith [g3K_nonneg]

attribute [local irreducible] event5bMeanConst

/-- Stopped Event 5b exception for `Comp.dlong` at horizon `t + 1`. -/
def dlongEx5b (n t : ℕ) (out : State) : Prop :=
  ∃ r ≤ t,
    let sr := run (sc₀ n) (decode out) r
    GoodPrefix (sc₀ n) (P n) r sr ∧
    ((r = 0 ∧ sr = initial) ∨ P n r sr) ∧
    ∃ z ∈ RawNibbleTarget.grid n,
      event5bThresh n <
        WeightedBernoulliChernoff.score
          (event5bWeight (sc₀ n) r sr (aStar0 n) z)
          (fun u => decode out r u.val)

/-- Conditional first-moment bound for `event5bWeight`. -/
theorem dlong_event5b_mean_le :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st →
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      ∀ z ∈ RawNibbleTarget.grid n,
        (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r st u *
            event5bWeight (sc₀ n) r st (aStar0 n) z u) ≤
          event5bMeanConst * (sc₀ n).increment r * (n : ℝ) ^ (eta0 / 4) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, dlong_line_hittingWeight_le] with
    n hn3 hcut hsetup hhit
  obtain ⟨_, hgrid, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have haStar_n : aStar0 n ≤ n := NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1
  have haStar_le : (aStar0 n : ℝ) ≤ 2 * (n : ℝ) ^ (eta0 / 4) := by
    have h1 : (aStar0 n : ℝ) ≤ (n : ℝ) ^ (eta0 / 4) + 1 := by
      unfold aStar0
      exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hn_pos.le _)).le
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 4) := Real.one_le_rpow hnR (by norm_num [eta0])
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 4) := Real.one_le_rpow hnR (by norm_num [eta0])
  intro r hr st hreach hP0 z hzG
  have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
  let S := (candidates (sc₀ n) r st).filter (fun u => u ≠ z ∧ stepSize z u ≤ aStar0 n)
  have hsum_eq : (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r st u *
        event5bWeight (sc₀ n) r st (aStar0 n) z u) =
      ∑ u ∈ S, sampling (sc₀ n) r st u := by
    unfold roundProbs event5bWeight
    rw [Finset.univ_eq_attach, Finset.sum_attach (sc₀ n).grid
      (fun u => sampling (sc₀ n) r st u *
        if u ∈ candidates (sc₀ n) r st ∧ u ≠ z ∧ stepSize z u ≤ aStar0 n then 1 else 0)]
    have hrew : ∀ u, sampling (sc₀ n) r st u *
        (if u ∈ candidates (sc₀ n) r st ∧ u ≠ z ∧ stepSize z u ≤ aStar0 n then (1 : ℝ) else 0) =
        if u ∈ S then sampling (sc₀ n) r st u else 0 := by
      intro u
      by_cases h : u ∈ candidates (sc₀ n) r st ∧ u ≠ z ∧ stepSize z u ≤ aStar0 n
      · have huS : u ∈ S := Finset.mem_filter.mpr ⟨h.1, h.2⟩
        rw [ite_eq_left h, mul_one, ite_eq_left huS]
      · have huS : u ∉ S := fun hm => h ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
        rw [ite_eq_right h, mul_zero, ite_eq_right huS]
    simp_rw [hrew, ← Finset.sum_filter]
    congr 1
    ext u
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hu => ((mem_candidates_iff _ _ _ _).mp (Finset.mem_filter.mp hu).1).1
  rw [hsum_eq]
  have hcover : S ⊆ (shortDirections (aStar0 n)).biUnion
      (fun d => eligible (sc₀ n) r st (lineVertices (sc₀ n).grid z d)) := by
    intro u hu
    obtain ⟨huC, huz, hstep⟩ := Finset.mem_filter.mp hu
    obtain ⟨d, hd_s, hd_nd, hd_det⟩ := canonical_dir_of_pair z u huz
    obtain ⟨_, hd_prim, _⟩ := mem_shortDirections_iff.mp hd_s
    have hss : directionSize d = stepSize z u := by
      rw [hd_nd, directionSize_normalizedDirection_eq_stepSize]
    have hd_a : d ∈ shortDirections (aStar0 n) :=
      mem_shortDirections_iff.mpr ⟨hss.symm ▸ hstep, hd_prim, (mem_shortDirections_iff.mp hd_s).2.2⟩
    exact Finset.mem_biUnion.mpr ⟨d, hd_a, Finset.mem_inter.mpr
      ⟨huC, Finset.mem_filter.mpr ⟨((mem_candidates_iff _ _ _ _).mp huC).1, hd_det⟩⟩⟩
  have hbi : (∑ u ∈ S, sampling (sc₀ n) r st u) ≤
      (sc₀ n).increment r *
        ∑ d ∈ shortDirections (aStar0 n), hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d) := by
    have h1 : (∑ u ∈ S, sampling (sc₀ n) r st u) ≤
        ∑ d ∈ shortDirections (aStar0 n),
          ∑ u ∈ eligible (sc₀ n) r st (lineVertices (sc₀ n).grid z d), sampling (sc₀ n) r st u :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcover fun u _ _ =>
        sampling_nonneg (sc₀ n) r st u (hinc r) (hshort r u) (hlong u)).trans
      (sum_biUnion_le_of_nonneg _ _ _ fun u => sampling_nonneg (sc₀ n) r st u (hinc r) (hshort r u) (hlong u))
    refine h1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    unfold hittingWeight
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ =>
      sampling_le_increment_mul_inverse _ _ _ _ (hinc r) (hshort r u) (hlong u)
  refine hbi.trans ?_
  have hsplit : (∑ d ∈ shortDirections (aStar0 n), hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d)) =
      (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => directionSize d ≤ cutoff0),
        hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d)) +
      (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => ¬ directionSize d ≤ cutoff0),
        hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hshort_sum : (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => directionSize d ≤ cutoff0),
        hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d)) ≤
      ((shortDirections cutoff0).card : ℝ) * wMaxConst := by
    have hsub_s : (shortDirections (aStar0 n)).filter (fun d => directionSize d ≤ cutoff0) ⊆
        shortDirections cutoff0 := by
      intro d hd
      obtain ⟨hdA, hdc⟩ := Finset.mem_filter.mp hd
      exact mem_shortDirections_iff.mpr ⟨hdc, (mem_shortDirections_iff.mp hdA).2⟩
    calc
      _ ≤ ∑ _d ∈ (shortDirections (aStar0 n)).filter (fun d => directionSize d ≤ cutoff0), wMaxConst := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_n : d ∈ shortDirections n :=
          mem_shortDirections_iff.mpr ⟨((mem_shortDirections_iff.mp (Finset.mem_filter.mp hd).1).1).trans haStar_n,
            (mem_shortDirections_iff.mp (Finset.mem_filter.mp hd).1).2⟩
        exact (hhit r hr st hreach hP0 z hzG d hd_n).1
      _ = (((shortDirections (aStar0 n)).filter (fun d => directionSize d ≤ cutoff0)).card : ℝ) * wMaxConst := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_s) wMaxConst_pos.le
  have hmed_sum : (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => ¬ directionSize d ≤ cutoff0),
        hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d)) ≤
      (16 * g3K + 16) * (n : ℝ) ^ (eta0 / 4) := by
    have hfeq : (shortDirections (aStar0 n)).filter (fun d => ¬ directionSize d ≤ cutoff0) =
        (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d) := by
      ext d; simp [not_le]
    rw [hfeq]
    have hterm : ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d) ≤
          2 * g3K / (directionSize d : ℝ) + g3Floor n := by
      intro d hd
      obtain ⟨hdA, hdgt⟩ := Finset.mem_filter.mp hd
      have hda := (mem_shortDirections_iff.mp hdA).1
      have hd_n : d ∈ shortDirections n :=
        mem_shortDirections_iff.mpr ⟨hda.trans haStar_n, (mem_shortDirections_iff.mp hdA).2⟩
      exact (hhit r hr st hreach hP0 z hzG d hd_n).2 hdgt hda
    have h1 := (Finset.sum_le_sum hterm).trans
      (medium_direction_sum_le cutoff0 (aStar0 n) (fun a => 2 * g3K / (a : ℝ) + g3Floor n)
        (fun a _ => add_nonneg (div_nonneg (by linarith [g3K_nonneg]) (Nat.cast_nonneg _)) (g3Floor_nonneg n)))
    refine h1.trans ?_
    have hterm_a : ∀ a ∈ Finset.Icc (cutoff0 + 1) (aStar0 n),
        (4 * (a : ℝ)) * (2 * g3K / (a : ℝ) + g3Floor n) ≤ 8 * g3K + 4 * (aStar0 n : ℝ) * g3Floor n := by
      intro a ha
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by have := (Finset.mem_Icc.mp ha).1; omega)
      have ha_le : (a : ℝ) ≤ (aStar0 n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).2
      have hmul : (4 * (a : ℝ)) * (2 * g3K / (a : ℝ)) = 8 * g3K := by field_simp [ha_pos.ne']; ring
      rw [mul_add, hmul]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le (by norm_num : (0 : ℝ) ≤ 4)) (g3Floor_nonneg n))
    have hcard_Icc : ((Finset.Icc (cutoff0 + 1) (aStar0 n)).card : ℝ) ≤ (aStar0 n : ℝ) := by
      have : (Finset.Icc (cutoff0 + 1) (aStar0 n)).card ≤ aStar0 n := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hfl_mul : (aStar0 n : ℝ) * g3Floor n ≤ 2 := by
      unfold g3Floor
      have hinv : (n : ℝ) ^ (eta0 / 4) * (n : ℝ) ^ (-(eta0 / 4)) = 1 := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      calc
        _ ≤ (2 * (n : ℝ) ^ (eta0 / 4)) * (n : ℝ) ^ (-(eta0 / 4)) :=
          mul_le_mul_of_nonneg_right haStar_le (Real.rpow_nonneg hn_pos.le _)
        _ = 2 * ((n : ℝ) ^ (eta0 / 4) * (n : ℝ) ^ (-(eta0 / 4))) := by ring
        _ = 2 := by rw [hinv, mul_one]
    calc
      _ ≤ ∑ _a ∈ Finset.Icc (cutoff0 + 1) (aStar0 n), (8 * g3K + 4 * (aStar0 n : ℝ) * g3Floor n) :=
        Finset.sum_le_sum hterm_a
      _ = ((Finset.Icc (cutoff0 + 1) (aStar0 n)).card : ℝ) * (8 * g3K + 4 * (aStar0 n : ℝ) * g3Floor n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (aStar0 n : ℝ) * (8 * g3K + 8) := by
        have hinner_le : 8 * g3K + 4 * (aStar0 n : ℝ) * g3Floor n ≤ 8 * g3K + 8 := by
          have := mul_le_mul_of_nonneg_left hfl_mul (by norm_num : (0 : ℝ) ≤ 4)
          linarith
        exact mul_le_mul hcard_Icc hinner_le
          (add_nonneg (by linarith [g3K_nonneg]) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (g3Floor_nonneg n)))
          (Nat.cast_nonneg _)
      _ ≤ (2 * (n : ℝ) ^ (eta0 / 4)) * (8 * g3K + 8) :=
        mul_le_mul_of_nonneg_right haStar_le (by linarith [g3K_nonneg])
      _ = (16 * g3K + 16) * (n : ℝ) ^ (eta0 / 4) := by ring
  have htot : (∑ d ∈ shortDirections (aStar0 n), hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d)) ≤
      event5bMeanConst * (n : ℝ) ^ (eta0 / 4) := by
    rw [hsplit]
    have hs' : ((shortDirections cutoff0).card : ℝ) * wMaxConst ≤
        ((shortDirections cutoff0).card : ℝ) * wMaxConst * (n : ℝ) ^ (eta0 / 4) :=
      le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) wMaxConst_pos.le) hpow_ge1
    unfold event5bMeanConst
    linarith [hshort_sum, hmed_sum, hs']
  calc
    _ ≤ (sc₀ n).increment r * (event5bMeanConst * (n : ℝ) ^ (eta0 / 4)) :=
      mul_le_mul_of_nonneg_left htot (hinc r)
    _ = event5bMeanConst * (sc₀ n).increment r * (n : ℝ) ^ (eta0 / 4) := by ring

/-- Union tail bound for `dlongEx5b` at horizon `t + 1`. -/
theorem dlongEx5b_prob_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n,
      expectationFrom (sc₀ n) (fun out => if dlongEx5b n t out then (1 : ℝ) else 0)
          (t + 1) 0 initial ≤
        (R₀ n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ (-35 : ℝ) := by
  have hcher := NibbleGammaSystem.eventually_chernoff_log_cube_le
    (C := Real.exp 1 * event5bMeanConst) (β := eta0 / 20) (c := 1) (A := 35)
    (by norm_num [eta0]) zero_lt_one (by norm_num)
  have hμ_small : Tendsto (fun n : ℕ => event5bMeanConst * (n : ℝ) ^ (-(eta0 / 20))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop
      (show 0 < eta0 / 20 by norm_num [eta0])).const_mul event5bMeanConst
  have hlog_sq : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 10))) atTop (𝓝 0) :=
    tendsto_log_pow_mul_rpow_neg_atTop 2 (by norm_num [eta0])
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    dlong_event5b_mean_le, hcher, hμ_small.eventually_le_const zero_lt_one,
    hlog_sq.eventually_le_const zero_lt_one] with
    n hn3 hsetup hmean hcher_n hsmall hlog_le
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  intro t ht
  let G := RawNibbleTarget.grid n
  let pre : ℕ → State → Prop := fun r sr =>
    GoodPrefix (sc₀ n) (P n) r sr ∧ ((r = 0 ∧ sr = initial) ∨ P n r sr)
  let bad : ℕ → State → ((sc₀ n).grid → Bool) → Prop := fun r sr bits =>
    ∃ z ∈ G, event5bThresh n <
      WeightedBernoulliChernoff.score (event5bWeight (sc₀ n) r sr (aStar0 n) z) bits
  have hcongr : ∀ r ≤ t, ∀ sr bits,
      bad r sr (fun u => decode (transition (sc₀ n) r sr bits) r u.val) ↔ bad r sr bits := by
    intro r _ sr bits
    have hsc (z : Point) :
        WeightedBernoulliChernoff.score (event5bWeight (sc₀ n) r sr (aStar0 n) z)
          (fun u => decode (transition (sc₀ n) r sr bits) r u.val) =
        WeightedBernoulliChernoff.score (event5bWeight (sc₀ n) r sr (aStar0 n) z) bits := by
      unfold WeightedBernoulliChernoff.score
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases huC : u.val ∈ candidates (sc₀ n) r sr
      · dsimp only; rw [decode_transition_at_candidate (sc₀ n) r sr bits u huC]
      · simp [event5bWeight, huC]
    simp only [bad, hsc]
  have hstep : ∀ r ≤ t, ∀ sr, Reachable (sc₀ n) r 0 initial sr → pre r sr →
      (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits * (if bad r sr bits then (1 : ℝ) else 0)) ≤
        (n : ℝ) ^ 2 * (n : ℝ) ^ (-35 : ℝ) := by
    intro r hrt sr hreach ⟨_, hP0⟩
    have hrR : r < R₀ n := by omega
    have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial sr hreach (fun _ => zero_le_one)
    have hpt : ∀ bits : (sc₀ n).grid → Bool,
        (if bad r sr bits then (1 : ℝ) else 0) ≤
          ∑ z ∈ G, if event5bThresh n ≤ WeightedBernoulliChernoff.score
              (event5bWeight (sc₀ n) r sr (aStar0 n) z) bits
            then (1 : ℝ) else 0 := by
      intro bits
      by_cases hb : bad r sr bits
      · rw [ite_eq_left hb]
        obtain ⟨z, hzG, hgt⟩ := hb
        have hmem := Finset.single_le_sum
          (f := fun z' => if event5bThresh n ≤ WeightedBernoulliChernoff.score
              (event5bWeight (sc₀ n) r sr (aStar0 n) z') bits then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hzG
        rwa [ite_eq_left hgt.le] at hmem
      · rw [ite_eq_right hb]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hper : ∀ z ∈ G,
        (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
          (if event5bThresh n ≤ WeightedBernoulliChernoff.score
              (event5bWeight (sc₀ n) r sr (aStar0 n) z) bits
            then (1 : ℝ) else 0)) ≤ (n : ℝ) ^ (-35 : ℝ) := by
      intro z hzG
      let μ₀ : ℝ := event5bMeanConst * (n : ℝ) ^ (eta0 / 20)
      have hμ₀_pos : 0 < μ₀ := mul_pos event5bMeanConst_pos (Real.rpow_pos_of_pos hn_pos _)
      have ht_pos : 0 < event5bThresh n := Real.rpow_pos_of_pos hn_pos _
      have hinc_le : (sc₀ n).increment r ≤ (n : ℝ) ^ (-(eta0 / 5)) := by
        simpa only [neg_div] using certifiedSchedule_increment_le cutoff0 eta0 n r hn1
      have hmean_le : (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r sr u *
          event5bWeight (sc₀ n) r sr (aStar0 n) z u) ≤ μ₀ := by
        refine (hmean r hrR sr hreach hP0 z hzG).trans ?_
        have h1 : event5bMeanConst * (sc₀ n).increment r * (n : ℝ) ^ (eta0 / 4) ≤
            event5bMeanConst * (n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (eta0 / 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinc_le event5bMeanConst_pos.le)
            (Real.rpow_nonneg hn_pos.le _)
        refine h1.trans_eq ?_
        have hexp : (n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (eta0 / 4) = (n : ℝ) ^ (eta0 / 20) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        dsimp only [μ₀]; rw [mul_assoc, hexp]
      have hdiv_eq : μ₀ / event5bThresh n = event5bMeanConst * (n : ℝ) ^ (-(eta0 / 20)) := by
        dsimp only [μ₀, event5bThresh]
        rw [mul_div_assoc, ← Real.rpow_sub hn_pos]; congr 2; ring
      have hμ_le_t : μ₀ ≤ event5bThresh n := by
        rw [← div_le_one ht_pos, hdiv_eq]; exact hsmall
      have htail := event5b_tail_le (sc₀ n) r sr (aStar0 n) z μ₀ (event5bThresh n)
        (hinc r) (hshort r) hlong hμ₀_pos hμ_le_t hmean_le
      refine htail.trans ?_
      have hb_le : Real.exp 1 * μ₀ / event5bThresh n ≤
          (Real.exp 1 * event5bMeanConst) * (n : ℝ) ^ (-(eta0 / 20)) := by
        rw [mul_div_assoc, hdiv_eq, ← mul_assoc]
      have hk_ge : 1 * (Real.log (n : ℝ)) ^ 2 ≤ event5bThresh n := by
        rw [one_mul]
        have hmul := mul_le_mul_of_nonneg_right hlog_le ht_pos.le
        dsimp only [event5bThresh] at hmul ⊢
        rw [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hmul
        exact hmul
      exact hcher_n (div_nonneg (mul_nonneg (Real.exp_pos 1).le hμ₀_pos.le) ht_pos.le) hb_le hk_ge
    calc
      _ ≤ ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
            (∑ z ∈ G, if event5bThresh n ≤ WeightedBernoulliChernoff.score
                (event5bWeight (sc₀ n) r sr (aStar0 n) z) bits
              then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun bits _ =>
          mul_le_mul_of_nonneg_left (hpt bits) (roundLaw_nonneg (sc₀ n) r sr bits (hinc r) (hshort r) hlong)
      _ = ∑ z ∈ G, ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
            (if event5bThresh n ≤ WeightedBernoulliChernoff.score
                (event5bWeight (sc₀ n) r sr (aStar0 n) z) bits
              then (1 : ℝ) else 0) := by
        calc
          _ = ∑ bits : (sc₀ n).grid → Bool, ∑ z ∈ G, roundLaw (sc₀ n) r sr bits *
                (if event5bThresh n ≤ WeightedBernoulliChernoff.score
                    (event5bWeight (sc₀ n) r sr (aStar0 n) z) bits
                  then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun bits _ => Finset.mul_sum _ _ _
          _ = _ := Finset.sum_comm
      _ ≤ ∑ _z ∈ G, (n : ℝ) ^ (-35 : ℝ) := Finset.sum_le_sum fun z hz => hper z hz
      _ = (n : ℝ) ^ 2 * (n : ℝ) ^ (-35 : ℝ) := by
        have hGc : (G.card : ℝ) = (n : ℝ) ^ 2 := by
          have : G.card = n ^ 2 := by simp [G, RawNibbleTarget.grid, sq]
          exact_mod_cast this
        simp only [Finset.sum_const, nsmul_eq_mul, hGc]
  have hbound := stopped_round_union_prob_le (sc₀ n) t pre bad
    (fun r sr bits => if bad r sr bits then (1 : ℝ) else 0)
    ((n : ℝ) ^ 2 * (n : ℝ) ^ (-35 : ℝ))
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hn_pos.le _)) hinc hshort
    (fun _ _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩) hcongr hstep
    (dlongEx5b n t) (fun out ⟨r, hrt, h1, h2, h3⟩ => ⟨r, hrt, ⟨h1, h2⟩, h3⟩)
  have hle_R : ((t + 1 : ℕ) : ℝ) ≤ (R₀ n : ℝ) := by exact_mod_cast (show t + 1 ≤ R₀ n by omega)
  exact hbound.trans ((mul_le_mul_of_nonneg_right hle_R
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hn_pos.le _))).trans_eq (mul_assoc _ _ _).symm)

end Event5bException

section Event6Exception

/-- Moment order for Event 6 (`event6Order * (eta0 / 8) > 35`). -/
noncomputable def event6Order : ℕ := Nat.ceil ((35 : ℝ) / (eta0 / 8)) + 1

private theorem event6Order_mul_gt : (35 : ℝ) < (event6Order : ℝ) * (eta0 / 8) := by
  have hpos : (0 : ℝ) < eta0 / 8 := by norm_num [eta0]
  have h1 : (35 : ℝ) / (eta0 / 8) ≤ (Nat.ceil ((35 : ℝ) / (eta0 / 8)) : ℝ) := Nat.le_ceil _
  have h2 : (35 : ℝ) / (eta0 / 8) < (event6Order : ℝ) := by
    unfold event6Order; push_cast; linarith
  exact (div_lt_iff₀ hpos).mp h2

/-- Threshold for Event 6 (`dlongEx6`): `n^(-eta0/8)`. -/
noncomputable def event6Thresh (n : ℕ) : ℝ := (n : ℝ) ^ (-(eta0 / 8))

attribute [local irreducible] event6Order

/-- Stopped Event 6 exception for `Comp.dlong` at horizon `t + 1` and target rectangle `m`. -/
def dlongEx6 (n t m : ℕ) (out : State) : Prop :=
  ∃ r ≤ t,
    let sr := run (sc₀ n) (decode out) r
    GoodPrefix (sc₀ n) (P n) r sr ∧
    ((r = 0 ∧ sr = initial) ∨ P n r sr) ∧
    qlongFutureGood n r m m sr ∧
    ∃ v ∈ activeVertices n r, ∃ z ∈ RawNibbleTarget.grid n,
      event6Thresh n <
        GammaMinusOneTail.quadScore
          (event6Matrix (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m))
          (fun u => decode out r u.val)

/-- Total mass input `Q_v` for `event6_quad_tail_le`. -/
theorem dlong_event6_Qv_le :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st →
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      ∀ m, r ≤ m → m < R₀ n →
        ∀ v ∈ activeVertices n r,
          (∑ w ∈ (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter
              (fun w => w ≠ v ∧ aStar0 n < stepSize v w),
            (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)) *
              ∑ u ∈ (candidates (sc₀ n) r st).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0),
                sampling (sc₀ n) r st u) ≤
            17 * (sc₀ n).increment r * (1 + Real.log (n : ℝ)) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0] with n hn3 hsetup
  obtain ⟨hside, hgrid, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have haStar_n : aStar0 n ≤ n := NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hnR]
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  intro r hr st hreach hP0 m hrm hmR v hv_act
  have hvG : v ∈ RawNibbleTarget.grid n := activeVertices_subset_grid n r hv_act
  have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
  let plan := certifiedPlan cutoff0 eta0 n
  let invW : Point → ℝ := fun x => 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st x)
  have hinv_nn : ∀ x, 0 ≤ invW x := fun x =>
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r x) (hlong x)))
  let Wset := (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter (fun w => w ≠ v ∧ aStar0 n < stepSize v w)
  let pairSet := (candidates (sc₀ n) r st ×ˢ Wset).filter (fun p => p.1 ≠ v ∧ p.1 ≠ p.2 ∧ det v p.2 p.1 = 0)
  have hstep1 : (∑ w ∈ Wset, invW w *
        ∑ u ∈ (candidates (sc₀ n) r st).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0),
          sampling (sc₀ n) r st u) ≤
      (sc₀ n).increment r * ∑ p ∈ pairSet, invW p.1 * invW p.2 := by
    have h1 : (∑ w ∈ Wset, invW w *
          ∑ u ∈ (candidates (sc₀ n) r st).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0),
            sampling (sc₀ n) r st u) ≤
        (sc₀ n).increment r * ∑ w ∈ Wset, ∑ u ∈ (candidates (sc₀ n) r st).filter
          (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0), invW u * invW w := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hs := sampling_le_increment_mul_inverse (sc₀ n) r st u (hinc r) (hshort r u) (hlong u)
      have hmul := mul_le_mul_of_nonneg_left hs (hinv_nn w)
      exact hmul.trans_eq (by ring)
    refine h1.trans_eq ?_
    congr 1
    symm
    dsimp only [pairSet]
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_filter]
  have hpair_le : (∑ p ∈ pairSet, invW p.1 * invW p.2) ≤
      twoHorizonLongWeight plan (aStar0 n) r r r st v r m := by
    rw [twoHorizonLongWeight_first_terminal plan (aStar0 n) r r st v r m]
    let D_lg := (shortDirections n).filter (fun d => aStar0 n < directionSize d)
    have hcov : pairSet ⊆ D_lg.biUnion (fun d =>
        (roundLinePairs plan v d r m).filter
          (fun p => OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
            OpenFlipWitness.IsOpen (st.raw : Set Point) p.2)) := by
      intro p hp
      obtain ⟨hpCW, hp1v, hp12, hdet⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1C, hp2W⟩ := Finset.mem_product.mp hpCW
      obtain ⟨hp2O, hp2v, hp2step⟩ := Finset.mem_filter.mp hp2W
      have h1C := (mem_candidates_iff _ _ _ _).mp hp1C
      have h2O := (mem_openInRectangle _ _ _ _).mp hp2O
      obtain ⟨d, hd_s, hd_nd, hd_det⟩ := canonical_dir_of_pair v p.2 hp2v
      obtain ⟨_, hd_prim, _, hd_ne⟩ := shortDirection_data hd_s
      have hss : directionSize d = stepSize v p.2 := by
        rw [hd_nd, directionSize_normalizedDirection_eq_stepSize]
      have hd_lt : directionSize d < n := hd_nd ▸ directionSize_normalizedDirection_lt
        ((RawNibbleTarget.mem_grid_iff n v).mp hvG) ((RawNibbleTarget.mem_grid_iff n p.2).mp (hgrid ▸ h2O.1)) hp2v
      have hd_lg : d ∈ D_lg := Finset.mem_filter.mpr
        ⟨mem_shortDirections_iff.mpr ⟨hd_lt.le, hd_prim, (mem_shortDirections_iff.mp hd_s).2.2⟩, hss.symm ▸ hp2step⟩
      have hp1d : detFromLine v d p.1 = 0 :=
        (det_eq_zero_iff_detFromLine_eq_zero hd_ne hp2v hd_det p.1).mp hdet
      refine Finset.mem_biUnion.mpr ⟨d, hd_lg, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hp1v, hp2v, hp12⟩, h1C.2.2, h2O.2.2⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hplan_grid.symm ▸ hgrid ▸ h1C.1,
          certifiedPlan_rectangle_eq n r ▸ h1C.2.1⟩, hp1d⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hplan_grid.symm ▸ hgrid ▸ h2O.1,
          certifiedPlan_rectangle_eq n m ▸ h2O.2.1⟩, hd_det⟩
    have hbi := (Finset.sum_le_sum_of_subset_of_nonneg hcov fun p _ _ =>
      mul_nonneg (hinv_nn p.1) (hinv_nn p.2)).trans
      (sum_biUnion_le_of_nonneg _ _ _ fun p => mul_nonneg (hinv_nn p.1) (hinv_nn p.2))
    refine hbi.trans_eq ?_
    rw [hplan_side, NibbleMedLineGamma.schedule_certifiedPlan_eq n]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p hp => ?_
    have ho2 := (Finset.mem_filter.mp hp).2.2
    rw [vertexHarmonic_terminal plan st.raw r p.2 ho2]
    dsimp only [invW]
    rw [hside]; ring
  have hQ_le : twoHorizonLongWeight plan (aStar0 n) r r r st v r m ≤ 17 * (1 + Real.log (n : ℝ)) := by
    have hdisc := discreteLongPairWeight_le_16_qlong hn1 haStar_n v r m
    rcases hP0 with ⟨rfl, rfl⟩ | hP
    · rw [twoHorizonLongWeight_initial]; linarith
    · have hQ := P_qlong hP v hv_act r m r le_rfl hrm le_rfl hr hmR hr
      have habs := (abs_le.mp hQ).2
      have hle1 : (n : ℝ) ^ (-(eta0 / 18)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
      linarith
  calc
    _ ≤ (sc₀ n).increment r * twoHorizonLongWeight plan (aStar0 n) r r r st v r m :=
      hstep1.trans (mul_le_mul_of_nonneg_left hpair_le (hinc r))
    _ ≤ (sc₀ n).increment r * (17 * (1 + Real.log (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hQ_le (hinc r)
    _ = 17 * (sc₀ n).increment r * (1 + Real.log (n : ℝ)) := by ring

/-- Union tail bound for `dlongEx6` at horizon `t + 1`. -/
theorem dlongEx6_prob_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ m : ℕ, t + 1 ≤ m → m < R₀ n →
      expectationFrom (sc₀ n) (fun out => if dlongEx6 n t m out then (1 : ℝ) else 0)
          (t + 1) 0 initial ≤
        (R₀ n : ℝ) * (n : ℝ) ^ 4 * (n : ℝ) ^ (-35 : ℝ) := by
  have hbud := NibbleGammaSystem.eventually_quad_moment_budget
    (C := (2 * (event6Order : ℝ)) ^ 2) (β := eta0 / 8) (A := 35) event6Order
    (sq_nonneg _) event6Order_mul_gt
  have hE0_small : Tendsto (fun n : ℕ => 17 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-((3 : ℝ) / 40 * eta0)))
      atTop (𝓝 0) := by
    have h0 := (tendsto_natCast_rpow_neg_atTop (show 0 < (3 : ℝ) / 40 * eta0 by norm_num [eta0])).const_mul 17
    have h1 := (tendsto_log_pow_mul_rpow_neg_atTop 1 (show 0 < (3 : ℝ) / 40 * eta0 by norm_num [eta0])).const_mul 17
    rw [mul_zero] at h0 h1
    have h := h0.add h1
    rw [add_zero] at h
    refine h.congr fun n => by rw [pow_one]; ring
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    dlong_current_long_line_sample_le, dlong_event6_Qv_le, hbud,
    hE0_small.eventually_le_const zero_lt_one] with
    n hn3 hsetup hlong_line hQv hbud_n hE0_sm
  obtain ⟨_, hgrid, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hnR]
  intro t ht m htm hmR
  let G := RawNibbleTarget.grid n
  let pre : ℕ → State → Prop := fun r sr =>
    GoodPrefix (sc₀ n) (P n) r sr ∧ ((r = 0 ∧ sr = initial) ∨ P n r sr) ∧ qlongFutureGood n r m m sr
  let bad : ℕ → State → ((sc₀ n).grid → Bool) → Prop := fun r sr bits =>
    ∃ v ∈ activeVertices n r, ∃ z ∈ G,
      event6Thresh n < GammaMinusOneTail.quadScore
        (event6Matrix (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
  have hcongr : ∀ r ≤ t, ∀ sr bits,
      bad r sr (fun u => decode (transition (sc₀ n) r sr bits) r u.val) ↔ bad r sr bits := by
    intro r _ sr bits
    have hsc (v z : Point) :
        GammaMinusOneTail.quadScore
          (event6Matrix (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m))
          (fun u => decode (transition (sc₀ n) r sr bits) r u.val) =
        GammaMinusOneTail.quadScore
          (event6Matrix (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits := by
      unfold GammaMinusOneTail.quadScore
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z' _ => ?_
      by_cases huC : u.val ∈ candidates (sc₀ n) r sr
      · by_cases hzC : z'.val ∈ candidates (sc₀ n) r sr
        · dsimp only
          rw [decode_transition_at_candidate (sc₀ n) r sr bits u huC,
            decode_transition_at_candidate (sc₀ n) r sr bits z' hzC]
        · simp [event6Matrix, hzC]
      · simp [event6Matrix, huC]
    simp only [bad, hsc]
  have hstep : ∀ r ≤ t, ∀ sr, Reachable (sc₀ n) r 0 initial sr → pre r sr →
      (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits * (if bad r sr bits then (1 : ℝ) else 0)) ≤
        (n : ℝ) ^ 4 * (n : ℝ) ^ (-35 : ℝ) := by
    intro r hrt sr hreach ⟨_, hP0, hfg⟩
    have hrR : r < R₀ n := by omega
    have hrm : r ≤ m := by omega
    have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial sr hreach (fun _ => zero_le_one)
    have hinv := dlong_inv_compensator_le_of_P0 hn1 hrm hP0
    have hinc_le : (sc₀ n).increment r ≤ (n : ℝ) ^ (-(eta0 / 5)) := by
      simpa only [neg_div] using certifiedSchedule_increment_le cutoff0 eta0 n r hn1
    have hinc_le1 : (sc₀ n).increment r ≤ 1 :=
      hinc_le.trans (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
    have hpt : ∀ bits : (sc₀ n).grid → Bool,
        (if bad r sr bits then (1 : ℝ) else 0) ≤
          ∑ v ∈ activeVertices n r, ∑ z ∈ G,
            if event6Thresh n ≤ GammaMinusOneTail.quadScore
                (event6Matrix (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
            then (1 : ℝ) else 0 := by
      intro bits
      by_cases hb : bad r sr bits
      · rw [ite_eq_left hb]
        obtain ⟨v, hvA, z, hzG, hgt⟩ := hb
        have h1 : (1 : ℝ) ≤ ∑ z' ∈ G, if event6Thresh n ≤ GammaMinusOneTail.quadScore
            (event6Matrix (sc₀ n) r sr (aStar0 n) v z' ((sc₀ n).rectangle m)) bits then (1 : ℝ) else 0 := by
          have hmem := Finset.single_le_sum
            (f := fun z' => if event6Thresh n ≤ GammaMinusOneTail.quadScore
                (event6Matrix (sc₀ n) r sr (aStar0 n) v z' ((sc₀ n).rectangle m)) bits then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hzG
          rwa [ite_eq_left hgt.le] at hmem
        refine h1.trans (Finset.single_le_sum
          (f := fun v' => ∑ z' ∈ G, if event6Thresh n ≤ GammaMinusOneTail.quadScore
              (event6Matrix (sc₀ n) r sr (aStar0 n) v' z' ((sc₀ n).rectangle m)) bits then (1 : ℝ) else 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hvA)
      · rw [ite_eq_right hb]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hper : ∀ v ∈ activeVertices n r, ∀ z ∈ G,
        (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
          (if event6Thresh n ≤ GammaMinusOneTail.quadScore
              (event6Matrix (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
            then (1 : ℝ) else 0)) ≤ (n : ℝ) ^ (-35 : ℝ) := by
      intro v hvA z hzG
      have hvG : v ∈ G := activeVertices_subset_grid n r hvA
      let C_v : ℝ := (n : ℝ) ^ (-(eta0 / 8))
      let C_z : ℝ := (n : ℝ) ^ (-(eta0 / 8))
      let E0 : ℝ := (n : ℝ) ^ (-(eta0 / 4))
      let E1 : ℝ := (n : ℝ) ^ (-(eta0 / 4))
      let E2 : ℝ := (n : ℝ) ^ (-(9 * eta0 / 10))
      let Q_v : ℝ := 17 * (sc₀ n).increment r * (1 + Real.log (n : ℝ))
      have hCv_nn : 0 ≤ C_v := Real.rpow_nonneg hn_pos.le _
      have hCz_nn : 0 ≤ C_z := Real.rpow_nonneg hn_pos.le _
      have hE2_nn : 0 ≤ E2 := Real.rpow_nonneg hn_pos.le _
      have hprodE1 : C_v * C_z ≤ E1 := by
        dsimp only [C_v, C_z, E1]
        rw [← Real.rpow_add hn_pos]; exact le_of_eq (by congr 1; ring)
      have hprodE0 : Q_v * C_z ≤ E0 := by
        dsimp only [Q_v, C_z, E0]
        have h1 : 17 * (sc₀ n).increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) ≤
            17 * (n : ℝ) ^ (-(eta0 / 5)) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 8)) := by
          have := mul_le_mul_of_nonneg_left hinc_le (by norm_num : (0 : ℝ) ≤ 17)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (zero_le_one.trans h1log))
            (Real.rpow_nonneg hn_pos.le _)
        refine h1.trans ?_
        have hexp : (n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (-(eta0 / 8)) =
            (n : ℝ) ^ (-((3 : ℝ) / 40 * eta0)) * (n : ℝ) ^ (-(eta0 / 4)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
        calc
          _ = 17 * (1 + Real.log (n : ℝ)) * ((n : ℝ) ^ (-(eta0 / 5)) * (n : ℝ) ^ (-(eta0 / 8))) := by ring
          _ = (17 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-((3 : ℝ) / 40 * eta0))) * (n : ℝ) ^ (-(eta0 / 4)) := by
            rw [hexp]; ring
          _ ≤ 1 * (n : ℝ) ^ (-(eta0 / 4)) :=
            mul_le_mul_of_nonneg_right hE0_sm (Real.rpow_nonneg hn_pos.le _)
          _ = _ := one_mul _
      have htail := event6_quad_tail_le (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)
        E0 E1 E2 (event6Thresh n) event6Order (C_v := C_v) (C_z := C_z) (Q_v := Q_v)
        (hinc r) (hshort r) hlong hE2_nn hCv_nn hCz_nn hinv
        (fun u0 hu0 _ hstep_u => dlong_future_long_line_subset_weight_le n r m sr v u0 _ hvG
          (hgrid ▸ ((mem_candidates_iff _ _ _ _).mp hu0).1) hstep_u
          (fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.2.2⟩)
          (hshort r) hlong hfg)
        (fun z0 hz0 _ hstep_z => dlong_future_long_line_subset_weight_le n r m sr z z0 _ hzG
          (hgrid ▸ ((mem_candidates_iff _ _ _ _).mp hz0).1) hstep_z
          (fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.2.2⟩)
          (hshort r) hlong hfg)
        (fun w hw _ hstep_w => (hlong_line r sr hP0 hlong z w hzG
          (hgrid ▸ ((mem_openInRectangle _ _ _ _).mp hw).1) hstep_w).trans
          (mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) hinc_le1))
        (fun w hw _ hstep_w => (hlong_line r sr hP0 hlong v w hvG
          (hgrid ▸ ((mem_openInRectangle _ _ _ _).mp hw).1) hstep_w).trans
          (mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) hinc_le1))
        hprodE1 (hQv r hrR sr hreach hP0 m hrm hmR v hvA) hprodE0
        (Real.rpow_pos_of_pos hn_pos _)
      refine htail.trans ?_
      have hE2_le : E2 ≤ E1 := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
      have hmax : max E0 (max E1 E2) = (n : ℝ) ^ (-(eta0 / 4)) := by
        rw [max_eq_left hE2_le, max_self]
      rw [hmax]
      have hdiv : ((2 * (event6Order : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 4))) / event6Thresh n =
          (2 * (event6Order : ℝ)) ^ 2 * (n : ℝ) ^ (-(eta0 / 8)) := by
        dsimp only [event6Thresh]
        rw [mul_div_assoc, ← Real.rpow_sub hn_pos]; congr 2; ring
      rw [hdiv]
      exact hbud_n
    have hact_le : ((activeVertices n r).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hsub : activeVertices n r ⊆ G := fun v hv => activeVertices_subset_grid n r hv
      have hGc : G.card = n ^ 2 := by simp [G, RawNibbleTarget.grid, sq]
      exact_mod_cast (Finset.card_le_card hsub).trans_eq hGc
    calc
      _ ≤ ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
            (∑ v ∈ activeVertices n r, ∑ z ∈ G, if event6Thresh n ≤ GammaMinusOneTail.quadScore
                (event6Matrix (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
              then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun bits _ =>
          mul_le_mul_of_nonneg_left (hpt bits) (roundLaw_nonneg (sc₀ n) r sr bits (hinc r) (hshort r) hlong)
      _ = ∑ v ∈ activeVertices n r, ∑ z ∈ G, ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
            (if event6Thresh n ≤ GammaMinusOneTail.quadScore
                (event6Matrix (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
              then (1 : ℝ) else 0) := by
        calc
          _ = ∑ bits : (sc₀ n).grid → Bool, ∑ v ∈ activeVertices n r, roundLaw (sc₀ n) r sr bits *
                ∑ z ∈ G, if event6Thresh n ≤ GammaMinusOneTail.quadScore
                    (event6Matrix (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
                  then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun bits _ => Finset.mul_sum _ _ _
          _ = ∑ v ∈ activeVertices n r, ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r sr bits *
                ∑ z ∈ G, if event6Thresh n ≤ GammaMinusOneTail.quadScore
                    (event6Matrix (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
                  then (1 : ℝ) else 0 := Finset.sum_comm
          _ = ∑ v ∈ activeVertices n r, ∑ bits : (sc₀ n).grid → Bool, ∑ z ∈ G, roundLaw (sc₀ n) r sr bits *
                (if event6Thresh n ≤ GammaMinusOneTail.quadScore
                    (event6Matrix (sc₀ n) r sr (aStar0 n) v z ((sc₀ n).rectangle m)) bits
                  then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun bits _ => Finset.mul_sum _ _ _
          _ = _ := Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ ≤ ∑ _v ∈ activeVertices n r, ∑ _z ∈ G, (n : ℝ) ^ (-35 : ℝ) :=
        Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun z hz => hper v hv z hz
      _ = ((activeVertices n r).card : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-35 : ℝ)) := by
        have hGc : (G.card : ℝ) = (n : ℝ) ^ 2 := by
          have : G.card = n ^ 2 := by simp [G, RawNibbleTarget.grid, sq]
          exact_mod_cast this
        simp only [Finset.sum_const, nsmul_eq_mul, hGc]
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-35 : ℝ)) :=
        mul_le_mul_of_nonneg_right hact_le (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hn_pos.le _))
      _ = (n : ℝ) ^ 4 * (n : ℝ) ^ (-35 : ℝ) := by ring
  have hbound := stopped_round_union_prob_le (sc₀ n) t pre bad
    (fun r sr bits => if bad r sr bits then (1 : ℝ) else 0)
    ((n : ℝ) ^ 4 * (n : ℝ) ^ (-35 : ℝ))
    (mul_nonneg (pow_nonneg hn_pos.le 4) (Real.rpow_nonneg hn_pos.le _)) hinc hshort
    (fun _ _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩) hcongr hstep
    (dlongEx6 n t m) (fun out ⟨r, hrt, h1, h2, h3, h4⟩ => ⟨r, hrt, ⟨h1, h2, h3⟩, h4⟩)
  have hle_R : ((t + 1 : ℕ) : ℝ) ≤ (R₀ n : ℝ) := by exact_mod_cast (show t + 1 ≤ R₀ n by omega)
  exact hbound.trans ((mul_le_mul_of_nonneg_right hle_R
    (mul_nonneg (pow_nonneg hn_pos.le 4) (Real.rpow_nonneg hn_pos.le _))).trans_eq (mul_assoc _ _ _).symm)

end Event6Exception

end NibbleDlongExceptions
