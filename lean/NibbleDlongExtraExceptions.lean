import NibbleDlongExceptions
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
open NibbleLongQuadraticCosts PrefixQuadraticCost
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleDlongExtraExceptions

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

theorem certifiedVertexCap_nonneg : 0 ≤ certifiedVertexCap := by
  unfold certifiedVertexCap
  exact mul_nonneg zero_le_two (pow_nonneg (zero_le_one.trans one_le_shortFactorCap) _)

theorem certifiedHarmonicLower_pos : 0 < certifiedHarmonicLower := by
  unfold certifiedHarmonicLower
  exact inv_pos.mpr (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one UShort_nonneg) _)

private theorem stepSize_symm_dlong (a b : Point) : stepSize a b = stepSize b a := by
  unfold stepSize displacementGCD directionSize
  rw [show b.1 - a.1 = -(a.1 - b.1) by omega, show b.2 - a.2 = -(a.2 - b.2) by omega]
  simp only [Int.gcd, Int.natAbs_neg]

theorem det_cyclic_zero {a b c : Point} (h : det a b c = 0) :
    det b c a = 0 ∧ det c a b = 0 ∧ det a c b = 0 ∧ det b a c = 0 ∧ det c b a = 0 := by
  unfold det at h ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem not_collinear_of_lines_distinct {v w z u z' : Point}
    (hvw : v ≠ w) (hdet_vwz : det v w z ≠ 0)
    (hdet_u : det v w u = 0) (huv : u ≠ v) (huw : u ≠ w)
    (hdet_z' : det w z z' = 0) (hz'z : z' ≠ z) (hz'w : z' ≠ w) :
    u ≠ z' ∧ det v z z' ≠ 0 ∧ det v u z' ≠ 0 := by
  have hne_wvz : det w v z ≠ 0 := fun h => hdet_vwz (det_cyclic_zero h).2.2.2.1
  have hne_zwv : det z w v ≠ 0 := fun h => hdet_vwz (det_cyclic_zero h).2.2.2.2
  have huz' : u ≠ z' := by
    intro heq; subst z'
    exact huw (eq_center_of_det_eq_zero hne_wvz (det_cyclic_zero hdet_u).2.2.2.1 hdet_z')
  have hvzz' : det v z z' ≠ 0 := by
    intro h0
    exact hz'z (eq_center_of_det_eq_zero hne_zwv (det_cyclic_zero hdet_z').2.2.2.1
      (det_cyclic_zero h0).2.2.2.1)
  have hvuz' : det v u z' ≠ 0 := by
    intro h0
    have h1 : det v w z' = 0 := by
      unfold det at hdet_u h0 ⊢
      have ha : (u.1 - v.1) * ((w.1 - v.1) * (z'.2 - v.2) - (w.2 - v.2) * (z'.1 - v.1)) = 0 := by
        linear_combination (w.1 - v.1) * h0 + (z'.1 - v.1) * hdet_u
      have hb : (u.2 - v.2) * ((w.1 - v.1) * (z'.2 - v.2) - (w.2 - v.2) * (z'.1 - v.1)) = 0 := by
        linear_combination (w.2 - v.2) * h0 + (z'.2 - v.2) * hdet_u
      rcases mul_eq_zero.mp ha with h1 | h1
      · rcases mul_eq_zero.mp hb with h2 | h2
        · exfalso; apply huv; ext <;> omega
        · exact h2
      · exact h1
    exact hz'w (eq_center_of_det_eq_zero hne_wvz (det_cyclic_zero h1).2.2.2.1 hdet_z')
  exact ⟨huz', hvzz', hvuz'⟩

theorem detFromLine_symm_zero {w d z : Point} :
    detFromLine w d z = 0 ↔ detFromLine z d w = 0 := by
  unfold detFromLine
  constructor <;> intro h <;> linarith

theorem stepSize_le_cutoff0_of_shortDir {w z d' : Point}
    (hwz : w ≠ z) (hd' : d' ∈ shortDirections cutoff0) (hdet : detFromLine w d' z = 0) :
    stepSize z w ≤ cutoff0 := by
  obtain ⟨hd_le, hd_prim, _, hd_ne⟩ := shortDirection_data hd'
  have hdet' : detFromLine z d' w = 0 := detFromLine_symm_zero.mp hdet
  obtain ⟨d, hd_mem, hd_nd, hd_det⟩ := canonical_dir_of_pair z w hwz
  obtain ⟨_, hd_prim', hd_or'⟩ := mem_shortDirections_iff.mp hd_mem
  have hd_or := (mem_shortDirections_iff.mp hd').2.2
  have h1 : d.1 * (w.2 - z.2) = d.2 * (w.1 - z.1) := by unfold detFromLine at hd_det; linarith
  have h2 : d'.1 * (w.2 - z.2) = d'.2 * (w.1 - z.1) := by unfold detFromLine at hdet'; linarith
  have hcross : d.1 * d'.2 = d.2 * d'.1 := by
    have ha : (w.1 - z.1) * (d.1 * d'.2 - d.2 * d'.1) = 0 := by linear_combination d'.1 * h1 - d.1 * h2
    have hb : (w.2 - z.2) * (d.1 * d'.2 - d.2 * d'.1) = 0 := by linear_combination d'.2 * h1 - d.2 * h2
    rcases mul_eq_zero.mp ha with hx | hc
    · rcases mul_eq_zero.mp hb with hy | hc
      · exfalso; apply hwz; ext <;> omega
      · linarith
    · linarith
  have hmul : d.1.natAbs * d'.2.natAbs = d.2.natAbs * d'.1.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hcross
  have hcop' : Nat.Coprime d.1.natAbs d.2.natAbs := hd_prim'
  have hcop : Nat.Coprime d'.1.natAbs d'.2.natAbs := hd_prim
  have hx : d.1.natAbs = d'.1.natAbs :=
    Nat.dvd_antisymm (hcop'.dvd_of_dvd_mul_left ⟨d'.2.natAbs, by linarith⟩)
      (hcop.dvd_of_dvd_mul_left ⟨d.2.natAbs, by linarith⟩)
  have hy : d.2.natAbs = d'.2.natAbs :=
    Nat.dvd_antisymm (hcop'.symm.dvd_of_dvd_mul_left ⟨d'.1.natAbs, by linarith⟩)
      (hcop.symm.dvd_of_dvd_mul_left ⟨d.1.natAbs, by linarith⟩)
  have hd_eq : d = d' := by
    rcases hd_or' with hx1 | rfl <;> rcases hd_or with hx1' | rfl
    · have h1eq : d.1 = d'.1 := by omega
      have h2eq : d.2 = d'.2 := mul_left_cancel₀ (by omega : d.1 ≠ 0) (by rw [← h1eq] at hcross; linarith)
      exact Prod.ext h1eq h2eq
    · exfalso; simp at hx; omega
    · exfalso; simp at hx; omega
    · rfl
  rw [← directionSize_normalizedDirection_eq_stepSize, ← hd_nd, hd_eq]
  exact hd_le

theorem exists_shortDir_of_stepSize_le_cutoff0 {w z : Point}
    (hwz : w ≠ z) (hle : stepSize z w ≤ cutoff0) :
    ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z = 0 := by
  obtain ⟨d, hd_mem, hd_nd, hd_det⟩ := canonical_dir_of_pair z w hwz
  have hds : directionSize d ≤ cutoff0 := by
    rw [hd_nd, directionSize_normalizedDirection_eq_stepSize]; exact hle
  obtain ⟨_, hd_prim, hd_or⟩ := mem_shortDirections_iff.mp hd_mem
  refine ⟨d, mem_shortDirections_iff.mpr ⟨hds, hd_prim, hd_or⟩, detFromLine_symm_zero.mpr hd_det⟩

/-! ### Section 1: Stopped Event 1 and Long-Line Event 3 Exceptions -/

section DlongExtraExceptions

private theorem expectationFrom_split_steps_jump (sc : Schedule) (f : State → ℝ) :
    ∀ (a b k : ℕ) (st : State),
      expectationFrom sc f (a + b) k st =
        expectationFrom sc (fun s => expectationFrom sc f b (k + a) s) a k st := by
  intro a
  induction a with
  | zero => intro b k st; simp [expectationFrom]
  | succ a ih =>
    intro b k st
    rw [Nat.succ_add]
    simp only [expectationFrom]
    refine Finset.sum_congr rfl fun bits _ => ?_
    congr 1
    have h1 := ih b (k + 1) (transition sc k st bits)
    rwa [show k + 1 + a = k + (a + 1) by omega] at h1

private theorem expectationFrom_const_one_jump (sc : Schedule)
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
        expectationFrom sc (fun _ => (1 : ℝ)) m (k + 1) (transition sc k st bits) = 1 := fun bits =>
      ih (k + 1) (transition sc k st bits) (transition_longSurvival_nonneg sc k st hlong bits)
    simp_rw [hstep, mul_one]
    exact roundLaw_sum sc k st

private theorem decode_transition_at_candidate_jump (sc : Schedule) (r : ℕ) (st : State)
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

private theorem stopped_round_union_prob_le_jump {n t : ℕ}
    (ht : t < R₀ n)
    (hinc : ∀ r, 0 ≤ (sc₀ n).increment r)
    (hshort : ∀ r v, 0 ≤ (sc₀ n).shortSurvival r v)
    (pre : ℕ → State → Prop)
    (bad : ℕ → State → ((sc₀ n).grid → Bool) → Prop)
    (hcongr : ∀ r ≤ t, ∀ st bits,
      bad r st (fun u => decode (transition (sc₀ n) r st bits) r u.val) ↔ bad r st bits)
    (outPred : State → Prop)
    (hout : ∀ out, outPred out →
      ∃ r ≤ t,
        let sr := run (sc₀ n) (decode out) r
        pre r sr ∧ bad r sr (fun u => decode out r u.val))
    (B : ℝ) (hB_nn : 0 ≤ B)
    (hstep : ∀ r ≤ t, ∀ st,
      Reachable (sc₀ n) r 0 initial st → pre r st →
      (∑ bits : (sc₀ n).grid → Bool,
        roundLaw (sc₀ n) r st bits * (if bad r st bits then (1 : ℝ) else 0)) ≤ B) :
    expectationFrom (sc₀ n) (fun out => if outPred out then (1 : ℝ) else 0) (t + 1) 0 initial ≤
      (R₀ n : ℝ) * B := by
  let sc := sc₀ n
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
      rw [expectationFrom_split_steps_jump sc _ q 1 0 initial]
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
            · rw [ite_eq_left hbad]; split_ifs <;> norm_num
            · rw [ite_eq_right hbad]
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
            exact hB_nn
        · rw [ite_eq_right hgq]
          calc
            _ ≤ ∑ bits : sc.grid → Bool, roundLaw sc q st bits * 1 := by
              refine Finset.sum_le_sum fun bits _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                  (roundLaw_nonneg sc q st bits (hinc q) (hshort q) hlong)
            _ = 1 := by simp_rw [mul_one]; exact roundLaw_sum sc q st
            _ ≤ 1 + B := le_add_of_nonneg_right hB_nn
      have h1 := expectationFrom_le_of_reachable sc _ _ q 0 initial
        (fun r _ _ => hinc r) (fun r _ _ => hshort r) (fun _ => zero_le_one) hpoint
      rw [SubPoissonMomentClosures.expectationFrom_add] at h1
      have hconst : expectationFrom sc (fun _ => B) q 0 initial = B := by
        have hz : (fun _ : State => B) = fun _ => B * (1 : ℝ) := funext fun _ => (mul_one B).symm
        rw [hz, SubPoissonMomentClosures.expectationFrom_const_mul,
          expectationFrom_const_one_jump sc hinc hshort q 0 initial (fun _ => zero_le_one), mul_one]
      rw [hconst] at h1
      have ih' := ih (by omega)
      push_cast
      linarith
  have hfinal := hmain (t + 1) le_rfl
  refine (expectationFrom_le_of_le sc _ _ (t + 1) 0 initial
    (fun r _ _ => hinc r) (fun r _ _ => hshort r) (fun _ => zero_le_one) ?_).trans
    (hfinal.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t + 1 ≤ R₀ n)) hB_nn))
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

/-- Stopped Event-1 exception on `codedChecks (sc₀ n).grid (sc₀ n).grid` across rounds `r ≤ t`. -/
def dlongEx1 (n t : ℕ) (out : State) : Prop :=
  ∃ r ≤ t,
    let sr := run (sc₀ n) (decode out) r
    GoodPrefix (sc₀ n) (P n) r sr ∧
    ((r = 0 ∧ sr = initial) ∨ P n r sr) ∧
    ∃ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
      (n : ℝ) ^ (eta0 / 10) - 1 <
        ((drawn (sc₀ n) r sr (liftBits (sc₀ n).grid (fun u => decode out r u.val)) ∩
          hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)).card : ℝ)

/-- Probability tail for `dlongEx1`. -/
theorem dlongEx1_prob_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n,
      expectationFrom (sc₀ n)
        (fun out => if dlongEx1 n t out then (1 : ℝ) else 0) (t + 1) 0 initial ≤
        (R₀ n : ℝ) * ((n : ℝ) ^ (6 : ℝ) *
          Real.exp (-((n : ℝ) ^ (eta0 / 10) - 1) + (Real.exp 1 - 1))) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    eventually_codedChecks_initial_hittingWeight_le] with n hn3 hsetup hinit_hit
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hside : (sc₀ n).side = n := sc₀_side_eq n
  intro t ht
  refine stopped_round_union_prob_le_jump ht hinc hshort
    (fun r sr => GoodPrefix (sc₀ n) (P n) r sr ∧ ((r = 0 ∧ sr = initial) ∨ P n r sr))
    (fun r sr bits => ∃ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
      (n : ℝ) ^ (eta0 / 10) - 1 <
        ((drawn (sc₀ n) r sr (liftBits (sc₀ n).grid bits) ∩
          hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)).card : ℝ))
    (fun r _ st bits => by
      have hdrawn : drawn (sc₀ n) r st (liftBits (sc₀ n).grid
          (fun u => decode (transition (sc₀ n) r st bits) r u.val)) =
          drawn (sc₀ n) r st (liftBits (sc₀ n).grid bits) := by
        ext w
        simp only [drawn, Finset.mem_filter]
        constructor
        · rintro ⟨hwC, hbit⟩
          have hwG : w ∈ (sc₀ n).grid := ((mem_candidates_iff _ _ _ _).mp hwC).1
          rw [liftBits_at (sc₀ n).grid _ ⟨w, hwG⟩] at hbit ⊢
          rw [decode_transition_at_candidate_jump (sc₀ n) r st bits ⟨w, hwG⟩ hwC] at hbit
          exact ⟨hwC, hbit⟩
        · rintro ⟨hwC, hbit⟩
          have hwG : w ∈ (sc₀ n).grid := ((mem_candidates_iff _ _ _ _).mp hwC).1
          rw [liftBits_at (sc₀ n).grid _ ⟨w, hwG⟩] at hbit ⊢
          rw [decode_transition_at_candidate_jump (sc₀ n) r st bits ⟨w, hwG⟩ hwC]
          exact ⟨hwC, hbit⟩
      simp only [hdrawn])
    (dlongEx1 n t)
    (fun out h => by
      obtain ⟨r, hr, hgp, hP0, hbad⟩ := h
      exact ⟨r, hr, ⟨hgp, hP0⟩, hbad⟩)
    ((n : ℝ) ^ (6 : ℝ) * Real.exp (-((n : ℝ) ^ (eta0 / 10) - 1) + (Real.exp 1 - 1)))
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le) ?_
  intro r hr st hreach ⟨_, hP0⟩
  have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
  have hinc_le : (sc₀ n).increment r ≤ ((sc₀ n).side : ℝ) ^ (-eta0 / 5) := by
    rw [hside]; exact certifiedSchedule_increment_le cutoff0 eta0 n r hn1
  have hG1 : ∀ j ∈ codedChecks (sc₀ n).grid (sc₀ n).grid,
      hittingWeight (sc₀ n) r st
        (hittingVertices (sc₀ n).grid j.1 (codedTrace (sc₀ n).grid j.2.1 j.2.2)) ≤
      ((sc₀ n).side : ℝ) ^ (eta0 / 20) := by
    rw [hside]
    rcases hP0 with ⟨rfl, rfl⟩ | hP
    · exact hinit_hit
    · exact P_g1a hP
  have hbase := eventOne_union_tail_le (codedChecks (sc₀ n).grid (sc₀ n).grid)
    (fun j => j.1) (fun j => codedTrace (sc₀ n).grid j.2.1 j.2.2)
    (sc₀ n) r st eta0_pos (by rw [hside]; exact hn1) (hinc r) hinc_le (hshort r) hlong hG1
  rw [hside] at hbase
  have hcard : ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) ≤ (n : ℝ) ^ (6 : ℝ) := by
    have hnat : ((codedChecks (sc₀ n).grid (sc₀ n).grid).card : ℝ) ≤ ((n ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast certified_codedChecks_card_le n
    rw [Nat.cast_pow, ← Real.rpow_natCast] at hnat
    exact hnat
  convert hbase.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)

/-- Long-line Event-3 weight at coordinate `u` for base `v` and future rectangle `R_m`. -/
noncomputable def dlongEvent3LongWeight (n r m : ℕ) (st : State) (v : Point)
    (u : (sc₀ n).grid) : ℝ :=
  if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ aStar0 n < stepSize v u.val then
    ∑ w ∈ (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter
        (fun w => w ≠ v ∧ w ≠ u.val ∧ det v u.val w = 0),
      1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)
  else 0

theorem dlongEvent3LongWeight_nonneg (n r m : ℕ) (st : State) (v : Point)
    (hshort : ∀ w, 0 ≤ (sc₀ n).shortSurvival r w) (hlong : ∀ w, 0 ≤ st.longSurvival w)
    (u : (sc₀ n).grid) :
    0 ≤ dlongEvent3LongWeight n r m st v u := by
  unfold dlongEvent3LongWeight
  split_ifs
  · exact Finset.sum_nonneg fun w _ =>
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
  · exact le_rfl

/-- Threshold for `dlongEx3Long`: `(1 + log n)^2`. -/
noncomputable def dlongEvent3Thresh (n : ℕ) : ℝ := (1 + Real.log (n : ℝ)) ^ 2

/-- Stopped long-line Event-3 exception for `Comp.dlong` (no `IsOpen` needed on `v`). -/
def dlongEx3Long (n t m : ℕ) (out : State) : Prop :=
  ∃ r ≤ t,
    let sr := run (sc₀ n) (decode out) r
    GoodPrefix (sc₀ n) (P n) r sr ∧
    ((r = 0 ∧ sr = initial) ∨ P n r sr) ∧
    qlongFutureGood n r m m sr ∧
    ∃ v ∈ activeVertices n r,
      dlongEvent3Thresh n <
        WeightedBernoulliChernoff.score
          (dlongEvent3LongWeight n r m sr v)
          (fun u => decode out r u.val)

/-- Conditional first-moment bound for `dlongEvent3LongWeight`. -/
theorem dlong_event3Long_mean_le :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st →
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      ∀ m, r ≤ m → m < R₀ n →
        ∀ v ∈ activeVertices n r,
          (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r st u *
              dlongEvent3LongWeight n r m st v u) ≤
            17 * (sc₀ n).increment r * (1 + Real.log (n : ℝ)) := by
  filter_upwards [dlong_event6_Qv_le] with n hQv
  intro r hr st hreach hP0 m hrm hmR v hv
  have hswap : (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r st u *
        dlongEvent3LongWeight n r m st v u) =
      ∑ w ∈ (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter
          (fun w => w ≠ v ∧ aStar0 n < stepSize v w),
        (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)) *
          ∑ u ∈ (candidates (sc₀ n) r st).filter (fun u => u ≠ v ∧ u ≠ w ∧ det v w u = 0),
            sampling (sc₀ n) r st u := by
    let O := openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)
    let hW : Point → ℝ := fun w => 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)
    have h1 : (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r st u *
          dlongEvent3LongWeight n r m st v u) =
        ∑ u : (sc₀ n).grid, ∑ w ∈ O,
          if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ aStar0 n < stepSize v u.val ∧
              w ≠ v ∧ w ≠ u.val ∧ det v u.val w = 0 then
            sampling (sc₀ n) r st u.val * hW w
          else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold dlongEvent3LongWeight
      by_cases hu : u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ aStar0 n < stepSize v u.val
      · rw [ite_eq_left hu, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : w ≠ v ∧ w ≠ u.val ∧ det v u.val w = 0
        · rw [ite_eq_left hw, ite_eq_left ⟨hu.1, hu.2.1, hu.2.2, hw⟩]; rfl
        · rw [ite_eq_right hw, ite_eq_right (fun h => hw h.2.2.2)]
      · rw [ite_eq_right hu, mul_zero]
        exact (Finset.sum_eq_zero fun w _ => ite_eq_right fun h => hu ⟨h.1, h.2.1, h.2.2.1⟩).symm
    rw [h1, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w ≠ v ∧ aStar0 n < stepSize v w
    · rw [ite_eq_left hw, Finset.mul_sum]
      have hterm : (∑ u : (sc₀ n).grid,
            if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ aStar0 n < stepSize v u.val ∧
                w ≠ v ∧ w ≠ u.val ∧ det v u.val w = 0 then
              sampling (sc₀ n) r st u.val * hW w
            else 0) =
          ∑ u : (sc₀ n).grid,
            if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ det v w u.val = 0 then
              hW w * sampling (sc₀ n) r st u.val
            else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : (u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ aStar0 n < stepSize v u.val ∧
            w ≠ v ∧ w ≠ u.val ∧ det v u.val w = 0) ↔
            (u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ v ∧ u.val ≠ w ∧ det v w u.val = 0) := by
          constructor
          · rintro ⟨h1, h2, _, _, h5, h6⟩
            exact ⟨h1, h2, h5.symm, (det_cyclic_zero h6).2.2.1⟩
          · rintro ⟨h1, h2, h3, h4⟩
            have hstep : stepSize v u.val = stepSize v w :=
              (NibbleGammaSystem.stepSize_eq_of_det_zero hw.1.symm h2.symm h4).symm
            exact ⟨h1, h2, hstep ▸ hw.2, hw.1, h3.symm, (det_cyclic_zero h4).2.2.1⟩
        exact if_congr hiff (mul_comm _ _) rfl
      rw [hterm, Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
      rw [Finset.sum_attach ((sc₀ n).grid) (fun u =>
        if u ∈ candidates (sc₀ n) r st ∧ u ≠ v ∧ u ≠ w ∧ det v w u = 0 then
          hW w * sampling (sc₀ n) r st u else 0)]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨((mem_candidates_iff _ _ _ _).mp h1).1, h1, h2, h3, h4⟩
    · rw [ite_eq_right hw]
      refine Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hw ?_
      refine ⟨h.2.2.2.1, ?_⟩
      have hstep : stepSize v w = stepSize v u.val :=
        (NibbleGammaSystem.stepSize_eq_of_det_zero h.2.1.symm h.2.2.2.1.symm h.2.2.2.2.2).symm
      rw [hstep]; exact h.2.2.1
  rw [hswap]
  exact hQv r hr st hreach hP0 m hrm hmR v hv

/-- Probability tail for `dlongEx3Long`. -/
theorem dlongEx3Long_prob_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ m, t + 1 ≤ m → m < R₀ n →
      expectationFrom (sc₀ n)
        (fun out => if dlongEx3Long n t m out then (1 : ℝ) else 0) (t + 1) 0 initial ≤
        (R₀ n : ℝ) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-35 : ℝ)) := by
  have hcher := NibbleGammaSystem.eventually_chernoff_log_cube_le
    (C := 17 * Real.exp 1) (β := eta0 / 5) (c := 1) (A := 35)
    (by norm_num [eta0]) zero_lt_one (by norm_num)
  have hμ_small : Tendsto (fun n : ℕ => (17 : ℝ) * (n : ℝ) ^ (-(eta0 / 5))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop
      (show 0 < eta0 / 5 by norm_num [eta0])).const_mul 17
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    dlong_event3Long_mean_le, hcher, hμ_small.eventually_le_const zero_lt_one] with
    n hn3 hsetup hmean hcher_n hsmall_m
  obtain ⟨_, hgrid, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have h1log_pos : 0 < 1 + Real.log (n : ℝ) := zero_lt_one.trans_le h1log
  intro t ht m htm hmR
  refine stopped_round_union_prob_le_jump ht hinc hshort
    (fun r sr => GoodPrefix (sc₀ n) (P n) r sr ∧ ((r = 0 ∧ sr = initial) ∨ P n r sr) ∧
      qlongFutureGood n r m m sr)
    (fun r sr bits => ∃ v ∈ activeVertices n r,
      dlongEvent3Thresh n < WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m sr v) bits)
    (fun r _ st bits => by
      have hsc : ∀ v, WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st v)
          (fun u => decode (transition (sc₀ n) r st bits) r u.val) =
          WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st v) bits := by
        intro v
        unfold WeightedBernoulliChernoff.score
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u.val ∈ candidates (sc₀ n) r st
        · dsimp only; rw [decode_transition_at_candidate_jump (sc₀ n) r st bits u hu]
        · have hw0 : dlongEvent3LongWeight n r m st v u = 0 := by
            unfold dlongEvent3LongWeight; exact ite_eq_right fun h => hu h.1
          simp [hw0]
      simp only [hsc])
    (dlongEx3Long n t m)
    (fun out h => by
      obtain ⟨r, hr, hgp, hP0, hfg, hv⟩ := h
      exact ⟨r, hr, ⟨hgp, hP0, hfg⟩, hv⟩)
    ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-35 : ℝ))
    (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)) ?_
  intro r hr st hreach ⟨_, hP0, hfg⟩
  have hrR : r < R₀ n := lt_of_le_of_lt hr ht
  have hrm : r ≤ m := by omega
  have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
  have hper_v : ∀ v ∈ activeVertices n r,
      (∑ bits : (sc₀ n).grid → Bool,
        roundLaw (sc₀ n) r st bits *
          (if dlongEvent3Thresh n <
              WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st v) bits
           then (1 : ℝ) else 0)) ≤ (n : ℝ) ^ (-35 : ℝ) := by
    intro v hv
    have hvG : v ∈ RawNibbleTarget.grid n := activeVertices_subset_grid n r hv
    let B : ℝ := (n : ℝ) ^ (-(eta0 / 8))
    let μ₀ : ℝ := 17 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-(eta0 / 5))
    have hB_pos : 0 < B := Real.rpow_pos_of_pos hn_pos _
    have hμ₀_pos : 0 < μ₀ := mul_pos (mul_pos (by norm_num) h1log_pos) (Real.rpow_pos_of_pos hn_pos _)
    have hw_nn : ∀ u, 0 ≤ dlongEvent3LongWeight n r m st v u :=
      dlongEvent3LongWeight_nonneg n r m st v (hshort r) hlong
    have hw_le : ∀ u, dlongEvent3LongWeight n r m st v u ≤ B := by
      intro u
      unfold dlongEvent3LongWeight
      split_ifs with hu
      · refine dlong_future_long_line_subset_weight_le n r m st v u.val _ hvG
          (hgrid ▸ u.property) hu.2.2 ?_ (hshort r) hlong hfg
        intro w hw
        obtain ⟨hwO, _, _, hdet⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hwO, hdet⟩
      · exact hB_pos.le
    have hmu := hmean r hrR st hreach hP0 m hrm hmR v hv
    have hinc_le : (sc₀ n).increment r ≤ (n : ℝ) ^ (-(eta0 / 5)) := by
      simpa only [neg_div] using certifiedSchedule_increment_le cutoff0 eta0 n r hn1
    have hmu_le : (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r st u *
        dlongEvent3LongWeight n r m st v u) ≤ μ₀ := by
      refine hmu.trans ?_
      dsimp only [μ₀]
      have h1 := mul_le_mul_of_nonneg_left hinc_le (by norm_num : (0 : ℝ) ≤ 17)
      have h2 := mul_le_mul_of_nonneg_right h1 h1log_pos.le
      linarith
    have hth_pos : 0 < dlongEvent3Thresh n := pow_pos h1log_pos 2
    have hdiv_eq : μ₀ / dlongEvent3Thresh n =
        (17 / (1 + Real.log (n : ℝ))) * (n : ℝ) ^ (-(eta0 / 5)) := by
      dsimp only [μ₀, dlongEvent3Thresh]
      field_simp [h1log_pos.ne']
    have hμ_le_t : μ₀ ≤ dlongEvent3Thresh n := by
      rw [← div_le_one hth_pos, hdiv_eq]
      have h1 : 17 / (1 + Real.log (n : ℝ)) ≤ 17 := div_le_self (by norm_num) h1log
      exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)).trans hsmall_m
    have hch := GammaMinusOneTail.weighted_chernoff_tail
      (roundProbs (sc₀ n) r st) (dlongEvent3LongWeight n r m st v) B μ₀ (dlongEvent3Thresh n)
      (roundProbs_nonneg (sc₀ n) r st (hinc r) (hshort r) hlong)
      (roundProbs_le_one (sc₀ n) r st)
      hw_nn hw_le hB_pos hμ₀_pos hμ_le_t hmu_le
    have htail_eq : (∑ bits : (sc₀ n).grid → Bool,
          roundLaw (sc₀ n) r st bits *
            (if dlongEvent3Thresh n <
                WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st v) bits
             then (1 : ℝ) else 0)) ≤
        (Real.exp 1 * μ₀ / dlongEvent3Thresh n) ^ (dlongEvent3Thresh n / B) := by
      have hch' : (∑ bits : (sc₀ n).grid → Bool,
            roundLaw (sc₀ n) r st bits *
              (if dlongEvent3Thresh n ≤
                  WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st v) bits
               then (1 : ℝ) else 0)) ≤
          (Real.exp 1 * μ₀ / dlongEvent3Thresh n) ^ (dlongEvent3Thresh n / B) := by
        simpa only [roundLaw_eq_law] using hch
      refine (Finset.sum_le_sum fun bits _ => ?_).trans hch'
      have hlaw_nn : 0 ≤ roundLaw (sc₀ n) r st bits :=
        roundLaw_nonneg (sc₀ n) r st bits (hinc r) (hshort r) hlong
      refine mul_le_mul_of_nonneg_left ?_ hlaw_nn
      by_cases hgt : dlongEvent3Thresh n <
          WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st v) bits
      · rw [ite_eq_left hgt, ite_eq_left hgt.le]
      · rw [ite_eq_right hgt]; split_ifs <;> norm_num
    refine htail_eq.trans ?_
    have hb_le : Real.exp 1 * μ₀ / dlongEvent3Thresh n ≤
        (17 * Real.exp 1) * (n : ℝ) ^ (-(eta0 / 5)) := by
      rw [mul_div_assoc, hdiv_eq]
      have h1 : 17 / (1 + Real.log (n : ℝ)) ≤ 17 := div_le_self (by norm_num) h1log
      calc
        _ ≤ Real.exp 1 * (17 * (n : ℝ) ^ (-(eta0 / 5))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)) (Real.exp_pos 1).le
        _ = _ := by ring
    have hk_ge : 1 * (Real.log (n : ℝ)) ^ 2 ≤ dlongEvent3Thresh n / B := by
      have hB_le : B ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
      have h1 : (Real.log (n : ℝ)) ^ 2 ≤ dlongEvent3Thresh n := by
        unfold dlongEvent3Thresh
        exact pow_le_pow_left₀ hlog_nn (by linarith) 2
      have h2 : dlongEvent3Thresh n ≤ dlongEvent3Thresh n / B :=
        (le_div_iff₀ hB_pos).mpr (mul_le_of_le_one_right hth_pos.le hB_le)
      linarith
    exact hcher_n (div_nonneg (mul_nonneg (Real.exp_pos 1).le hμ₀_pos.le) hth_pos.le) hb_le hk_ge
  have hunion : (∑ bits : (sc₀ n).grid → Bool,
        roundLaw (sc₀ n) r st bits *
          (if ∃ v ∈ activeVertices n r,
              dlongEvent3Thresh n <
                WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st v) bits
           then (1 : ℝ) else 0)) ≤
      ∑ v ∈ activeVertices n r,
        ∑ bits : (sc₀ n).grid → Bool,
          roundLaw (sc₀ n) r st bits *
            (if dlongEvent3Thresh n <
                WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st v) bits
             then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun bits _ => ?_
    rw [← Finset.mul_sum]
    have hlaw_nn : 0 ≤ roundLaw (sc₀ n) r st bits :=
      roundLaw_nonneg (sc₀ n) r st bits (hinc r) (hshort r) hlong
    refine mul_le_mul_of_nonneg_left ?_ hlaw_nn
    by_cases hex : ∃ v ∈ activeVertices n r,
        dlongEvent3Thresh n <
          WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st v) bits
    · rw [ite_eq_left hex]
      obtain ⟨v, hv, hgt⟩ := hex
      exact (ite_eq_left hgt).symm.le.trans
        (Finset.single_le_sum (f := fun v' => if dlongEvent3Thresh n <
          WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st v') bits
          then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hv)
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hcard : ((activeVertices n r).card : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    have hsub : activeVertices n r ⊆ RawNibbleTarget.grid n :=
      fun _ hw => activeVertices_subset_grid n r hw
    have hnat : ((activeVertices n r).card : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
      have hc := (Finset.card_le_card hsub).trans_eq (grid_card_eq n)
      exact_mod_cast hc
    rw [Nat.cast_pow, ← Real.rpow_natCast] at hnat
    exact hnat
  have hfin : (∑ bits : (sc₀ n).grid → Bool,
        roundLaw (sc₀ n) r st bits *
          (if ∃ v ∈ activeVertices n r,
              dlongEvent3Thresh n <
                WeightedBernoulliChernoff.score (dlongEvent3LongWeight n r m st v) bits
           then (1 : ℝ) else 0)) ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-35 : ℝ) := by
    calc
      _ ≤ ∑ _v ∈ activeVertices n r, (n : ℝ) ^ (-35 : ℝ) :=
          hunion.trans (Finset.sum_le_sum hper_v)
      _ = ((activeVertices n r).card : ℝ) * (n : ℝ) ^ (-35 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-35 : ℝ) :=
          mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hn_pos.le _)
  convert hfin

end DlongExtraExceptions

end NibbleDlongExtraExceptions
