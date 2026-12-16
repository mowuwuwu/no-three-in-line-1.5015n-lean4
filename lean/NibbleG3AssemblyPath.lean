import NibbleG3Variation

/-! Single-line one-sided Freedman first-failure tail bound `g3LineUpperCq_stoppedFailureMass_le`
    for `medLineObservable` on medium directions `cutoff0 < directionSize d ≤ aStar0 n`. -/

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
open NibbleG3JumpBounds NibbleG3Variation
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleG3AssemblyPath

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst UShort cShortGap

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

private theorem cq_primitiveLine_le {n q : ℕ} {s : State} (hCq : Cq n q s)
    {z : Point} (hz : z ∈ (sc₀ n).grid) (v d : Point)
    (hOff : detFromLine v d z ≠ 0) :
    ((hittingVertices (sc₀ n).grid z (lineVertices (sc₀ n).grid v d) ∩ s.raw).card : ℝ) ≤
      (n : ℝ) ^ (eta0 / 10) := by
  rw [lineVertices_eq_lineTrace_pointAt_one]
  rw [detFromLine_eq_det_pointAt_one] at hOff
  have hou : v ≠ pointAt v d 1 := by
    intro h
    rw [← h] at hOff
    exact hOff (det_self_left_eq_zero v z)
  rcases (lineTrace (sc₀ n).grid v (pointAt v d 1)).eq_empty_or_nonempty with hempty | hne
  · have hE : hittingVertices (sc₀ n).grid z (lineTrace (sc₀ n).grid v (pointAt v d 1)) = ∅ := by
      rw [hempty]; ext x; simp [hittingVertices]
    rw [hE, Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · by_cases hcard : (lineTrace (sc₀ n).grid v (pointAt v d 1)).card = 1
    · obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hcard
      have ha_mem : a ∈ lineTrace (sc₀ n).grid v (pointAt v d 1) := haEq ▸ Finset.mem_singleton_self a
      have haG : a ∈ (sc₀ n).grid := (Finset.mem_filter.mp ha_mem).1
      have haz : z ∉ codedTrace (sc₀ n).grid a a := by
        rw [codedTrace, ite_eq_left rfl, ← haEq]
        exact fun hzL => hOff (Finset.mem_filter.mp hzL).2
      have hj : (z, a, a) ∈ codedChecks (sc₀ n).grid (sc₀ n).grid := by
        unfold codedChecks
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hz, hz⟩,
            Finset.mem_product.mpr ⟨haG, haG⟩⟩, haz⟩
      have htr : codedTrace (sc₀ n).grid a a = lineTrace (sc₀ n).grid v (pointAt v d 1) := by
        rw [codedTrace, ite_eq_left rfl, haEq]
      simpa only [htr] using hCq (z, a, a) hj
    · obtain ⟨a, _, b, _, hj, htr⟩ :=
        exists_codedCheck_of_nonempty_lineTrace (sc₀ n).grid hz hou hOff hne
      simpa only [htr] using hCq (z, a, b) hj

/-- Single-line one-sided upper deviation test for `(n, v, d)` at round `q`. -/
def g3LineUpper (n : ℕ) (v d : Point) (q : ℕ) (s : State) : Prop :=
  let plan := certifiedPlan cutoff0 eta0 n
  let L := lineVertices plan.grid v d
  let m := ((lineVertices (plan.grid ∩ plan.rectangle q) v d).card : ℝ) / plan.side
  (L ∩ s.raw).card ≤ 1 →
    medLineGamma (sc₀ n) L (decode s) q * hittingWeight (sc₀ n) q s L - m ≤
      errOf n * max m (g3Floor n)

/-- `Cq`-conditioned single-line one-sided upper deviation test. -/
def g3LineUpperCq (n : ℕ) (v d : Point) (q : ℕ) (s : State) : Prop :=
  Cq n q s → g3LineUpper n v d q s

/-- Deviation boundary `boundary_g3 n = (1/2) * n^(-2/5 * eta0)`. -/
noncomputable def boundary_g3 (n : ℕ) : ℝ :=
  (1 / 2) * (n : ℝ) ^ (-(2 : ℝ) / 5 * eta0)

/-- Single-line Freedman first-failure tail bound for `g3LineUpperCq n v d`. -/
theorem g3LineUpperCq_stoppedFailureMass_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ v ∈ RawNibbleTarget.grid n,
      ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        stoppedFailureMass (sc₀ n) (P n) (g3LineUpperCq n v d) t ≤
          2 * (n : ℝ) ^ (-25 : ℝ) + (R₀ n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) := by
  have hcaps : ∀ᶠ n : ℕ in atTop,
      0 < M_g3 n ∧ M_g3 n ≤ CM_g3 * (Real.log (n : ℝ)) ^ 0 * (n : ℝ) ^ (-((19 : ℝ) / 5 * eta0)) ∧
      0 < V_g3 n ∧ V_g3 n ≤ CV_g3 * (Real.log (n : ℝ)) ^ 1 * (n : ℝ) ^ (-((19 : ℝ) / 5 * eta0)) ∧
      (1 / 2 : ℝ) * (n : ℝ) ^ (-((2 : ℝ) / 5 * eta0)) ≤ boundary_g3 n := by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hM_pos : 0 < M_g3 n := mul_pos CM_g3_pos (Real.rpow_pos_of_pos hn_pos _)
    have hV_pos : 0 < V_g3 n :=
      mul_pos (mul_pos CV_g3_pos (by simpa using hlog_pos)) (Real.rpow_pos_of_pos hn_pos _)
    refine ⟨hM_pos, ?_, hV_pos, ?_, ?_⟩
    · unfold M_g3; rw [pow_zero, mul_one, show -((19 : ℝ) / 5 * eta0) = -(19 : ℝ) / 5 * eta0 by ring]
    · unfold V_g3; rw [show -((19 : ℝ) / 5 * eta0) = -(19 : ℝ) / 5 * eta0 by ring]
    · unfold boundary_g3; rw [show -((2 : ℝ) / 5 * eta0) = -(2 : ℝ) / 5 * eta0 by ring]
  have htail := eventually_g4_tail_of_general_rates M_g3 V_g3 boundary_g3 0 1
    (CM := CM_g3) (CV := CV_g3) (c := 1 / 2) (β := (2 : ℝ) / 5 * eta0)
    (γM := (19 : ℝ) / 5 * eta0) (γV := (19 : ℝ) / 5 * eta0)
    (by norm_num) (by norm_num [eta0]) (by norm_num [eta0]) hcaps
  filter_upwards [htail, hcaps, eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, g3_active_gap_le,
    g3_round_variation_increment_le, medLineObservable_step_drift_le,
    accumulated_med_drift_le_quarter, g3Ex2_prob_le] with
    n htail_n caps hn3 hcut hsetup hgap_n hvar_n hdrift_n hacc_n hex2_n
  obtain ⟨hM_pos, _, hV_pos, _, hbd_ge⟩ := caps
  obtain ⟨_, hgrid_eq, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn1R : (1 : ℝ) ≤ n := by linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : Real.log 3 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
    have hgt : (1 : ℝ) < Real.log 3 := by
      have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    linarith
  have hb_pos : 0 < boundary_g3 n :=
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _)).trans_le hbd_ge
  have hk_pos : 0 < (sc₀ n).grid.card := by
    have hne : (sc₀ n).grid.Nonempty := by
      have h0 : (0, 0) ∈ (sc₀ n).grid := by
        rw [hgrid_eq]; simp [RawNibbleTarget.grid, Finset.mem_product]; omega
      exact ⟨(0, 0), h0⟩
    exact Finset.card_pos.mpr hne
  let order : Fin (sc₀ n).grid.card ≃ (sc₀ n).grid := (Finset.equivFin (sc₀ n).grid).symm
  let k := (sc₀ n).grid.card
  have hplan_grid := certifiedPlan_grid_eq n
  have hgrid := sc₀_grid_eq n
  intro t ht v hv d hd
  let plan := certifiedPlan cutoff0 eta0 n
  let act := g3Active n t v d order hk_pos
  let sc_fn := g3Score n t v d
  let obs : ℕ → State → ℝ := fun q s => medLineObservable plan q (t + 1) s v d
  have hpath : ∀ out, bitReachable (sc₀ n) order hk_pos act sc_fn (k * (t + 1)) 0
      (initialExposure (sc₀ n)) out →
      GoodPrefix (sc₀ n) (P n) t out.state →
      ¬ g3LineUpperCq n v d (t + 1) out.state →
      ¬ g3shortEx2 n t v d out.state →
      boundary_g3 n ≤ |out.value| ∧ out.variation ≤ V_g3 n := by
    intro out hreach_bit hgp_out hnot_line hnot_ex2
    have hCq_out : Cq n (t + 1) out.state := by
      by_contra hncq; exact hnot_line fun h => absurd h hncq
    have hfail : ¬ g3LineUpper n v d (t + 1) out.state := fun hl => hnot_line fun _ => hl
    have hcard_out : (lineVertices plan.grid v d ∩ out.state.raw).card ≤ 1 := by
      by_contra hgt; exact hfail fun h => absurd h hgt
    obtain ⟨bits, expSt, hexp0, hexpR, hnext, _, hreplay, hreach_st⟩ :=
      bitReachable_multi_round (sc₀ n) order hk_pos act sc_fn hinc hshort (t + 1) out hreach_bit
    have hraw_mono : ∀ q ≤ t + 1, (expSt q).state.raw ⊆ out.state.raw := by
      intro q hq
      have hstep_sub : ∀ a b, a ≤ b → b ≤ t + 1 → (expSt a).state.raw ⊆ (expSt b).state.raw := by
        intro a b hab
        induction b with
        | zero =>
          intro _; have ha0 : a = 0 := by omega
          rw [ha0]
        | succ b ih =>
          intro hb
          by_cases ha : a = b + 1
          · subst ha; exact Finset.Subset.rfl
          · have h1 := ih (by omega) (by omega)
            have h2 : (expSt b).state.raw ⊆ (expSt (b + 1)).state.raw := by
              rw [hnext b (by omega), roundExposurePath_state]
              exact fun u hu => Finset.mem_union_left _ hu
            exact h1.trans h2
      rw [← hexpR]; exact hstep_sub q (t + 1) hq le_rfl
    have hcard_all : ∀ q ≤ t + 1, (lineVertices plan.grid v d ∩ (expSt q).state.raw).card ≤ 1 := by
      intro q hq
      exact (Finset.card_le_card (Finset.inter_subset_inter_left (hraw_mono q hq))).trans hcard_out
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
    have hobs0_le : obs 0 (expSt 0).state ≤ medLineRef n (t + 1) v d := by
      rw [hexp0]
      change medLineObservable plan 0 (t + 1) initial v d ≤ medLineRef n (t + 1) v d
      rw [medLineObservable_initial]
      exact le_max_left _ _
    have hobs0_le2 : obs 0 (expSt 0).state ≤ 2 * medLineRef n (t + 1) v d := by
      linarith [hobs0_le, medLineRef_nonneg n (t + 1) v d]
    -- Stopping round `S`: first `r ≤ t` with `obs r > 2 * medLineRef`, or `t + 1` if none.
    let exceed : ℕ → Prop := fun r => 2 * medLineRef n (t + 1) v d < obs r (expSt r).state
    let S : ℕ := if h : ∃ r ≤ t, exceed r then Nat.find h else t + 1
    have hS_le : S ≤ t + 1 := by
      dsimp only [S]
      split_ifs with h
      · exact Nat.le_succ_of_le (Nat.find_spec h).1
      · exact le_rfl
    have hbefore_le : ∀ r < S, obs r (expSt r).state ≤ 2 * medLineRef n (t + 1) v d := by
      intro r hr
      dsimp only [S] at hr
      split_ifs at hr with h
      · have hfind_le : Nat.find h ≤ t := (Nat.find_spec h).1
        by_contra hgt
        push Not at hgt
        exact Nat.find_min h hr ⟨by omega, hgt⟩
      · push Not at h
        exact not_lt.mp (h r (by omega))
    have hS_exceed : S = t + 1 ∨ (S ≤ t ∧ 2 * medLineRef n (t + 1) v d < obs S (expSt S).state) := by
      dsimp only [S]
      split_ifs with h
      · exact Or.inr (Nat.find_spec h)
      · exact Or.inl rfl
    have hroundGood_lt : ∀ r < S, g3RoundGood n t v d r (expSt r).state := by
      intro r hr
      have hrt : r ≤ t := by omega
      refine ⟨hrt, hreach_st r (by omega), hgp_all r hrt, hP0_all r hrt, hcard_all r (by omega), ?_⟩
      intro q hqr
      have hrun_q : run (sc₀ n) (decode (expSt r).state) q = (expSt q).state := by
        rw [hreplay r (by omega), replay_eq (sc₀ n) (decode out.state) hqr,
          ← hreplay q (by omega)]
      rw [hrun_q]
      exact hbefore_le q (lt_of_le_of_lt hqr hr)
    -- Active is `true` for all steps in rounds `r < S`.
    have hact_lt : ∀ r < S, ∀ j < k,
        act (k * r + j) (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) j) = true := by
      intro r hr j hjk
      have hdiv : (k * r + j) / k = r := by
        rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hjk, Nat.add_zero]
      have hpath_st := roundExposurePath_state_before (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) j hjk
      have hpath_b := roundExposurePath_bits_agree (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) j hjk
      change g3Active n t v d order hk_pos (k * r + j)
        (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) j) = true
      rw [g3Active, hdiv, hpath_st, decide_eq_true_eq]
      refine ⟨hroundGood_lt r hr, ?_⟩
      intro hz_off
      set z := coordinate order hk_pos (k * r + j)
      have hsub_raw : ((revealed order (k * r + j)).filter fun u =>
          (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) j).bits u = true ∧
          u.val ∈ candidates (sc₀ n) r (expSt r).state ∧
          u.val ∈ hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d)).card ≤
          (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d) ∩ out.state.raw).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro u hu
        obtain ⟨hurev, hbu, huC, huH⟩ := Finset.mem_filter.mp hu
        have hbits_u : bits r u = true := by rw [← hpath_b u hurev]; exact hbu
        have hu_drawn : u.val ∈ (expSt (r + 1)).state.raw := by
          rw [hnext r (by omega), roundExposurePath_state]
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huC, by
            rw [liftBits, dif_pos u.property]; exact hbits_u⟩)
        exact Finset.mem_inter.mpr ⟨huH, hraw_mono (r + 1) (by omega) hu_drawn⟩
      exact (show _ ≤ _ by exact_mod_cast hsub_raw).trans
        (cq_primitiveLine_le hCq_out z.property v d hz_off)
    -- Active is `false` for all steps in rounds `S ≤ r < t + 1`.
    have hact_ge : ∀ r, S ≤ r → r < t + 1 → ∀ j < k,
        act (k * r + j) (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) j) = false := by
      intro r hrS hrt j hjk
      have hdiv : (k * r + j) / k = r := by
        rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hjk, Nat.add_zero]
      have hpath_st := roundExposurePath_state_before (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) j hjk
      change g3Active n t v d order hk_pos (k * r + j)
        (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) j) = false
      rw [g3Active, hdiv, hpath_st, decide_eq_false_iff_not]
      intro hgood_r
      have hS_lt : S ≤ t ∧ 2 * medLineRef n (t + 1) v d < obs S (expSt S).state := by
        rcases hS_exceed with hEq | hLt
        · omega
        · exact hLt
      have hle := hgood_r.1.2.2.2.2.2 S hrS
      have hrun_S : run (sc₀ n) (decode (expSt r).state) S = (expSt S).state := by
        rw [hreplay r (by omega), replay_eq (sc₀ n) (decode out.state) hrS,
          ← hreplay S (by omega)]
      rw [hrun_S] at hle
      linarith [hS_lt.2]
    -- Value and variation freeze after round `S`.
    have hfreeze : ∀ q, S ≤ q → q ≤ t + 1 →
        (expSt q).value = (expSt S).value ∧ (expSt q).variation = (expSt S).variation := by
      intro q hSq
      induction q with
      | zero =>
        intro _
        have hS0 : S = 0 := by omega
        rw [hS0]; exact ⟨rfl, rfl⟩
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
    -- One-sided martingale drift telescoping up to round `S`.
    let drift : ℕ → ℝ := fun r =>
      expect (roundProbs (sc₀ n) r (expSt r).state) (sc_fn r (expSt r).state) - obs r (expSt r).state
    have htel_eq : ∀ q ≤ S,
        obs q (expSt q).state - obs 0 (expSt 0).state - (expSt q).value =
          ∑ r ∈ Finset.range q, drift r := by
      intro q
      induction q with
      | zero =>
        intro _; rw [hexp0]; simp [initialExposure]
      | succ q ih =>
        intro hqS
        have hq_lt : q < S := by omega
        have hv := roundExposurePath_value (sc₀ n) order hk_pos act sc_fn q (expSt q) (bits q)
          (hact_lt q hq_lt)
        have hst_next : (expSt (q + 1)).state = transition (sc₀ n) q (expSt q).state (bits q) := by
          rw [hnext q (by omega), roundExposurePath_state]
        have hval_next : (expSt (q + 1)).value = (expSt q).value +
            (sc_fn q (expSt q).state (bits q) -
              ∑ y : (sc₀ n).grid → Bool, roundLaw (sc₀ n) q (expSt q).state y * sc_fn q (expSt q).state y) := by
          rw [hnext q (by omega)]; exact hv
        have hexp_eq : (∑ y : (sc₀ n).grid → Bool,
              roundLaw (sc₀ n) q (expSt q).state y * sc_fn q (expSt q).state y) =
            expect (roundProbs (sc₀ n) q (expSt q).state) (sc_fn q (expSt q).state) := by
          unfold expect; simp_rw [roundLaw_eq_law]
        have hobs_next : obs (q + 1) (expSt (q + 1)).state = sc_fn q (expSt q).state (bits q) := by
          rw [hst_next]; rfl
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_lt hq_lt)]
        dsimp only [drift]
        rw [hval_next, hexp_eq, hobs_next]
        ring
    have hdrift_sum_le : ∑ r ∈ Finset.range S, drift r ≤
        (1 / 4) * errOf n * medLineRef n (t + 1) v d := by
      have hper : ∀ r ∈ Finset.range S, drift r ≤ medDriftRate n r * (2 * medLineRef n (t + 1) v d) := by
        intro r hr
        have hrS : r < S := Finset.mem_range.mp hr
        have hstep := hdrift_n (t + 1) r (by omega) (show t + 1 ≤ R₀ n by omega) (expSt r).state
          (hreach_st r (by omega)) (hgp_all r (by omega)) v hv d hd (hcard_all r (by omega))
        exact hstep.trans (mul_le_mul_of_nonneg_left (hbefore_le r hrS) (medDriftRate_nonneg n r))
      exact (Finset.sum_le_sum hper).trans (hacc_n S (medLineRef n (t + 1) v d) (medLineRef_nonneg n (t + 1) v d))
    have hdev_S : errOf n * medLineRef n (t + 1) v d <
        obs S (expSt S).state - obs 0 (expSt 0).state := by
      rcases hS_exceed with hEq | ⟨_, hgt⟩
      · rw [hEq, hexpR, hexp0]
        change errOf n * medLineRef n (t + 1) v d <
          medLineObservable plan (t + 1) (t + 1) out.state v d -
            medLineObservable plan 0 (t + 1) initial v d
        have hsub_out : out.state.raw ⊆ plan.grid := by
          rw [hplan_grid, ← hgrid]
          exact reachable_raw_subset_grid (sc₀ n) (t + 1) 0 initial out.state (by simp [initial])
            (hexpR ▸ hreach_st (t + 1) le_rfl)
        rw [medLineObservable_terminal plan (t + 1) out.state v d hsub_out hcard_out,
          medLineObservable_initial plan (t + 1) v d, NibbleMedLineGamma.schedule_certifiedPlan_eq n]
        by_contra hle
        push Not at hle
        exact hfail (fun _ => hle)
      · have hdiff : medLineRef n (t + 1) v d < obs S (expSt S).state - obs 0 (expSt 0).state := by
          linarith [hgt, hobs0_le]
        have herr_le1 : errOf n ≤ 1 := by
          unfold errOf
          exact Real.rpow_le_one_of_one_le_of_nonpos hn1R (by norm_num [eta0])
        have hle1 : errOf n * medLineRef n (t + 1) v d ≤ medLineRef n (t + 1) v d :=
          mul_le_of_le_one_left (medLineRef_nonneg n (t + 1) v d) herr_le1
        exact lt_of_le_of_lt hle1 hdiff
    have hval_ge : boundary_g3 n ≤ |out.value| := by
      rw [hout_val]
      have hS_tel := htel_eq S le_rfl
      have hval_lo : (3 / 4) * errOf n * medLineRef n (t + 1) v d ≤ (expSt S).value := by
        linarith [hdev_S, hS_tel, hdrift_sum_le]
      have hbd_le : boundary_g3 n ≤ (3 / 4) * errOf n * medLineRef n (t + 1) v d := by
        unfold boundary_g3
        have h2 := medLineRef_ge_floor n (t + 1) v d
        have hmul : errOf n * g3Floor n ≤ errOf n * medLineRef n (t + 1) v d :=
          mul_le_mul_of_nonneg_left h2 (errOf_nonneg n)
        have hpow : (n : ℝ) ^ (-(2 : ℝ) / 5 * eta0) ≤ errOf n * g3Floor n := by
          unfold errOf g3Floor
          rw [← Real.rpow_add hn_pos]
          exact Real.rpow_le_rpow_of_exponent_le hn1R (by norm_num [eta0])
        have hnn : 0 ≤ errOf n * medLineRef n (t + 1) v d :=
          mul_nonneg (errOf_nonneg n) (medLineRef_nonneg n (t + 1) v d)
        have hcomb : (n : ℝ) ^ (-(2 : ℝ) / 5 * eta0) ≤ errOf n * medLineRef n (t + 1) v d :=
          hpow.trans hmul
        linarith
      exact (hbd_le.trans hval_lo).trans (le_abs_self _)
    -- Variation bound up to round `S`.
    have hvar_le : out.variation ≤ V_g3 n := by
      rw [hout_var]
      have hvar_sum : (expSt S).variation ≤
          ∑ r ∈ Finset.range S, M_g3 n * (varPerRoundConstG3 * (1 + Real.log (n : ℝ)) * plan.increment r) := by
        have htel_v : ∀ m ≤ S, (expSt m).variation ≤
            ∑ r ∈ Finset.range m, M_g3 n * (varPerRoundConstG3 * (1 + Real.log (n : ℝ)) * plan.increment r) := by
          intro m
          induction m with
          | zero => intro _; rw [hexp0]; simp [initialExposure]
          | succ m ih =>
            intro hmS
            have hm_lt : m < S := by omega
            have hex2_m : ∀ w ∈ lineVertices (plan.grid ∩ plan.rectangle (t + 1)) v d,
                IsOpenExceptLine v d ((expSt m).state.raw : Set Point) w →
                WeightedBernoulliChernoff.score (event2Weight (sc₀ n) m (expSt m).state w) (bits m) ≤
                  event2Thresh n m := by
              intro w hw ho
              by_contra hgt
              push Not at hgt
              apply hnot_ex2
              refine ⟨m, by omega, ?_, ?_, ?_, w, hw, ?_, ?_⟩
              · rw [← hreplay m (by omega)]; exact hgp_all m (by omega)
              · rw [← hreplay m (by omega)]; exact hP0_all m (by omega)
              · rw [← hreplay m (by omega)]; exact hcard_all m (by omega)
              · rw [← hreplay m (by omega)]; exact ho
              · rw [← hreplay m (by omega)]
                have hsc_eq : WeightedBernoulliChernoff.score (event2Weight (sc₀ n) m (expSt m).state w)
                      (fun u => decode out.state m u.val) =
                    WeightedBernoulliChernoff.score (event2Weight (sc₀ n) m (expSt m).state w) (bits m) := by
                  have hgen : ∀ q ≤ t + 1, (expSt q).state =
                      run (sc₀ n) (fun r' w' => liftBits (sc₀ n).grid (bits r') w') q := by
                    intro q
                    induction q with
                    | zero => intro _; rw [hexp0]; rfl
                    | succ q ihq =>
                      intro hq
                      rw [hnext q (by omega), roundExposurePath_state, ihq (by omega)]; rfl
                  have hout_run : out.state = run (sc₀ n) (fun r' w' => liftBits (sc₀ n).grid (bits r') w') (t + 1) := by
                    rw [← hexpR]; exact hgen (t + 1) le_rfl
                  unfold WeightedBernoulliChernoff.score
                  refine Finset.sum_congr rfl fun u _ => ?_
                  by_cases huC : u.val ∈ candidates (sc₀ n) m (expSt m).state
                  · have hbit : decode out.state m u.val = bits m u := by
                      apply Bool.eq_iff_iff.mpr
                      rw [hout_run, ← drawn_iff_decode (sc₀ n) (fun r' w' => liftBits (sc₀ n).grid (bits r') w') (by omega) u.val,
                        ← hgen m (by omega)]
                      simp [drawn, huC, liftBits_at]
                    dsimp only; rw [hbit]
                  · have hw0 : event2Weight (sc₀ n) m (expSt m).state w u = 0 := by
                      unfold event2Weight; simp [huC]
                    simp [hw0]
                rw [hsc_eq]
                exact hgt
            have hstep_v := hvar_n t ht v hv d hd k order hk_pos m (expSt m) (bits m)
              (hroundGood_lt m hm_lt) (hact_lt m hm_lt) hex2_m
            rw [← hnext m (by omega)] at hstep_v
            rw [Finset.sum_range_succ]
            linarith [ih (Nat.le_of_lt hm_lt), hstep_v]
        exact htel_v S le_rfl
      refine hvar_sum.trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hB0_le : ∑ r ∈ Finset.range S, plan.increment r ≤ B0 := by
        simpa only [plan, NibbleMedLineGamma.certifiedPlan_increment_eq] using
          certifiedSchedule_prefix_increment_le_B0 n S hn1
      have h1log2 : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
      have hM_nn : 0 ≤ M_g3 n := mul_nonneg CM_g3_pos.le (Real.rpow_nonneg hn_pos.le _)
      calc
        M_g3 n * (varPerRoundConstG3 * (1 + Real.log (n : ℝ)) * ∑ r ∈ Finset.range S, plan.increment r)
          ≤ M_g3 n * (varPerRoundConstG3 * (2 * Real.log (n : ℝ)) * B0) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left h1log2 varPerRoundConstG3_pos.le) hB0_le
                (Finset.sum_nonneg fun r _ => certified_increment_nonneg n r)
                (mul_nonneg varPerRoundConstG3_pos.le (by linarith))) hM_nn
        _ ≤ V_g3 n := by
            unfold V_g3 M_g3 CV_g3
            rw [pow_one]
            have hnn : 0 ≤ Real.log (n : ℝ) * (n : ℝ) ^ (-(19 : ℝ) / 5 * eta0) :=
              mul_nonneg (by linarith) (Real.rpow_nonneg hn_pos.le _)
            have hid : ∀ (CM VR B l p : ℝ),
                CM * p * (VR * (2 * l) * B) = (CM * VR * B * 2) * (l * p) :=
              fun _ _ _ _ _ => by ring
            have hid2 : ∀ (A l p : ℝ), (A + 1) * l * p = A * (l * p) + l * p :=
              fun _ _ _ => by ring
            rw [hid, hid2]
            linarith
    exact ⟨hval_ge, hvar_le⟩
  have hbase := stoppedFailureMass_le_of_active_gap (sc₀ n) order hk_pos act sc_fn
    (P n) (g3LineUpperCq n v d) (g3shortEx2 n t v d) hinc hshort t
    (M_g3 n) (V_g3 n) (boundary_g3 n) hM_pos hV_pos hb_pos
    (hgap_n t ht v hv d hd k order hk_pos) hpath
  exact hbase.trans (add_le_add htail_n (hex2_n t ht v hv d hd))

end NibbleG3AssemblyPath
