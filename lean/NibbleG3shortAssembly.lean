import NibbleG3shortBitExposure

/-! Part 3 (`Assembly`) of the unconditional `Comp.g3short` closure:
    combines Part 1 (`NibbleG3shortFreedman`) and Part 2 (`NibbleG3shortBitExposure`)
    via `NibbleFreedmanFirstFailure.stoppedFailureMass_le_of_active_gap` and
    `eventually_g4_tail_of_general_rates` to deliver `bG3short`,
    `g3short_componentMass_sum_le`, and `bG3short_tendsto_zero`. -/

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
open NibbleCertifiedActiveCountClosure NibbleG3shortClosure
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

open NibbleG3shortFreedman NibbleG3shortBitExposure

namespace NibbleG3shortAssembly

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule

section DefinitionsAndHelpers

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

/-- Single-line short-line `(G3short)` predicate. -/
def g3shortLine (n : ℕ) (v d : Point) (q : ℕ) (s : State) : Prop :=
  (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ s.raw).card ≤ 1 →
    let plan := certifiedPlan cutoff0 eta0 n
    |Bench.Tier1ODE.psi (clock (load plan v d q)) *
        hittingWeight (sc₀ n) q s (lineVertices plan.grid v d) -
      ((lineVertices (plan.grid ∩ plan.rectangle q) v d).card : ℝ) / plan.side| ≤
      g3ShortErrCoeff n q *
        max (((lineVertices (plan.grid ∩ plan.rectangle q) v d).card : ℝ) / plan.side)
          (g3Floor n)

/-- Single-line short-line `(G3short)` predicate conditioned on `Cq`. -/
def g3shortLineCq (n : ℕ) (v d : Point) (q : ℕ) (s : State) : Prop :=
  Cq n q s → g3shortLine n v d q s

/-- Reference scale `max (|L ∩ rect m| / n, g3Floor n)` for a short line. -/
noncomputable def g3shortRef (n m : ℕ) (v d : Point) : ℝ :=
  let plan := certifiedPlan cutoff0 eta0 n
  max (((lineVertices (plan.grid ∩ plan.rectangle m) v d).card : ℝ) / plan.side) (g3Floor n)

private theorem g3shortRef_ge_floor (n m : ℕ) (v d : Point) :
    g3Floor n ≤ g3shortRef n m v d :=
  le_max_right _ _

private theorem g3shortRef_nonneg (n m : ℕ) (v d : Point) :
    0 ≤ g3shortRef n m v d :=
  (g3Floor_nonneg n).trans (g3shortRef_ge_floor n m v d)

private theorem g3shortRef_le_two {n m : ℕ} (hn1 : 1 ≤ n) (hcut : cutoff0 ≤ n)
    (v d : Point) (hd : d ∈ shortDirections cutoff0) :
    g3shortRef n m v d ≤ 2 := by
  unfold g3shortRef
  apply max_le
  · rw [certifiedPlan_grid_eq, certifiedPlan_side_eq]
    exact lineVertices_rect_card_div_le_two hn1 hcut
      ((certifiedPlan cutoff0 eta0 n).rectangle m) v d hd
  · unfold g3Floor
    have hle1 : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num [eta0])
    linarith

private theorem certifiedVertexCap_pos : 0 < certifiedVertexCap := by
  unfold certifiedVertexCap
  exact mul_pos zero_lt_two (pow_pos (zero_lt_one.trans_le one_le_shortFactorCap) _)

private theorem certifiedHarmonicLower_pos : 0 < certifiedHarmonicLower := by
  unfold certifiedHarmonicLower
  exact inv_pos.mpr (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one UShort_nonneg) _)

private theorem psi_clock_ge_exp_neg_UShort {n r : ℕ} (hn : cutoff0 ≤ n) (x d : Point)
    (hd : d ∈ shortDirections cutoff0) :
    Real.exp (-UShort) ≤
      Bench.Tier1ODE.psi (clock (load (certifiedPlan cutoff0 eta0 n) x d r)) := by
  obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hd
  have hU : clock (load (certifiedPlan cutoff0 eta0 n) x d r) ≤ UShort :=
    certifiedPlan_clock_le_U (t := r) hn x d hsize hprim horient
  have hclock0 : 0 ≤ clock (load (certifiedPlan cutoff0 eta0 n) x d r) := clock_nonneg _
  calc
    Real.exp (-UShort) ≤ Real.exp (-(clock (load (certifiedPlan cutoff0 eta0 n) x d r))) :=
      Real.exp_le_exp.mpr (neg_le_neg hU)
    _ ≤ Bench.Tier1ODE.psi (clock (load (certifiedPlan cutoff0 eta0 n) x d r)) := by
      unfold Bench.Tier1ODE.psi
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show 1 ≤ 1 + clock (load (certifiedPlan cutoff0 eta0 n) x d r) from
          le_add_of_nonneg_right hclock0)
        (Real.exp_nonneg _)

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

/-- Refined one-bit flip bound for `shortLineObservable` recording `u ≠ w` in the
    existing-drawn and same-round-drawn disjuncts (since `IsOpenExceptLine v d s0.raw w`
    already implies `w ∉ s0.raw`). -/
private theorem shortLineObservable_flip_le_ne {n r m : ℕ} (hcut : cutoff0 ≤ n) (hrm : r < m)
    (st : State) (v d : Point) (hd : d ∈ shortDirections cutoff0)
    (hlong_p : ∀ w, 0 < st.longSurvival w)
    (y : (sc₀ n).grid → Bool) (z : (sc₀ n).grid) :
    let plan := certifiedPlan cutoff0 eta0 n
    let s0 := transition (sc₀ n) r st (Function.update y z false)
    let s1 := transition (sc₀ n) r st (Function.update y z true)
    |shortLineObservable plan (r + 1) m s1 v d -
      shortLineObservable plan (r + 1) m s0 v d| ≤
      if z.val ∈ candidates (sc₀ n) r st then
        ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
          if IsOpenExceptLine v d (st.raw : Set Point) w then
            (certifiedVertexCap / ((plan.side : ℝ) * compensator (sc₀ n) (r + 1) s0 w)) *
              (if w = z.val then (1 : ℝ)
               else if detFromLine v d z.val ≠ 0 ∧
                  ((∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0) ∨
                   (∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0) ∨
                   (∃ u : (sc₀ n).grid, y u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
                      u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0))
               then 1 else 0)
          else 0
      else 0 := by
  intro plan s0 s1
  have hlong_eq : ∀ w, (transition (sc₀ n) r st (Function.update y z true)).longSurvival w =
      (transition (sc₀ n) r st (Function.update y z false)).longSurvival w := fun _ => rfl
  by_cases hzC : z.val ∈ candidates (sc₀ n) r st
  · rw [ite_eq_left hzC]
    have hcomp_eq : ∀ w, compensator (sc₀ n) (r + 1) s1 w = compensator (sc₀ n) (r + 1) s0 w := by
      intro w; unfold compensator; exact congrArg _ (hlong_eq w)
    have hs1_raw : s1.raw = insert z.val s0.raw := by
      ext u
      simp only [s1, s0, transition, advance, Finset.mem_union, Finset.mem_insert, drawn,
        Finset.mem_filter]
      by_cases huz : u = z.val
      · subst huz
        have hlift1 : liftBits (sc₀ n).grid (Function.update y z true) z.val = true := by
          rw [liftBits, dif_pos z.property, Function.update_self]
        simp [hzC, hlift1]
      · constructor
        · rintro (h | ⟨huC, huB⟩)
          · exact Or.inr (Or.inl h)
          · right; right; refine ⟨huC, ?_⟩
            have huG : u ∈ (sc₀ n).grid := ((mem_candidates_iff _ _ _ _).mp huC).1
            rw [liftBits, dif_pos huG] at huB ⊢
            have hne : (⟨u, huG⟩ : (sc₀ n).grid) ≠ z := fun h => huz (congrArg Subtype.val h)
            rwa [Function.update_of_ne hne] at huB ⊢
        · rintro (h | h | ⟨huC, huB⟩)
          · exact absurd h huz
          · exact Or.inl h
          · right; refine ⟨huC, ?_⟩
            have huG : u ∈ (sc₀ n).grid := ((mem_candidates_iff _ _ _ _).mp huC).1
            rw [liftBits, dif_pos huG] at huB ⊢
            have hne : (⟨u, huG⟩ : (sc₀ n).grid) ≠ z := fun h => huz (congrArg Subtype.val h)
            rwa [Function.update_of_ne hne] at huB ⊢
    have hst_sub_s0 : st.raw ⊆ s0.raw := fun _ hu => Finset.mem_union_left _ hu
    have hs0_sub_s1 : s0.raw ⊆ s1.raw := by rw [hs1_raw]; exact Finset.subset_insert _ _
    have hpsi_le1 : Bench.Tier1ODE.psi (clock (load plan v d (r + 1))) ≤ 1 :=
      psi_le_one (clock_nonneg _)
    have hpsi_nn : 0 ≤ Bench.Tier1ODE.psi (clock (load plan v d (r + 1))) :=
      (psi_pos (clock_nonneg _)).le
    have hside_nn : (0 : ℝ) ≤ plan.side := Nat.cast_nonneg _
    have hsc : schedule plan = sc₀ n := NibbleMedLineGamma.schedule_certifiedPlan_eq n
    have hcomp_nn : ∀ w, 0 ≤ compensator (sc₀ n) (r + 1) s0 w := fun w => by
      unfold compensator
      rw [← hsc, schedule_shortSurvival_eq]
      exact mul_nonneg (shortWeight_pos plan (r + 1) w).le
        (transition_longSurvival_nonneg (sc₀ n) r st (fun u => (hlong_p u).le) _ w)
    unfold shortLineObservable
    rw [hsc, ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hpsi_nn hside_nn),
      ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (div_nonneg hpsi_nn hside_nn)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    have hvw : detFromLine v d w = 0 := (Finset.mem_filter.mp hw).2
    by_cases ho_st : IsOpenExceptLine v d (st.raw : Set Point) w
    · rw [ite_eq_left ho_st]
      by_cases ho0 : IsOpenExceptLine v d (s0.raw : Set Point) w
      · have hterm_bound :
            |((if IsOpenExceptLine v d (s1.raw : Set Point) w then
                vertexHarmonicExcept plan s1.raw (r + 1) m w d / compensator (sc₀ n) (r + 1) s1 w
              else 0) -
              (if IsOpenExceptLine v d (s0.raw : Set Point) w then
                vertexHarmonicExcept plan s0.raw (r + 1) m w d / compensator (sc₀ n) (r + 1) s0 w
              else 0))| ≤
              certifiedVertexCap / compensator (sc₀ n) (r + 1) s0 w := by
          rw [hcomp_eq w]
          have hlt0 : ∀ d' ∈ (shortDirections cutoff0).erase d, (lineSupport s0.raw w d').card < 2 :=
            fun d' hd' => lineSupport_card_lt_two_of_isOpenExceptLine plan s0.raw
              (by rwa [certifiedPlan_cutoff]) ho0 hvw (by rwa [certifiedPlan_cutoff])
          have hb0 := certified_vertexHarmonicExcept_bounds hcut hrm s0 w d hlt0
          have h0_nn : 0 ≤ vertexHarmonicExcept plan s0.raw (r + 1) m w d :=
            certifiedHarmonicLower_pos.le.trans hb0.1
          by_cases ho1 : IsOpenExceptLine v d (s1.raw : Set Point) w
          · have hlt1 : ∀ d' ∈ (shortDirections cutoff0).erase d, (lineSupport s1.raw w d').card < 2 :=
              fun d' hd' => lineSupport_card_lt_two_of_isOpenExceptLine plan s1.raw
                (by rwa [certifiedPlan_cutoff]) ho1 hvw (by rwa [certifiedPlan_cutoff])
            have hb1 := certified_vertexHarmonicExcept_bounds hcut hrm s1 w d hlt1
            have h1_nn : 0 ≤ vertexHarmonicExcept plan s1.raw (r + 1) m w d :=
              certifiedHarmonicLower_pos.le.trans hb1.1
            rw [ite_eq_left ho1, ite_eq_left ho0, ← sub_div, abs_div,
              abs_of_nonneg (hcomp_nn w)]
            refine div_le_div_of_nonneg_right ?_ (hcomp_nn w)
            rw [abs_le]
            exact ⟨by linarith [hb0.2, h1_nn], by linarith [hb1.2, h0_nn]⟩
          · rw [ite_eq_right ho1, ite_eq_left ho0, zero_sub, abs_neg,
              abs_of_nonneg (div_nonneg h0_nn (hcomp_nn w))]
            exact div_le_div_of_nonneg_right hb0.2 (hcomp_nn w)
        by_cases hwz : w = z.val
        · rw [ite_eq_left hwz, mul_one]
          have hid : ∀ (C s c : ℝ), 1 / s * (C / c) = C / (s * c) := fun _ _ _ => by ring
          exact (mul_le_mul (div_le_div_of_nonneg_right hpsi_le1 hside_nn) hterm_bound
            (abs_nonneg _) (div_nonneg zero_le_one hside_nn)).trans_eq (hid _ _ _)
        · rw [ite_eq_right hwz]
          by_cases hcond : detFromLine v d z.val ≠ 0 ∧
              ((∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0) ∨
               (∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0) ∨
               (∃ u : (sc₀ n).grid, y u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0))
          · rw [ite_eq_left hcond, mul_one]
            have hid : ∀ (C s c : ℝ), 1 / s * (C / c) = C / (s * c) := fun _ _ _ => by ring
            exact (mul_le_mul (div_le_div_of_nonneg_right hpsi_le1 hside_nn) hterm_bound
              (abs_nonneg _) (div_nonneg zero_le_one hside_nn)).trans_eq (hid _ _ _)
          · rw [ite_eq_right hcond, mul_zero]
            have ho1 : IsOpenExceptLine v d (s1.raw : Set Point) w := by
              refine ⟨?_, ?_⟩
              · rw [Finset.mem_coe, hs1_raw, Finset.mem_insert]
                rintro (h | h)
                · exact hwz h
                · exact ho0.1 h
              · intro a ha b hb hab hoff hdet
                rw [Finset.mem_coe, hs1_raw, Finset.mem_insert] at ha hb
                have hno_hit : detFromLine v d z.val = 0 ∨
                    (∀ u ∈ s0.raw, u ≠ z.val → det w z.val u ≠ 0) := by
                  by_cases hz_on : detFromLine v d z.val = 0
                  · exact Or.inl hz_on
                  · right
                    intro u hu huz hdet_u
                    have huw : u ≠ w := fun h => ho0.1 (h ▸ hu)
                    apply hcond
                    refine ⟨hz_on, Or.inr ?_⟩
                    simp only [s0, transition, advance, Finset.mem_union, drawn,
                      Finset.mem_filter] at hu
                    rcases hu with hu_st | ⟨huC, huB⟩
                    · exact Or.inl ⟨u, hu_st, huw, huz, hdet_u⟩
                    · right
                      have huG : u ∈ (sc₀ n).grid := ((mem_candidates_iff _ _ _ _).mp huC).1
                      rw [liftBits, dif_pos huG] at huB
                      have hne : (⟨u, huG⟩ : (sc₀ n).grid) ≠ z :=
                        fun h => huz (congrArg Subtype.val h)
                      rw [Function.update_of_ne hne] at huB
                      exact ⟨⟨u, huG⟩, huB, huC, huw, hne, hdet_u⟩
                rcases ha with rfl | ha0 <;> rcases hb with rfl | hb0
                · exact absurd rfl hab
                · rcases hno_hit with hz_on | hno
                  · have hd_ne : d ≠ (0, 0) := (shortDirection_data hd).2.2.2
                    have hwz_d : detFromLine w d z.val = 0 := by
                      unfold detFromLine at hvw hz_on ⊢; linarith
                    have hb_w := (det_eq_zero_iff_detFromLine_eq_zero hd_ne (Ne.symm hwz) hwz_d b).mp hdet
                    have hb_v : detFromLine v d b = 0 := by
                      unfold detFromLine at hvw hb_w ⊢; linarith
                    rcases hoff with h | h
                    · exact h hz_on
                    · exact h hb_v
                  · exact absurd hdet (hno b hb0 hab.symm)
                · rcases hno_hit with hz_on | hno
                  · have hd_ne : d ≠ (0, 0) := (shortDirection_data hd).2.2.2
                    have hwz_d : detFromLine w d z.val = 0 := by
                      unfold detFromLine at hvw hz_on ⊢; linarith
                    have hdet' : det w z.val a = 0 := by unfold det at hdet ⊢; linarith
                    have ha_w := (det_eq_zero_iff_detFromLine_eq_zero hd_ne (Ne.symm hwz) hwz_d a).mp hdet'
                    have ha_v : detFromLine v d a = 0 := by
                      unfold detFromLine at hvw ha_w ⊢; linarith
                    rcases hoff with h | h
                    · exact h ha_v
                    · exact h hz_on
                  · exact absurd (show det w z.val a = 0 by unfold det at hdet ⊢; linarith) (hno a ha0 hab)
                · exact ho0.2 a ha0 b hb0 hab hoff hdet
            have hvh_eq : vertexHarmonicExcept plan s1.raw (r + 1) m w d =
                vertexHarmonicExcept plan s0.raw (r + 1) m w d := by
              unfold vertexHarmonicExcept
              rw [certifiedPlan_cutoff n]
              refine Finset.prod_congr rfl fun d' hd' => ?_
              have hls_eq : lineSupport s1.raw w d' = lineSupport s0.raw w d' := by
                ext u
                simp only [lineSupport, lineVertices, Finset.mem_filter, Finset.mem_erase, hs1_raw,
                  Finset.mem_insert]
                constructor
                · rintro ⟨⟨huw, hu1⟩, hud'⟩
                  rcases hu1 with hu_eq | hu0
                  · rw [hu_eq] at huw hud'
                    exfalso
                    by_cases hz_on : detFromLine v d z.val = 0
                    · have hwz_d : detFromLine w d z.val = 0 := by
                        unfold detFromLine at hvw hz_on ⊢; linarith
                      have heq_d := eq_of_mem_shortDirections_detFromLine hd
                        (Finset.mem_of_mem_erase hd') huw hwz_d hud'
                      exact (Finset.mem_erase.mp hd').1 heq_d.symm
                    · exact hcond ⟨hz_on, Or.inl ⟨d', hd', hud'⟩⟩
                  · exact ⟨⟨huw, hu0⟩, hud'⟩
                · rintro ⟨⟨huw, hu0⟩, hud'⟩
                  exact ⟨⟨huw, Or.inr hu0⟩, hud'⟩
              rw [hls_eq]
            rw [ite_eq_left ho1, ite_eq_left ho0, hvh_eq, hcomp_eq w, sub_self, abs_zero, mul_zero]
      · have ho1 : ¬ IsOpenExceptLine v d (s1.raw : Set Point) w := fun h1 =>
          ho0 ⟨fun h => h1.1 (hs0_sub_s1 h), fun a ha b hb hab hoff hdet =>
            h1.2 a (hs0_sub_s1 ha) b (hs0_sub_s1 hb) hab hoff hdet⟩
        rw [ite_eq_right ho1, ite_eq_right ho0, sub_self, abs_zero, mul_zero]
        exact mul_nonneg (div_nonneg certifiedVertexCap_pos.le (mul_nonneg hside_nn (hcomp_nn w)))
          (by split_ifs <;> norm_num)
    · rw [ite_eq_right ho_st]
      have ho0 : ¬ IsOpenExceptLine v d (s0.raw : Set Point) w := fun h0 =>
        ho_st ⟨fun h => h0.1 (hst_sub_s0 h), fun a ha b hb hab hoff hdet =>
          h0.2 a (hst_sub_s0 ha) b (hst_sub_s0 hb) hab hoff hdet⟩
      have ho1 : ¬ IsOpenExceptLine v d (s1.raw : Set Point) w := fun h1 =>
        ho_st ⟨fun h => h1.1 (hs0_sub_s1 (hst_sub_s0 h)), fun a ha b hb hab hoff hdet =>
          h1.2 a (hs0_sub_s1 (hst_sub_s0 ha)) b (hs0_sub_s1 (hst_sub_s0 hb)) hab hoff hdet⟩
      rw [ite_eq_right ho1, ite_eq_right ho0, sub_self, abs_zero, mul_zero]
  · rw [ite_eq_right hzC]
    have hdrawn : drawn (sc₀ n) r st (liftBits (sc₀ n).grid (Function.update y z true)) =
        drawn (sc₀ n) r st (liftBits (sc₀ n).grid (Function.update y z false)) := by
      ext u
      simp only [drawn, Finset.mem_filter]
      constructor
      · rintro ⟨huC, huB⟩
        refine ⟨huC, ?_⟩
        have huz : u ≠ z.val := fun h => hzC (h ▸ huC)
        have huG : u ∈ (sc₀ n).grid := ((mem_candidates_iff _ _ _ _).mp huC).1
        rw [liftBits, dif_pos huG] at huB ⊢
        have hne : (⟨u, huG⟩ : (sc₀ n).grid) ≠ z := fun h => huz (congrArg Subtype.val h)
        rw [Function.update_of_ne hne] at huB ⊢
        exact huB
      · rintro ⟨huC, huB⟩
        refine ⟨huC, ?_⟩
        have huz : u ≠ z.val := fun h => hzC (h ▸ huC)
        have huG : u ∈ (sc₀ n).grid := ((mem_candidates_iff _ _ _ _).mp huC).1
        rw [liftBits, dif_pos huG] at huB ⊢
        have hne : (⟨u, huG⟩ : (sc₀ n).grid) ≠ z := fun h => huz (congrArg Subtype.val h)
        rw [Function.update_of_ne hne] at huB ⊢
        exact huB
    have htr : s1 = s0 := by
      dsimp only [s1, s0, transition, advance]
      rw [hdrawn]
    rw [htr, sub_self, abs_zero]

end DefinitionsAndHelpers

section ActiveMartingaleAndBounds

/-- Round-start goodness condition for the bit-exposure martingale of `(t, v, d)`. -/
def g3shortRoundGood (n t : ℕ) (v d : Point) (r : ℕ) (st : State) : Prop :=
  r ≤ t ∧
  Reachable (sc₀ n) r 0 initial st ∧
  GoodPrefix (sc₀ n) (P n) r st ∧
  ((r = 0 ∧ st = initial) ∨ P n r st) ∧
  (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ st.raw).card ≤ 1 ∧
  ∀ q ≤ r, shortLineObservable (certifiedPlan cutoff0 eta0 n) q (t + 1)
    (run (sc₀ n) (decode st) q) v d ≤ 2 * g3shortRef n (t + 1) v d

/-- Score function for the bit-exposure martingale of `(t, v, d)`. -/
noncomputable def g3shortScore (n t : ℕ) (v d : Point) (r : ℕ) (st : State)
    (y : (sc₀ n).grid → Bool) : ℝ :=
  shortLineObservable (certifiedPlan cutoff0 eta0 n) (r + 1) (t + 1)
    (transition (sc₀ n) r st y) v d

/-- Predictable active indicator for the bit-exposure martingale of `(t, v, d)`. -/
noncomputable def g3shortActive (n t : ℕ) (v d : Point) {k : ℕ}
    (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k)
    (step : ℕ) (st : ExposureState (sc₀ n)) : Bool :=
  let r := step / k
  let z := coordinate order hk step
  decide (g3shortRoundGood n t v d r st.state ∧
    (detFromLine v d z.val ≠ 0 →
      (((revealed order step).filter fun u =>
        st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
          u.val ∈ hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d)).card : ℝ) ≤
        (n : ℝ) ^ (eta0 / 10)))

/-- One-bit Doob gap bound decomposed as a sum over `w ∈ L`. -/
private theorem g3short_gap_le_sum :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ v ∈ RawNibbleTarget.grid n,
      ∀ d ∈ shortDirections cutoff0,
      ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k),
      ∀ r (st : ExposureState (sc₀ n)) j, j < k → g3shortRoundGood n t v d r st.state →
        let plan := certifiedPlan cutoff0 eta0 n
        let z := coordinate order hk (k * r + j)
        let rev := revealed order (k * r + j)
        let p := roundProbs (sc₀ n) r st.state
        |BernoulliDoobExposure.gap p rev st.bits z (g3shortScore n t v d r st.state)| ≤
          if z.val ∈ candidates (sc₀ n) r st.state then
            ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle (t + 1)) v d,
              if IsOpenExceptLine v d (st.state.raw : Set Point) w then
                (certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))) *
                  ((if w = z.val then (1 : ℝ) else 0) +
                   (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                      ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
                    then 1 else 0) +
                   (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                      ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
                    then 1 else 0) +
                   (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                      ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                        u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                    then 1 else 0) +
                   (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
                      ∑ u : (sc₀ n).grid,
                        if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                           u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                        then p u else 0
                    else 0))
              else 0
          else 0 := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active] with n hn3 hcut hsetup hlong_pos hlongR
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hcut_n : cutoff0 ≤ n := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hgrid := sc₀_grid_eq n
  intro t ht v hv d hd k order hk r st j hjk hgood
  obtain ⟨hrt, hreach, hgp, hP0, hcard, _⟩ := hgood
  have hrR : r < R₀ n := lt_of_le_of_lt hrt ht
  have hrm : r < t + 1 := Nat.lt_succ_of_le hrt
  have hlong_p : ∀ w, 0 < st.state.longSurvival w := hlong_pos r st.state hreach hgp
  have hs_sub : st.state.raw ⊆ (certifiedPlan cutoff0 eta0 n).grid := by
    rw [hplan_grid, ← hgrid]
    exact reachable_raw_subset_grid (sc₀ n) r 0 initial st.state (by simp [initial]) hreach
  intro plan z rev p
  have hp0 : ∀ u, 0 ≤ p u :=
    roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) (fun u => (hlong_p u).le)
  have hp1 : ∀ u, p u ≤ 1 := roundProbs_le_one (sc₀ n) r st.state
  have hfresh : z ∉ rev := coordinate_fresh order hk (k * r + j)
  rw [BernoulliDoobExposure.gap_eq_expected_difference p rev st.bits hfresh]
  have habs : |BernoulliDoobExposure.expectation p rev st.bits
        (fun x => g3shortScore n t v d r st.state (Function.update x z true) -
          g3shortScore n t v d r st.state (Function.update x z false))| ≤
      BernoulliDoobExposure.expectation p rev st.bits
        (fun x => |g3shortScore n t v d r st.state (Function.update x z true) -
          g3shortScore n t v d r st.state (Function.update x z false)|) := by
    unfold BernoulliDoobExposure.expectation
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [abs_mul, abs_of_nonneg (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)]
  refine habs.trans ?_
  by_cases hzC : z.val ∈ candidates (sc₀ n) r st.state
  · rw [ite_eq_left hzC]
    let L := lineVertices (plan.grid ∩ plan.rectangle (t + 1)) v d
    have hpt : ∀ x : (sc₀ n).grid → Bool,
        PrefixBernoulli.kernel p rev st.bits x ≠ 0 →
        |g3shortScore n t v d r st.state (Function.update x z true) -
          g3shortScore n t v d r st.state (Function.update x z false)| ≤
        ∑ w ∈ L, if IsOpenExceptLine v d (st.state.raw : Set Point) w then
          (certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))) *
            ((if w = z.val then (1 : ℝ) else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
              then 1 else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
              then 1 else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then 1 else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
                ∑ u : (sc₀ n).grid,
                  if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                     u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                  then (if x u = true then (1 : ℝ) else 0) else 0
              else 0))
        else 0 := by
      intro x hkx
      have hagree : ∀ u ∈ rev, x u = st.bits u := by
        intro u hu
        by_contra hne
        apply hkx
        unfold PrefixBernoulli.kernel
        refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
        simp [PrefixBernoulli.coordinate, hu, hne]
      have hfl := shortLineObservable_flip_le_ne hcut_n hrm st.state v d hd hlong_p x z
      dsimp only at hfl
      rw [ite_eq_left hzC] at hfl
      refine hfl.trans (Finset.sum_le_sum fun w hw => ?_)
      by_cases ho : IsOpenExceptLine v d (st.state.raw : Set Point) w
      · rw [ite_eq_left ho, ite_eq_left ho]
        have hw_act : w ∈ activeVertices n r := by
          have hw_rect : w ∈ plan.rectangle (t + 1) := (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
          have hm_sub : plan.rectangle (t + 1) ⊆ activeVertices n (t + 1) := by
            rw [certifiedPlan_rectangle_eq]; exact rectangle_subset_activeVertices n (t + 1)
          exact activeVertices_anti (Nat.le_of_lt hrm) (hm_sub hw_rect)
        have hwL : w ∈ lineVertices plan.grid v d := by
          simp only [L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hw ⊢
          exact ⟨hw.1.1, hw.2⟩
        have hwOpen : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w :=
          (isOpen_iff_isOpenExceptLine hs_sub hcard hwL).mpr ho
        have hRw : 1 / 2 ≤ longRatio plan r st.state w :=
          hlongR r hrR st.state hreach hP0 w hw_act hwOpen
        have hcomp_step := compensator_step_ge_ratio hcut_n st.state (Function.update x z false) w
          (hlong_p w).le hRw
        have hcomp_pos : 0 < compensator (sc₀ n) r st.state w := by
          have hss : (sc₀ n).shortSurvival r w = shortWeight plan r w := by
            rw [show sc₀ n = schedule plan from (NibbleMedLineGamma.schedule_certifiedPlan_eq n).symm,
              schedule_shortSurvival_eq]
          unfold compensator; rw [hss]
          exact mul_pos (shortWeight_pos plan r w) (hlong_p w)
        have hside_pos : (0 : ℝ) < plan.side := by rw [hplan_side]; exact_mod_cast hn1
        have hpref_le : certifiedVertexCap / ((plan.side : ℝ) *
              compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update x z false)) w) ≤
            certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w)) := by
          refine div_le_div_of_nonneg_left certifiedVertexCap_pos.le
            (mul_pos compStepRatio_pos (mul_pos hside_pos hcomp_pos)) ?_
          have hid : compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w) =
              (plan.side : ℝ) * (compStepRatio * compensator (sc₀ n) r st.state w) := by ring
          rw [hid]
          exact mul_le_mul_of_nonneg_left hcomp_step hside_pos.le
        have hsum_ge :
            (if w = z.val then (1 : ℝ)
             else if detFromLine v d z.val ≠ 0 ∧
                ((∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0) ∨
                 (∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0) ∨
                 (∃ u : (sc₀ n).grid, x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0))
             then 1 else 0) ≤
            (if w = z.val then (1 : ℝ) else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
              then 1 else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
              then 1 else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then 1 else 0) +
             (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
                ∑ u : (sc₀ n).grid,
                  if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                     u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                  then (if x u = true then (1 : ℝ) else 0) else 0
              else 0) := by
          have h5_nn : 0 ≤ (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
                ∑ u : (sc₀ n).grid,
                  if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                     u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                  then (if x u = true then (1 : ℝ) else 0) else 0
              else 0) := by
            split_ifs
            · exact Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num
            · exact le_rfl
          by_cases hwz : w = z.val
          · rw [ite_eq_left hwz, ite_eq_left hwz]
            have h20 : (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
              then (1 : ℝ) else 0) = 0 := by simp [hwz]
            have h30 : (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
              then (1 : ℝ) else 0) = 0 := by simp [hwz]
            have h40 : (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then (1 : ℝ) else 0) = 0 := by simp [hwz]
            linarith
          · rw [ite_eq_right hwz, ite_eq_right hwz, zero_add]
            by_cases hcond : detFromLine v d z.val ≠ 0 ∧
              ((∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0) ∨
               (∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0) ∨
               (∃ u : (sc₀ n).grid, x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                 u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0))
            · rw [ite_eq_left hcond]
              obtain ⟨hz_off, hcases⟩ := hcond
              have hnn2 : (0 : ℝ) ≤ if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
                then 1 else 0 := by split_ifs <;> norm_num
              have hnn3 : (0 : ℝ) ≤ if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
                then 1 else 0 := by split_ifs <;> norm_num
              have hnn4 : (0 : ℝ) ≤ if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then 1 else 0 := by split_ifs <;> norm_num
              rcases hcases with hc2 | hc3 | ⟨u, hxu, huC, huw, huz, hdet⟩
              · rw [if_pos ⟨hwz, hz_off, hc2⟩]; linarith
              · have hc3' : w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                    ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 := ⟨hwz, hz_off, hc3⟩
                rw [ite_eq_left hc3']; linarith
              · by_cases hurev : u ∈ rev
                · have hbu : st.bits u = true := by rw [← hagree u hurev]; exact hxu
                  have hc4 : w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                      ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                        u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 :=
                    ⟨hwz, hz_off, u, hurev, hbu, huC, huw, huz, hdet⟩
                  rw [if_pos hc4]
                  linarith
                · have hge1 : (1 : ℝ) ≤ ∑ u' : (sc₀ n).grid,
                      if u' ∉ rev ∧ u'.val ∈ candidates (sc₀ n) r st.state ∧
                         u'.val ≠ w ∧ u' ≠ z ∧ det w z.val u'.val = 0
                      then (if x u' = true then (1 : ℝ) else 0) else 0 := by
                    calc
                      (1 : ℝ) = if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                          u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                        then (if x u = true then (1 : ℝ) else 0) else 0 := by
                          simp [hurev, huC, huw, huz, hdet, hxu]
                      _ ≤ _ := Finset.single_le_sum
                          (f := fun u' : (sc₀ n).grid =>
                            if u' ∉ rev ∧ u'.val ∈ candidates (sc₀ n) r st.state ∧
                               u'.val ≠ w ∧ u' ≠ z ∧ det w z.val u'.val = 0
                            then (if x u' = true then (1 : ℝ) else 0) else 0)
                          (fun u' _ => by split_ifs <;> norm_num)
                          (Finset.mem_univ u)
                  have hc5 : w ≠ z.val ∧ detFromLine v d z.val ≠ 0 := ⟨hwz, hz_off⟩
                  rw [if_pos hc5]
                  linarith
            · rw [ite_eq_right hcond]
              have hnn2 : (0 : ℝ) ≤ if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
                then 1 else 0 := by split_ifs <;> norm_num
              have hnn3 : (0 : ℝ) ≤ if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
                then 1 else 0 := by split_ifs <;> norm_num
              have hnn4 : (0 : ℝ) ≤ if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then 1 else 0 := by split_ifs <;> norm_num
              linarith
        exact mul_le_mul hpref_le hsum_ge (by split_ifs <;> norm_num)
          (div_nonneg certifiedVertexCap_pos.le
            (mul_nonneg compStepRatio_pos.le (mul_nonneg hside_pos.le hcomp_pos.le)))
      · rw [ite_eq_right ho, ite_eq_right ho]
    have hstep1 : BernoulliDoobExposure.expectation p rev st.bits
          (fun x => |g3shortScore n t v d r st.state (Function.update x z true) -
            g3shortScore n t v d r st.state (Function.update x z false)|) ≤
        BernoulliDoobExposure.expectation p rev st.bits (fun x =>
          ∑ w ∈ L, if IsOpenExceptLine v d (st.state.raw : Set Point) w then
            (certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))) *
              ((if w = z.val then (1 : ℝ) else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
                then 1 else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
                then 1 else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then 1 else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
                  ∑ u : (sc₀ n).grid,
                    if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                       u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                    then (if x u = true then (1 : ℝ) else 0) else 0
                else 0))
          else 0) := by
      unfold BernoulliDoobExposure.expectation
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hkx : PrefixBernoulli.kernel p rev st.bits x = 0
      · simp [hkx]
      · exact mul_le_mul_of_nonneg_left (hpt x hkx) (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)
    refine hstep1.trans_eq ?_
    unfold BernoulliDoobExposure.expectation
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases ho : IsOpenExceptLine v d (st.state.raw : Set Point) w
    · simp only [ite_eq_left ho]
      set pref := certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))
      set c14 : ℝ := (if w = z.val then (1 : ℝ) else 0) +
        (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
           ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
         then 1 else 0) +
        (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
           ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
         then 1 else 0) +
        (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
           ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
             u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
         then 1 else 0)
      have hker1 : (∑ x : (sc₀ n).grid → Bool, PrefixBernoulli.kernel p rev st.bits x) = 1 :=
        PrefixBernoulli.kernel_sum p rev st.bits
      by_cases hwz : w ≠ z.val ∧ detFromLine v d z.val ≠ 0
      · simp only [ite_eq_left hwz, mul_add]
        rw [Finset.sum_add_distrib]
        have hconst : (∑ x : (sc₀ n).grid → Bool,
            PrefixBernoulli.kernel p rev st.bits x * (pref * c14)) = pref * c14 := by
          rw [← Finset.sum_mul, hker1, one_mul]
        rw [hconst]
        congr 1
        simp_rw [← mul_assoc, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
        · simp only [ite_eq_left hu]
          have hbit_exp : (∑ x : (sc₀ n).grid → Bool,
              PrefixBernoulli.kernel p rev st.bits x * (if x u = true then (1 : ℝ) else 0)) = p u := by
            have h := BernoulliDoobExposure.expectation_split p rev st.bits hu.1
              (fun x => if x u = true then (1 : ℝ) else 0)
            unfold BernoulliDoobExposure.onBit at h
            unfold BernoulliDoobExposure.expectation at h
            dsimp only at h
            have ht_eq : (∑ x : (sc₀ n).grid → Bool,
                PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u true) x *
                  (if x u = true then (1 : ℝ) else 0)) = 1 := by
              calc
                (∑ x : (sc₀ n).grid → Bool,
                    PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u true) x *
                      (if x u = true then (1 : ℝ) else 0))
                  = ∑ x : (sc₀ n).grid → Bool,
                      PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u true) x := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    by_cases hxu : x u = true
                    · simp [hxu]
                    · have hk0 : PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u true) x = 0 := by
                        unfold PrefixBernoulli.kernel
                        refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
                        simp [PrefixBernoulli.coordinate, hxu]
                      simp [hk0]
                _ = 1 := PrefixBernoulli.kernel_sum p (insert u rev) (Function.update st.bits u true)
            have hf_eq : (∑ x : (sc₀ n).grid → Bool,
                PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u false) x *
                  (if x u = true then (1 : ℝ) else 0)) = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              by_cases hxu : x u = true
              · have hk0 : PrefixBernoulli.kernel p (insert u rev) (Function.update st.bits u false) x = 0 := by
                  unfold PrefixBernoulli.kernel
                  refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
                  simp [PrefixBernoulli.coordinate, hxu]
                simp [hk0]
              · simp [hxu]
            rw [ht_eq, hf_eq] at h
            linarith
          have hrew : (∑ x : (sc₀ n).grid → Bool,
              PrefixBernoulli.kernel p rev st.bits x * pref * (if x u = true then (1 : ℝ) else 0)) =
              pref * (∑ x : (sc₀ n).grid → Bool,
                PrefixBernoulli.kernel p rev st.bits x * (if x u = true then (1 : ℝ) else 0)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          rw [hrew, hbit_exp]
        · simp only [ite_eq_right hu, mul_zero, Finset.sum_const_zero]
      · simp only [ite_eq_right hwz, add_zero]
        rw [← Finset.sum_mul, hker1, one_mul]
    · simp only [ite_eq_right ho, mul_zero, Finset.sum_const_zero]
  · rw [ite_eq_right hzC]
    have hzero : ∀ x : (sc₀ n).grid → Bool,
        |g3shortScore n t v d r st.state (Function.update x z true) -
          g3shortScore n t v d r st.state (Function.update x z false)| = 0 := by
      intro x
      have hfl := shortLineObservable_flip_le_ne hcut_n hrm st.state v d hd hlong_p x z
      dsimp only at hfl
      rw [ite_eq_right hzC] at hfl
      exact le_antisymm hfl (abs_nonneg _)
    unfold BernoulliDoobExposure.expectation
    simp [hzero]

/-- Constant for the uniform active one-bit jump bound `M n = CM_g3s * n^(-19/5 * eta0)`. -/
noncomputable def CM_g3s : ℝ :=
  (4 + ((shortDirections cutoff0).card : ℝ)) * certifiedVertexCap / compStepRatio

private theorem CM_g3s_pos : 0 < CM_g3s := by
  unfold CM_g3s
  exact div_pos (mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) (shortDirections cutoff0).card])
    certifiedVertexCap_pos) compStepRatio_pos

/-- Uniform one-bit jump bound `M_g3s n = CM_g3s * n^(-19/5 * eta0)`. -/
noncomputable def M_g3s (n : ℕ) : ℝ :=
  CM_g3s * (n : ℝ) ^ (-(19 : ℝ) / 5 * eta0)

/-- Active-step gap bound: whenever `g3shortActive ... (k * r + j) st = true`,
    `|gap| ≤ M_g3s n`. -/
private theorem g3short_active_gap_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ v ∈ RawNibbleTarget.grid n,
      ∀ d ∈ shortDirections cutoff0,
      ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k),
      ∀ r (st : ExposureState (sc₀ n)) j, j < k →
        g3shortActive n t v d order hk (k * r + j) st = true →
        |BernoulliDoobExposure.gap (roundProbs (sc₀ n) r st.state)
          (revealed order (k * r + j)) st.bits (coordinate order hk (k * r + j))
          (g3shortScore n t v d r st.state)| ≤ M_g3s n := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, g3short_gap_le_sum,
    compensator_ge_of_goodPrefix_active, eventually_G1a_initial] with
    n hn3 hcut hsetup hgap_sum hcomp_lo hG1a0
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hcut_n : cutoff0 ≤ n := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hgrid := sc₀_grid_eq n
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 10) :=
    Real.one_le_rpow hnR (by norm_num [eta0])
  intro t ht v hv d hd k order hk r st j hjk hact
  have hdiv : (k * r + j) / k = r := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hjk, Nat.add_zero]
  unfold g3shortActive at hact
  rw [hdiv, decide_eq_true_eq] at hact
  obtain ⟨hgood, hrev_card⟩ := hact
  have ⟨hrt, hreach, hgp, hP0, hcard, _⟩ := hgood
  have hrR : r < R₀ n := lt_of_le_of_lt hrt ht
  have hrm : r < t + 1 := Nat.lt_succ_of_le hrt
  have hbase := hgap_sum t ht v hv d hd k order hk r st j hjk hgood
  dsimp only at hbase
  set plan := certifiedPlan cutoff0 eta0 n
  set z := coordinate order hk (k * r + j)
  set rev := revealed order (k * r + j)
  set p := roundProbs (sc₀ n) r st.state
  set L := lineVertices (plan.grid ∩ plan.rectangle (t + 1)) v d
  have hM_nn : 0 ≤ M_g3s n := mul_nonneg CM_g3s_pos.le (Real.rpow_nonneg hn_pos.le _)
  by_cases hzC : z.val ∈ candidates (sc₀ n) r st.state
  · rw [ite_eq_left hzC] at hbase
    have hlong_nn := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st.state hreach (fun _ => zero_le_one)
    have hpref_unif : ∀ w ∈ L,
        IsOpenExceptLine v d (st.state.raw : Set Point) w →
        certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w)) ≤
          (certifiedVertexCap / compStepRatio) * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) := by
      intro w hw _
      have hw_act : w ∈ activeVertices n r := by
        have hw_rect : w ∈ plan.rectangle (t + 1) := (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).2
        have hm_sub : plan.rectangle (t + 1) ⊆ activeVertices n (t + 1) := by
          rw [certifiedPlan_rectangle_eq]; exact rectangle_subset_activeVertices n (t + 1)
        exact activeVertices_anti (Nat.le_of_lt hrm) (hm_sub hw_rect)
      have hc_lo := hcomp_lo r hrR st.state hreach hP0 hgp w hw_act
      have hinv := inv_side_comp_le_rpow hn1 hc_lo
      rw [hplan_side]
      have hid : ∀ (C r0 s c : ℝ), C / (r0 * (s * c)) = (C / r0) * (1 / (s * c)) :=
        fun _ _ _ _ => by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hinv (div_nonneg certifiedVertexCap_pos.le compStepRatio_pos.le)
    have hpull : (∑ w ∈ L,
          if IsOpenExceptLine v d (st.state.raw : Set Point) w then
            (certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))) *
              ((if w = z.val then (1 : ℝ) else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
                then 1 else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
                then 1 else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                  ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then 1 else 0) +
               (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
                  ∑ u : (sc₀ n).grid,
                    if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                       u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                    then p u else 0
                else 0))
          else 0) ≤
        ((certifiedVertexCap / compStepRatio) * (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)) *
          ((∑ w ∈ L, if w = z.val then (1 : ℝ) else 0) +
           (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
            then (1 : ℝ) else 0) +
           (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
            then (1 : ℝ) else 0) +
           (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
            then (1 : ℝ) else 0) +
           (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
              ∑ u : (sc₀ n).grid,
                if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                   u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then p u else 0
            else 0)) := by
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      have hterm_nn : 0 ≤ (if w = z.val then (1 : ℝ) else 0) +
          (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
             ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
           then 1 else 0) +
          (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
             ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
           then 1 else 0) +
          (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
             ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
               u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
           then 1 else 0) +
          (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
             ∑ u : (sc₀ n).grid,
               if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
               then p u else 0
           else 0) := by
        have hp0 : ∀ u, 0 ≤ p u := roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) hlong_nn
        refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
        · split_ifs <;> norm_num
        · split_ifs <;> norm_num
        · split_ifs <;> norm_num
        · split_ifs <;> norm_num
        · split_ifs
          · exact Finset.sum_nonneg fun u _ => by split_ifs; exact hp0 u; exact le_rfl
          · exact le_rfl
      by_cases ho : IsOpenExceptLine v d (st.state.raw : Set Point) w
      · rw [ite_eq_left ho]
        exact mul_le_mul_of_nonneg_right (hpref_unif w hw ho) hterm_nn
      · rw [ite_eq_right ho]
        exact mul_nonneg (mul_nonneg (div_nonneg certifiedVertexCap_pos.le compStepRatio_pos.le)
          (Real.rpow_nonneg hn_pos.le _)) hterm_nn
    have hS1 : (∑ w ∈ L, if w = z.val then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    have hS2 : (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
        then (1 : ℝ) else 0) ≤ ((shortDirections cutoff0).card : ℝ) := by
      rw [Finset.sum_boole]
      have hcard_le : (L.filter fun w => w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0).card ≤
          (shortDirections cutoff0).card := by
        let S := L.filter fun w => w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
        have hex : ∀ w ∈ S, ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0 :=
          fun w hw => (Finset.mem_filter.mp hw).2.2.2
        have hsub : S.card ≤ ((shortDirections cutoff0).erase d).card := by
          refine Finset.card_le_card_of_injOn
            (fun w => if h : w ∈ S then (hex w h).choose else (0, 0))
            (fun w hw => by
              have hw' : w ∈ S := Finset.mem_coe.mp hw
              dsimp only
              rw [dite_eq_left hw']
              exact Finset.mem_coe.mpr (hex w hw').choose_spec.1) ?_
          intro w1 hw1 w2 hw2 heq
          have hw1' : w1 ∈ S := Finset.mem_coe.mp hw1
          have hw2' : w2 ∈ S := Finset.mem_coe.mp hw2
          dsimp only at heq
          rw [dite_eq_left hw1', dite_eq_left hw2'] at heq
          set d' := (hex w1 hw1').choose
          have hd' : d' ∈ (shortDirections cutoff0).erase d := (hex w1 hw1').choose_spec.1
          have h1 : detFromLine w1 d' z.val = 0 := (hex w1 hw1').choose_spec.2
          have h2 : detFromLine w2 d' z.val = 0 := by rw [heq]; exact (hex w2 hw2').choose_spec.2
          have hw1L : detFromLine v d w1 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1').1).2
          have hw2L : detFromLine v d w2 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2').1).2
          by_contra hne
          have hdw12 : detFromLine w1 d w2 = 0 := by unfold detFromLine at hw1L hw2L ⊢; linarith
          have hd'w12 : detFromLine w1 d' w2 = 0 := by unfold detFromLine at h1 h2 ⊢; linarith
          have heqd := eq_of_mem_shortDirections_detFromLine hd (Finset.mem_of_mem_erase hd')
            (Ne.symm hne) hdw12 hd'w12
          exact (Finset.mem_erase.mp hd').1 heqd.symm
        exact hsub.trans Finset.card_erase_le
      exact_mod_cast hcard_le
    have hS3 : (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
        then (1 : ℝ) else 0) ≤ (n : ℝ) ^ (eta0 / 10) := by
      by_cases hz_off : detFromLine v d z.val ≠ 0
      · rcases hP0 with ⟨_, hinit⟩ | hP
        · have h0 : ∀ w ∈ L, (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
            then (1 : ℝ) else 0) = 0 := by
            intro w _; rw [hinit]; simp [initial]
          rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
          exact Real.rpow_nonneg hn_pos.le _
        · rw [Finset.sum_boole]
          let S := L.filter fun w => w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
            ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
          have hex : ∀ w ∈ S, ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 :=
            fun w hw => (Finset.mem_filter.mp hw).2.2.2
          have hsub : S.card ≤ (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d) ∩
              st.state.raw).card := by
            refine Finset.card_le_card_of_injOn
              (fun w => if h : w ∈ S then (hex w h).choose else (0, 0)) ?_ ?_
            · intro w hw
              have hw' : w ∈ S := Finset.mem_coe.mp hw
              dsimp only
              rw [dite_eq_left hw']
              set u := (hex w hw').choose
              obtain ⟨huR, _, huz, hdet⟩ := (hex w hw').choose_spec
              have huG : u ∈ (sc₀ n).grid :=
                reachable_raw_subset_grid (sc₀ n) r 0 initial st.state (by simp [initial]) hreach huR
              have hwG : w ∈ lineVertices (sc₀ n).grid v d := by
                have hw'' := (Finset.mem_filter.mp hw').1
                simp only [L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hw'' ⊢
                exact ⟨hgrid.symm ▸ hplan_grid ▸ hw''.1.1, hw''.2⟩
              exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨huG, huz, w, hwG,
                by change det w z.val u = 0 at hdet; unfold det at hdet ⊢; linear_combination hdet⟩, huR⟩)
            · intro w1 hw1 w2 hw2 heq
              have hw1' : w1 ∈ S := Finset.mem_coe.mp hw1
              have hw2' : w2 ∈ S := Finset.mem_coe.mp hw2
              dsimp only at heq
              rw [dite_eq_left hw1', dite_eq_left hw2'] at heq
              set u := (hex w1 hw1').choose
              obtain ⟨_, _, huz, h1⟩ := (hex w1 hw1').choose_spec
              have h2 : det w2 z.val u = 0 := by rw [heq]; exact (hex w2 hw2').choose_spec.2.2.2
              exact eq_of_detFromLine_two hz_off
                (Finset.mem_filter.mp (Finset.mem_filter.mp hw1').1).2
                (Finset.mem_filter.mp (Finset.mem_filter.mp hw2').1).2 h1 h2 huz
          exact (show (S.card : ℝ) ≤ _ by exact_mod_cast hsub).trans
            (cq_primitiveLine_le (P_cq hP) z.property v d hz_off)
      · have h0 : ∀ w ∈ L, (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
            ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
          then (1 : ℝ) else 0) = 0 := fun w _ => by simp [hz_off]
        rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
        exact Real.rpow_nonneg hn_pos.le _
    have hS4 : (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
        then (1 : ℝ) else 0) ≤ (n : ℝ) ^ (eta0 / 10) := by
      by_cases hz_off : detFromLine v d z.val ≠ 0
      · rw [Finset.sum_boole]
        let S := L.filter fun w => w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
          ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
        have hex : ∀ w ∈ S, ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 :=
          fun w hw => (Finset.mem_filter.mp hw).2.2.2
        have hsub : S.card ≤ (rev.filter fun u =>
            st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ∈ hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d)).card := by
          refine Finset.card_le_card_of_injOn
            (fun w => if h : w ∈ S then (hex w h).choose else z) ?_ ?_
          · intro w hw
            have hw' : w ∈ S := Finset.mem_coe.mp hw
            dsimp only
            rw [dite_eq_left hw']
            set u := (hex w hw').choose
            obtain ⟨hurev, hbu, huC, _, huz, hdet⟩ := (hex w hw').choose_spec
            have huz_val : u.val ≠ z.val := fun h => huz (Subtype.ext h)
            have hwG : w ∈ lineVertices (sc₀ n).grid v d := by
              have hw'' := (Finset.mem_filter.mp hw').1
              simp only [L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hw'' ⊢
              exact ⟨hgrid.symm ▸ hplan_grid ▸ hw''.1.1, hw''.2⟩
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hurev, hbu, huC,
              Finset.mem_filter.mpr ⟨u.property, huz_val, w, hwG,
                by change det w z.val u.val = 0 at hdet; unfold det at hdet ⊢; linear_combination hdet⟩⟩)
          · intro w1 hw1 w2 hw2 heq
            have hw1' : w1 ∈ S := Finset.mem_coe.mp hw1
            have hw2' : w2 ∈ S := Finset.mem_coe.mp hw2
            dsimp only at heq
            rw [dite_eq_left hw1', dite_eq_left hw2'] at heq
            set u := (hex w1 hw1').choose
            obtain ⟨_, _, _, _, huz, h1⟩ := (hex w1 hw1').choose_spec
            have h2 : det w2 z.val u.val = 0 := by rw [heq]; exact (hex w2 hw2').choose_spec.2.2.2.2.2
            exact eq_of_detFromLine_two hz_off
              (Finset.mem_filter.mp (Finset.mem_filter.mp hw1').1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp hw2').1).2 h1 h2
              (fun h => huz (Subtype.ext h))
        exact (show (S.card : ℝ) ≤ _ by exact_mod_cast hsub).trans (hrev_card hz_off)
      · have h0 : ∀ w ∈ L, (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
            ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
          then (1 : ℝ) else 0) = 0 := fun w _ => by simp [hz_off]
        rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
        exact Real.rpow_nonneg hn_pos.le _
    have hS5 : (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
          ∑ u : (sc₀ n).grid,
            if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
               u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
            then p u else 0
        else 0) ≤ 1 := by
      by_cases hz_off : detFromLine v d z.val ≠ 0
      · have hswap : (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
            ∑ u : (sc₀ n).grid,
              if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                 u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then p u else 0
          else 0) ≤
          ∑ u : (sc₀ n).grid,
            if u.val ∈ eligible (sc₀ n) r st.state
                (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))
            then p u else 0 := by
          have hle_in : (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
              ∑ u : (sc₀ n).grid,
                if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                   u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                then p u else 0
            else 0) =
            ∑ u : (sc₀ n).grid, ∑ w ∈ L,
              if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                 u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                 u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then p u else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hwz : w ≠ z.val ∧ detFromLine v d z.val ≠ 0
            · simp only [ite_eq_left hwz]
              refine Finset.sum_congr rfl fun u _ => by simp [hwz]
            · simp only [ite_eq_right hwz]
              symm
              refine Finset.sum_eq_zero fun u _ => by rw [if_neg (fun h => hwz ⟨h.1, h.2.1⟩)]
          rw [hle_in]
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hex : ∃ w ∈ L, w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
          · obtain ⟨w0, hw0L, _, _, _, huC, _, huz, hdet0⟩ := hex
            have hu_elig : u.val ∈ eligible (sc₀ n) r st.state
                (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d)) := by
              have hw0G : w0 ∈ lineVertices (sc₀ n).grid v d := by
                simp only [L, lineVertices, Finset.mem_filter, Finset.mem_inter] at hw0L ⊢
                exact ⟨hgrid.symm ▸ hplan_grid ▸ hw0L.1.1, hw0L.2⟩
              exact Finset.mem_inter.mpr ⟨huC, Finset.mem_filter.mpr
                ⟨u.property, fun h => huz (Subtype.ext h), w0, hw0G, by unfold det at hdet0 ⊢; linarith⟩⟩
            rw [ite_eq_left hu_elig]
            have huniq : ∀ w ∈ L, w ≠ w0 →
                (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                   u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                   u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                 then p u else 0) = 0 := by
              intro w hwL hne
              split_ifs with h
              · exfalso
                exact hne (eq_of_detFromLine_two hz_off
                  (Finset.mem_filter.mp hwL).2 (Finset.mem_filter.mp hw0L).2
                  h.2.2.2.2.2.2 hdet0 (fun h' => huz (Subtype.ext h')))
              · rfl
            rw [Finset.sum_eq_single w0 huniq (fun h => absurd hw0L h)]
            split_ifs
            · exact le_rfl
            · exact roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) hlong_nn u
          · push Not at hex
            have h0 : ∀ w ∈ L, (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then p u else 0) = 0 := fun w hw => by
              split_ifs with h
              · exact absurd h.2.2.2.2.2.2 (hex w hw h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1)
              · rfl
            rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
            split_ifs
            · exact roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) hlong_nn u
            · exact le_rfl
        have hG1a_r : G1a n r st.state := by
          rcases hP0 with ⟨rfl, hst0⟩ | hP
          · rw [hst0]; exact hG1a0
          · exact P_g1a hP
        have hhit := hittingWeight_primitiveLine_le_of_G1a hn1 hG1a_r z.property v d hz_off
        have hmean : (∑ u : (sc₀ n).grid,
              if u.val ∈ eligible (sc₀ n) r st.state
                  (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))
              then p u else 0) ≤
            (sc₀ n).increment r *
              hittingWeight (sc₀ n) r st.state
                (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d)) := by
          have h1 : (∑ u : (sc₀ n).grid,
                if u.val ∈ eligible (sc₀ n) r st.state
                    (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))
                then p u else 0) ≤
              ∑ u : (sc₀ n).grid,
                if u.val ∈ eligible (sc₀ n) r st.state
                    (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))
                then (sc₀ n).increment r * (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state u.val))
                else 0 := by
            refine Finset.sum_le_sum fun u _ => ?_
            split_ifs
            · change sampling (sc₀ n) r st.state u.val ≤ _
              unfold sampling
              split_ifs
              · exact (min_le_right _ _).trans_eq (div_eq_mul_one_div _ _)
              · exact mul_nonneg (hinc r) (div_nonneg zero_le_one
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r u.val) (hlong_nn u.val))))
            · exact le_rfl
          refine h1.trans_eq ?_
          rw [Finset.univ_eq_attach, Finset.sum_attach (sc₀ n).grid
            (fun u => if u ∈ eligible (sc₀ n) r st.state
                (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))
              then (sc₀ n).increment r * (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state u))
              else 0)]
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          congr 1
          have hfeq : (sc₀ n).grid.filter (fun u => u ∈ eligible (sc₀ n) r st.state
              (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))) =
              eligible (sc₀ n) r st.state
                (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d)) := by
            ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
            intro hu; exact ((mem_candidates_iff _ _ _ _).mp (Finset.mem_inter.mp hu).1).1
          rw [hfeq]; rfl
        have hinc_le : (sc₀ n).increment r ≤ (n : ℝ) ^ (-eta0 / 5) :=
          certifiedSchedule_increment_le cutoff0 eta0 n r hn1
        refine hswap.trans (hmean.trans ?_)
        calc
          (sc₀ n).increment r * hittingWeight (sc₀ n) r st.state
              (hittingVertices (sc₀ n).grid z.val (lineVertices (sc₀ n).grid v d))
            ≤ (n : ℝ) ^ (-eta0 / 5) * (n : ℝ) ^ (eta0 / 20) :=
              mul_le_mul hinc_le hhit
                (Finset.sum_nonneg fun u _ => div_nonneg zero_le_one
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r u) (hlong_nn u))))
                (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
      · have h0 : ∀ w ∈ L, (if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
            ∑ u : (sc₀ n).grid,
              if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                 u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              then p u else 0
          else 0) = 0 := fun w _ => by simp [hz_off]
        rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
        exact zero_le_one
    have hsum_tot :
        (∑ w ∈ L, if w = z.val then (1 : ℝ) else 0) +
        (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
           ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
         then (1 : ℝ) else 0) +
        (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
           ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
         then (1 : ℝ) else 0) +
        (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
           ∃ u ∈ rev, st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
             u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
         then (1 : ℝ) else 0) +
        (∑ w ∈ L, if w ≠ z.val ∧ detFromLine v d z.val ≠ 0 then
           ∑ u : (sc₀ n).grid,
             if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
             then p u else 0
         else 0) ≤
        (4 + ((shortDirections cutoff0).card : ℝ)) * (n : ℝ) ^ (eta0 / 10) := by
      have hD_le : ((shortDirections cutoff0).card : ℝ) ≤
          ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 10) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hpow1
      linarith
    refine hbase.trans (hpull.trans ?_)
    have hmul_le := mul_le_mul_of_nonneg_left hsum_tot
      (mul_nonneg (div_nonneg certifiedVertexCap_pos.le compStepRatio_pos.le)
        (Real.rpow_nonneg hn_pos.le (-(39 : ℝ) / 10 * eta0)))
    refine hmul_le.trans_eq ?_
    unfold M_g3s CM_g3s
    have hpow_comb : (n : ℝ) ^ (-(39 : ℝ) / 10 * eta0) * (n : ℝ) ^ (eta0 / 10) =
        (n : ℝ) ^ (-(19 : ℝ) / 5 * eta0) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hid : ∀ (C r0 D p1 p2 p3 : ℝ), p1 * p2 = p3 →
        (C / r0 * p1) * (D * p2) = (D * C / r0) * p3 := by
      intro C r0 D p1 p2 p3 h; rw [← h]; ring
    exact hid certifiedVertexCap compStepRatio (4 + ((shortDirections cutoff0).card : ℝ))
      ((n : ℝ) ^ (-(39 : ℝ) / 10 * eta0)) ((n : ℝ) ^ (eta0 / 10))
      ((n : ℝ) ^ (-(19 : ℝ) / 5 * eta0)) hpow_comb
  · rw [ite_eq_right hzC] at hbase
    exact hbase.trans hM_nn

/-- Per-round constant in the weighted variation bound. -/
noncomputable def varPerRoundConst : ℝ :=
  (certifiedVertexCap / compStepRatio) * (Real.exp UShort / certifiedHarmonicLower) * 4 *
    (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
      30 * wMaxConst + activeCodegConst)

private theorem varPerRoundConst_pos : 0 < varPerRoundConst := by
  unfold varPerRoundConst
  refine mul_pos (mul_pos (mul_pos (div_pos certifiedVertexCap_pos compStepRatio_pos)
    (div_pos (Real.exp_pos _) certifiedHarmonicLower_pos)) (by norm_num)) ?_
  have h1 : 0 ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst :=
    mul_nonneg (Nat.cast_nonneg _) wMaxConst_pos.le
  have h2 := activeDegConst_nonneg
  have h3 := wMaxConst_pos.le
  have h4 := activeCodegConst_nonneg
  linarith

/-- Constant for the total variation cap `V_g3s n = CV_g3s * (log n)^1 * n^(-19/5 * eta0)`. -/
noncomputable def CV_g3s : ℝ :=
  CM_g3s * varPerRoundConst * B0 * 2 + 1

private theorem CV_g3s_pos : 0 < CV_g3s := by
  unfold CV_g3s
  have h1 := mul_nonneg (mul_nonneg (mul_nonneg CM_g3s_pos.le varPerRoundConst_pos.le) B0_nonneg)
    (show (0 : ℝ) ≤ 2 by norm_num)
  linarith

/-- Total predictable variation budget `V_g3s n`. -/
noncomputable def V_g3s (n : ℕ) : ℝ :=
  CV_g3s * (Real.log (n : ℝ)) ^ 1 * (n : ℝ) ^ (-(19 : ℝ) / 5 * eta0)

/-- Single-round variation increment bound on an active round along a realized path
    with no Event-2 breach. -/
private theorem round_variation_increment_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ v ∈ RawNibbleTarget.grid n,
      ∀ d ∈ shortDirections cutoff0,
      ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k),
      ∀ r (st : ExposureState (sc₀ n)) (x : (sc₀ n).grid → Bool),
        g3shortRoundGood n t v d r st.state →
        (∀ j < k, g3shortActive n t v d order hk (k * r + j)
          (roundExposurePath (sc₀ n) order hk (g3shortActive n t v d order hk)
            (g3shortScore n t v d) r st x j) = true) →
        (∀ w ∈ lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
            (certifiedPlan cutoff0 eta0 n).rectangle (t + 1)) v d,
          IsOpenExceptLine v d (st.state.raw : Set Point) w →
          WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st.state w) x ≤
            event2Thresh n r) →
        (roundExposurePath (sc₀ n) order hk (g3shortActive n t v d order hk)
            (g3shortScore n t v d) r st x k).variation - st.variation ≤
          M_g3s n * (varPerRoundConst * (1 + Real.log (n : ℝ)) *
            (certifiedPlan cutoff0 eta0 n).increment r) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, g3short_gap_le_sum, g3short_active_gap_le,
    candidateActiveWeight_le_of_active, offDiagPairMass_le_of_active,
    sampling_le_of_P_or_zero, longSurvival_pos_of_goodPrefix] with
    n hn3 hcut hsetup hgap_sum hgap_M hdeg hoff hsamp hlong_pos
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
  set act := g3shortActive n t v d order hk
  set sc_fn := g3shortScore n t v d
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
      M_g3s n * ∑ j ∈ Finset.range k,
        p (coordinate order hk (k * r + j)) *
          |BernoulliDoobExposure.gap p (revealed order (k * r + j)) (path j).bits
            (coordinate order hk (k * r + j)) (sc_fn r st.state)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    set z := coordinate order hk (k * r + j)
    set g := BernoulliDoobExposure.gap p (revealed order (k * r + j)) (path j).bits z (sc_fn r st.state)
    have hgM : |g| ≤ M_g3s n := by
      have h := hgap_M t ht v hv d hd k order hk r (path j) j hjk (hact_all j hjk)
      rwa [hpath_state j hjk] at h
    have h1mp : 1 - p z ≤ 1 := by linarith [hp0 z]
    have hsq : g ^ 2 ≤ M_g3s n * |g| := by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right hgM (abs_nonneg g)
    calc
      p z * (1 - p z) * g ^ 2 ≤ p z * 1 * (M_g3s n * |g|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1mp (hp0 z)) hsq (sq_nonneg g) (mul_nonneg (hp0 z) zero_le_one)
      _ = M_g3s n * (p z * |g|) := by ring
  refine hstep_M.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg CM_g3s_pos.le (Real.rpow_nonneg hn_pos.le _)))
  have hsum_j : (∑ j ∈ Finset.range k,
        p (coordinate order hk (k * r + j)) *
          |BernoulliDoobExposure.gap p (revealed order (k * r + j)) (path j).bits
            (coordinate order hk (k * r + j)) (sc_fn r st.state)|) ≤
      ∑ w ∈ L, if IsOpenExceptLine v d (st.state.raw : Set Point) w then
        (certifiedVertexCap / (compStepRatio * ((plan.side : ℝ) * compensator (sc₀ n) r st.state w))) *
          ((∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w = z.val then p z else 0) +
           (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
              w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
              ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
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
                  ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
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
            · rw [if_pos h1, mul_one, if_pos ⟨hzC, h1⟩]
            · rw [if_neg h1, mul_zero, if_neg (fun h => h1 h.2)]
          · by_cases h2 : w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
            · rw [if_pos h2, mul_one, if_pos ⟨hzC, h2⟩]
            · rw [if_neg h2, mul_zero, if_neg (fun h => h2 h.2)]
          · by_cases h3 : w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
                ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
            · rw [if_pos h3, mul_one, if_pos ⟨hzC, h3⟩]
            · rw [if_neg h3, mul_zero, if_neg (fun h => h3 h.2)]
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
                ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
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
          ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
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
          ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
        then p z else 0) ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst * plan.increment r := by
      have hle_sum : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧
            w ≠ z.val ∧ detFromLine v d z.val ≠ 0 ∧
            ∃ d' ∈ (shortDirections cutoff0).erase d, detFromLine w d' z.val = 0
          then p z else 0) ≤
          ∑ d' ∈ (shortDirections cutoff0).erase d,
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
      have hper_d' : ∀ d' ∈ (shortDirections cutoff0).erase d,
          (∑ z : (sc₀ n).grid,
            if z.val ∈ candidates (sc₀ n) r st.state ∧ detFromLine w d' z.val = 0
            then p z else 0) ≤ wMaxConst * plan.increment r := by
        intro d' hd'
        have hd'_mem : d' ∈ shortDirections cutoff0 := Finset.mem_of_mem_erase hd'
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
        ∑ d' ∈ (shortDirections cutoff0).erase d, _
          ≤ ∑ _d' ∈ (shortDirections cutoff0).erase d, (wMaxConst * plan.increment r) :=
            Finset.sum_le_sum hper_d'
        _ = (((shortDirections cutoff0).erase d).card : ℝ) * (wMaxConst * plan.increment r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((shortDirections cutoff0).card : ℝ) * (wMaxConst * plan.increment r) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le)
              (mul_nonneg wMaxConst_pos.le hinc_nn)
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
      varPerRoundConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
    have hobs_r_le : shortLineObservable plan r (t + 1) st.state v d ≤ 4 := by
      have h1 := hobs_le r le_rfl
      rw [reachable_replay (sc₀ n) r st.state hreach] at h1
      have h2 := g3shortRef_le_two (m := t + 1) hn1 hcut_n v d hd
      linarith
    have hsum_inv_le : (∑ w ∈ L, if IsOpenExceptLine v d (st.state.raw : Set Point) w then
          1 / ((plan.side : ℝ) * compensator (sc₀ n) r st.state w)
        else 0) ≤ (Real.exp UShort / certifiedHarmonicLower) * 4 := by
      have hpsi_ge := psi_clock_ge_exp_neg_UShort (r := r) hcut_n v d hd
      have hpsi_pos : 0 < Bench.Tier1ODE.psi (clock (load plan v d r)) := psi_pos (clock_nonneg _)
      have hside_pos : (0 : ℝ) < plan.side := by rw [hplan_side]; exact_mod_cast hn1
      have hterm_le : ∀ w ∈ L, (if IsOpenExceptLine v d (st.state.raw : Set Point) w then
            1 / ((plan.side : ℝ) * compensator (sc₀ n) r st.state w)
          else 0) ≤
          (Real.exp UShort / certifiedHarmonicLower) *
            ((Bench.Tier1ODE.psi (clock (load plan v d r)) / (plan.side : ℝ)) *
              (if IsOpenExceptLine v d (st.state.raw : Set Point) w then
                vertexHarmonicExcept plan st.state.raw r (t + 1) w d / compensator (sc₀ n) r st.state w
              else 0)) := by
        intro w hw
        by_cases ho : IsOpenExceptLine v d (st.state.raw : Set Point) w
        · rw [ite_eq_left ho, ite_eq_left ho]
          have hvw : detFromLine v d w = 0 := (Finset.mem_filter.mp hw).2
          have hlt : ∀ d' ∈ (shortDirections cutoff0).erase d, (lineSupport st.state.raw w d').card < 2 :=
            fun d' hd' => lineSupport_card_lt_two_of_isOpenExceptLine plan st.state.raw
              (by rwa [certifiedPlan_cutoff]) ho hvw (by rwa [certifiedPlan_cutoff])
          have hvh_ge : certifiedHarmonicLower ≤ vertexHarmonicExcept plan st.state.raw r (t + 1) w d :=
            (certified_vertexHarmonicExcept_bounds hcut_n (Nat.le_of_lt hrm) st.state w d hlt).1
          have hcomp_pos : 0 < compensator (sc₀ n) r st.state w := by
            have hss : (sc₀ n).shortSurvival r w = shortWeight plan r w := by
              rw [show sc₀ n = schedule plan from (NibbleMedLineGamma.schedule_certifiedPlan_eq n).symm,
                schedule_shortSurvival_eq]
            unfold compensator; rw [hss]
            exact mul_pos (shortWeight_pos plan r w) (hlong_p w)
          have hexp_psi : 1 ≤ Real.exp UShort * Bench.Tier1ODE.psi (clock (load plan v d r)) := by
            have := mul_le_mul_of_nonneg_left hpsi_ge (Real.exp_nonneg UShort)
            rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
          have hvh_div : 1 ≤ vertexHarmonicExcept plan st.state.raw r (t + 1) w d / certifiedHarmonicLower :=
            (one_le_div certifiedHarmonicLower_pos).mpr hvh_ge
          have hprod_ge : 1 ≤ (Real.exp UShort * Bench.Tier1ODE.psi (clock (load plan v d r))) *
              (vertexHarmonicExcept plan st.state.raw r (t + 1) w d / certifiedHarmonicLower) :=
            one_le_mul_of_one_le_of_one_le hexp_psi hvh_div
          have hrew : (Real.exp UShort / certifiedHarmonicLower) *
              ((Bench.Tier1ODE.psi (clock (load plan v d r)) / (plan.side : ℝ)) *
                (vertexHarmonicExcept plan st.state.raw r (t + 1) w d / compensator (sc₀ n) r st.state w)) =
              ((Real.exp UShort * Bench.Tier1ODE.psi (clock (load plan v d r))) *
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
          (Real.exp UShort / certifiedHarmonicLower) * shortLineObservable plan r (t + 1) st.state v d := by
        refine (Finset.sum_le_sum hterm_le).trans_eq ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        unfold shortLineObservable
        rw [NibbleMedLineGamma.schedule_certifiedPlan_eq n]
      exact hsum_obs.trans (mul_le_mul_of_nonneg_left hobs_r_le
        (div_nonneg (Real.exp_nonneg _) certifiedHarmonicLower_pos.le))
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
    unfold varPerRoundConst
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

end ActiveMartingaleAndBounds

section Assembly

/-- Deviation boundary `boundary_g3s n = (1/2) * n^(-2/5 * eta0)`. -/
noncomputable def boundary_g3s (n : ℕ) : ℝ :=
  (1 / 2) * (n : ℝ) ^ (-(2 : ℝ) / 5 * eta0)

/-- Single-line Freedman first-failure tail bound for `g3shortLineCq n v d`. -/
private theorem g3shortLineCq_stoppedFailureMass_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ v ∈ RawNibbleTarget.grid n,
      ∀ d ∈ shortDirections cutoff0,
        stoppedFailureMass (sc₀ n) (P n) (g3shortLineCq n v d) t ≤
          2 * (n : ℝ) ^ (-25 : ℝ) + (R₀ n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) := by
  have hcaps : ∀ᶠ n : ℕ in atTop,
      0 < M_g3s n ∧ M_g3s n ≤ CM_g3s * (Real.log (n : ℝ)) ^ 0 * (n : ℝ) ^ (-((19 : ℝ) / 5 * eta0)) ∧
      0 < V_g3s n ∧ V_g3s n ≤ CV_g3s * (Real.log (n : ℝ)) ^ 1 * (n : ℝ) ^ (-((19 : ℝ) / 5 * eta0)) ∧
      (1 / 2 : ℝ) * (n : ℝ) ^ (-((2 : ℝ) / 5 * eta0)) ≤ boundary_g3s n := by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hM_pos : 0 < M_g3s n := mul_pos CM_g3s_pos (Real.rpow_pos_of_pos hn_pos _)
    have hV_pos : 0 < V_g3s n :=
      mul_pos (mul_pos CV_g3s_pos (by simpa using hlog_pos)) (Real.rpow_pos_of_pos hn_pos _)
    refine ⟨hM_pos, ?_, hV_pos, ?_, ?_⟩
    · unfold M_g3s; rw [pow_zero, mul_one, show -((19 : ℝ) / 5 * eta0) = -(19 : ℝ) / 5 * eta0 by ring]
    · unfold V_g3s; rw [show -((19 : ℝ) / 5 * eta0) = -(19 : ℝ) / 5 * eta0 by ring]
    · unfold boundary_g3s; rw [show -((2 : ℝ) / 5 * eta0) = -(2 : ℝ) / 5 * eta0 by ring]
  have htail := eventually_g4_tail_of_general_rates M_g3s V_g3s boundary_g3s 0 1
    (CM := CM_g3s) (CV := CV_g3s) (c := 1 / 2) (β := (2 : ℝ) / 5 * eta0)
    (γM := (19 : ℝ) / 5 * eta0) (γV := (19 : ℝ) / 5 * eta0)
    (by norm_num) (by norm_num [eta0]) (by norm_num [eta0]) hcaps
  filter_upwards [htail, hcaps, eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, g3short_active_gap_le,
    round_variation_increment_le, shortLineObservable_step_drift_le_gronwall,
    accumulated_shortLine_drift_le_half, g3shortEx2_prob_le] with
    n htail_n caps hn3 hcut hsetup hgap_n hvar_n hdrift_n hacc_n hex2_n
  obtain ⟨hM_pos, _, hV_pos, _, hbd_ge⟩ := caps
  obtain ⟨_, hgrid_eq, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := by linarith
  have hcut_n : cutoff0 ≤ n := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : Real.log 3 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
    have hgt : (1 : ℝ) < Real.log 3 := by
      have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    linarith
  have hb_pos : 0 < boundary_g3s n :=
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
  have hplan_side := certifiedPlan_side_eq n
  have hgrid := sc₀_grid_eq n
  intro t ht v hv d hd
  let plan := certifiedPlan cutoff0 eta0 n
  let act := g3shortActive n t v d order hk_pos
  let sc_fn := g3shortScore n t v d
  let obs : ℕ → State → ℝ := fun q s => shortLineObservable plan q (t + 1) s v d
  have hpath : ∀ out, bitReachable (sc₀ n) order hk_pos act sc_fn (k * (t + 1)) 0
      (initialExposure (sc₀ n)) out →
      GoodPrefix (sc₀ n) (P n) t out.state →
      ¬ g3shortLineCq n v d (t + 1) out.state →
      ¬ g3shortEx2 n t v d out.state →
      boundary_g3s n ≤ |out.value| ∧ out.variation ≤ V_g3s n := by
    intro out hreach_bit hgp_out hnot_line hnot_ex2
    have hCq_out : Cq n (t + 1) out.state := by
      by_contra hncq; exact hnot_line fun h => absurd h hncq
    have hfail : ¬ g3shortLine n v d (t + 1) out.state := fun hl => hnot_line fun _ => hl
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
    have hobs0_le : obs 0 (expSt 0).state ≤ g3shortRef n (t + 1) v d := by
      rw [hexp0]
      change shortLineObservable plan 0 (t + 1) initial v d ≤ g3shortRef n (t + 1) v d
      rw [shortLineObservable_initial]
      exact le_max_left _ _
    have hobs0_le2 : obs 0 (expSt 0).state ≤ 2 * g3shortRef n (t + 1) v d := by
      linarith [hobs0_le, g3shortRef_nonneg n (t + 1) v d]
    -- Determine stopping round `S`: first `r ≤ t` with `obs r > 2 * ref`, or `t + 1` if none.
    let exceed : ℕ → Prop := fun r => 2 * g3shortRef n (t + 1) v d < obs r (expSt r).state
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
        linarith [hex0, hobs0_le2]
      · omega
    have hbefore_le : ∀ r < S, obs r (expSt r).state ≤ 2 * g3shortRef n (t + 1) v d := by
      intro r hr
      dsimp only [S] at hr
      split_ifs at hr with h
      · have hfind_le : Nat.find h ≤ t := (Nat.find_spec h).1
        by_contra hgt
        push Not at hgt
        exact Nat.find_min h hr ⟨by omega, hgt⟩
      · push Not at h
        exact not_lt.mp (h r (by omega))
    have hS_exceed : S = t + 1 ∨ (S ≤ t ∧ 2 * g3shortRef n (t + 1) v d < obs S (expSt S).state) := by
      dsimp only [S]
      split_ifs with h
      · exact Or.inr (Nat.find_spec h)
      · exact Or.inl rfl
    have hroundGood_lt : ∀ r < S, g3shortRoundGood n t v d r (expSt r).state := by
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
      change g3shortActive n t v d order hk_pos (k * r + j)
        (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) j) = true
      rw [g3shortActive, hdiv, hpath_st, decide_eq_true_eq]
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
      change g3shortActive n t v d order hk_pos (k * r + j)
        (roundExposurePath (sc₀ n) order hk_pos act sc_fn r (expSt r) (bits r) j) = false
      rw [g3shortActive, hdiv, hpath_st, decide_eq_false_iff_not]
      intro hgood_r
      have hS_lt : S ≤ t ∧ 2 * g3shortRef n (t + 1) v d < obs S (expSt S).state := by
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
    -- Martingale drift telescoping up to round `S`.
    let drift : ℕ → ℝ := fun r =>
      expect (roundProbs (sc₀ n) r (expSt r).state) (sc_fn r (expSt r).state) - obs r (expSt r).state
    have hdrift_le : ∀ r < S, |drift r| ≤
        ((1 / 4) * g3ShortGronwallConst * plan.increment r * g3ShortErrCoeff n r +
          shortSecConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)) *
          (2 * g3shortRef n (t + 1) v d) := by
      intro r hr
      have hstep := hdrift_n (t + 1) r (by omega) (show t + 1 ≤ R₀ n by omega) (expSt r).state
        (hreach_st r (by omega)) (hgp_all r (by omega)) v hv d hd (hcard_all r (by omega))
      have hcoef_nn : 0 ≤ (1 / 4) * g3ShortGronwallConst * plan.increment r * g3ShortErrCoeff n r +
          shortSecConst * plan.increment r * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5) := by
        refine add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) NibbleG3shortClosure.g3ShortGronwallConst_nonneg)
            (certified_increment_nonneg n r)) (g3ShortErrCoeff_nonneg n r))
          (mul_nonneg (mul_nonneg (mul_nonneg shortSecConst_nonneg (certified_increment_nonneg n r))
            (by linarith)) (Real.rpow_nonneg hn_pos.le _))
      exact hstep.trans (mul_le_mul_of_nonneg_left (hbefore_le r hr) hcoef_nn)
    have hacc := hacc_n S (show S ≤ R₀ n by omega) (g3shortRef n (t + 1) v d) (g3shortRef_nonneg n (t + 1) v d)
      drift hdrift_le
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
    have hdev_S : g3ShortErrCoeff n S * g3shortRef n (t + 1) v d <
        |obs S (expSt S).state - obs 0 (expSt 0).state| := by
      rcases hS_exceed with hEq | ⟨_, hgt⟩
      · rw [hEq, hexpR, hexp0]
        change g3ShortErrCoeff n (t + 1) * g3shortRef n (t + 1) v d <
          |shortLineObservable plan (t + 1) (t + 1) out.state v d -
            shortLineObservable plan 0 (t + 1) initial v d|
        have hsub_out : out.state.raw ⊆ plan.grid := by
          rw [hplan_grid, ← hgrid]
          exact reachable_raw_subset_grid (sc₀ n) (t + 1) 0 initial out.state (by simp [initial])
            (hexpR ▸ hreach_st (t + 1) le_rfl)
        rw [shortLineObservable_terminal plan (t + 1) out.state v d hsub_out hcard_out,
          shortLineObservable_initial plan (t + 1) v d, NibbleMedLineGamma.schedule_certifiedPlan_eq n]
        by_contra hle
        push Not at hle
        exact hfail (fun _ => hle)
      · have hdiff : g3shortRef n (t + 1) v d < obs S (expSt S).state - obs 0 (expSt 0).state := by
          linarith [hgt, hobs0_le]
        have hle1 : g3ShortErrCoeff n S * g3shortRef n (t + 1) v d ≤ g3shortRef n (t + 1) v d :=
          mul_le_of_le_one_left (g3shortRef_nonneg n (t + 1) v d) (g3ShortErrCoeff_le_one n S)
        exact lt_of_le_of_lt hle1 (hdiff.trans_le (le_abs_self _))
    have hval_ge : boundary_g3s n ≤ |out.value| := by
      rw [hout_val]
      have htri : |obs S (expSt S).state - obs 0 (expSt 0).state| -
          |obs S (expSt S).state - obs 0 (expSt 0).state - (expSt S).value| ≤ |(expSt S).value| := by
        have := abs_sub_abs_le_abs_sub (obs S (expSt S).state - obs 0 (expSt 0).state) (expSt S).value
        linarith
      have hhalf : (1 / 2) * g3ShortErrCoeff n S * g3shortRef n (t + 1) v d ≤ |(expSt S).value| := by
        linarith [htri, hdev_S, htel, hacc]
      have hbd_le : boundary_g3s n ≤ (1 / 2) * g3ShortErrCoeff n S * g3shortRef n (t + 1) v d := by
        unfold boundary_g3s
        have h1 := g3ShortErrCoeff_ge_rpow hn1 S
        have h2 := g3shortRef_ge_floor n (t + 1) v d
        have hmul := mul_le_mul h1 h2 (g3Floor_nonneg n) (g3ShortErrCoeff_nonneg n S)
        have hpow : (n : ℝ) ^ (-(3 : ℝ) / 20 * eta0) * g3Floor n = (n : ℝ) ^ (-(2 : ℝ) / 5 * eta0) := by
          unfold g3Floor
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        rw [hpow] at hmul
        linarith [mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      exact hbd_le.trans hhalf
    -- Variation bound up to round `S`.
    have hvar_le : out.variation ≤ V_g3s n := by
      rw [hout_var]
      have hvar_sum : (expSt S).variation ≤
          ∑ r ∈ Finset.range S, M_g3s n * (varPerRoundConst * (1 + Real.log (n : ℝ)) * plan.increment r) := by
        have htel_v : ∀ m ≤ S, (expSt m).variation ≤
            ∑ r ∈ Finset.range m, M_g3s n * (varPerRoundConst * (1 + Real.log (n : ℝ)) * plan.increment r) := by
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
      have hM_nn : 0 ≤ M_g3s n := mul_nonneg CM_g3s_pos.le (Real.rpow_nonneg hn_pos.le _)
      calc
        M_g3s n * (varPerRoundConst * (1 + Real.log (n : ℝ)) * ∑ r ∈ Finset.range S, plan.increment r)
          ≤ M_g3s n * (varPerRoundConst * (2 * Real.log (n : ℝ)) * B0) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left h1log2 varPerRoundConst_pos.le) hB0_le
                (Finset.sum_nonneg fun r _ => certified_increment_nonneg n r)
                (mul_nonneg varPerRoundConst_pos.le (by linarith))) hM_nn
        _ ≤ V_g3s n := by
            unfold V_g3s M_g3s CV_g3s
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
    (P n) (g3shortLineCq n v d) (g3shortEx2 n t v d) hinc hshort t
    (M_g3s n) (V_g3s n) (boundary_g3s n) hM_pos hV_pos hb_pos
    (hgap_n t ht v hv d hd k order hk_pos) hpath
  exact hbase.trans (add_le_add htail_n (hex2_n t ht v hv d hd))

/-- Explicit vanishing upper bound on `∑ t < R₀ n, componentMass … Comp.g3short`. -/
noncomputable def bG3short (n : ℕ) : ℝ :=
  bCq n + (R₀ n : ℝ) * ((3 * ((shortDirections cutoff0).card : ℝ)) * (n : ℝ) ^ (-23 : ℝ))

/-- Unconditional all-rounds first-failure mass bound for `Comp.g3short`. -/
theorem g3short_componentMass_sum_le :
    ∀ᶠ n : ℕ in atTop,
      ∑ t ∈ Finset.range (R₀ n),
        componentMass compSet (compPred n) n t Comp.g3short ≤ bG3short n := by
  have hex2_small : ∀ᶠ n : ℕ in atTop,
      (R₀ n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-30 : ℝ) ≤ (n : ℝ) ^ (-25 : ℝ) := by
    have hlim := eventually_round_sum_power_tendsto_zero (C := 1) (A := 4)
      zero_le_one (by norm_num [eta0])
    filter_upwards [hlim.eventually_le_const zero_lt_one, eventually_ge_atTop (1 : ℕ)] with n hle hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    calc
      (R₀ n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-30 : ℝ)
        = ((R₀ n : ℝ) * (1 * (n : ℝ) ^ (-(4 : ℝ)))) * (n : ℝ) ^ (-25 : ℝ) := by
          rw [one_mul, mul_assoc ((R₀ n : ℝ)), mul_assoc ((R₀ n : ℝ))]
          congr 1
          calc
            (n : ℝ) * (n : ℝ) ^ (-30 : ℝ)
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-30 : ℝ) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ ((1 : ℝ) + (-30 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ (-(4 : ℝ) + (-25 : ℝ)) := by congr 1; norm_num
            _ = (n : ℝ) ^ (-(4 : ℝ)) * (n : ℝ) ^ (-25 : ℝ) := Real.rpow_add hn_pos _ _
      _ ≤ 1 * (n : ℝ) ^ (-25 : ℝ) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-25 : ℝ) := one_mul _
  filter_upwards [g3shortLineCq_stoppedFailureMass_le, cq_componentMass_sum_le,
    certifiedSchedule_setup cutoff0 eta0, hex2_small, eventually_ge_atTop (1 : ℕ)] with
    n hsingle hcq hsetup hex2_sm hn1
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  let I := RawNibbleTarget.grid n ×ˢ shortDirections cutoff0
  have hI_card : (I.card : ℝ) ≤ ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (2 : ℝ) := by
    have hgrid_card : (RawNibbleTarget.grid n).card = n * n := by
      simp [RawNibbleTarget.grid]
    rw [Finset.card_product, hgrid_card, Nat.cast_mul, Nat.cast_mul, mul_comm ((n : ℝ) * n)]
    rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * n by norm_cast; rw [sq]]
  have hround : ∀ t ∈ Finset.range (R₀ n),
      componentMass compSet (compPred n) n t Comp.g3short ≤
        componentMass compSet (compPred n) n t Comp.cq +
          (3 * ((shortDirections cutoff0).card : ℝ)) * (n : ℝ) ^ (-23 : ℝ) := by
    intro t ht
    have htR : t < R₀ n := Finset.mem_range.mp ht
    have hcomp_g3s : componentMass compSet (compPred n) n t Comp.g3short =
        stoppedFailureMass (sc₀ n) (P n) (G3short n) t := rfl
    have hcomp_cq : componentMass compSet (compPred n) n t Comp.cq =
        stoppedFailureMass (sc₀ n) (P n) (Cq n) t := rfl
    rw [hcomp_g3s, hcomp_cq]
    have hsplit : stoppedFailureMass (sc₀ n) (P n) (G3short n) t ≤
        stoppedFailureMass (sc₀ n) (P n) (Cq n) t +
          stoppedFailureMass (sc₀ n) (P n) (fun q s => ∀ p ∈ I, g3shortLineCq n p.1 p.2 q s) t := by
      unfold stoppedFailureMass
      rw [← SubPoissonMomentClosures.expectationFrom_add]
      apply expectationFrom_le_of_le (sc₀ n) _ _ (t + 1) 0 initial
        (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
      intro out
      by_cases hgp : GoodPrefix (sc₀ n) (P n) t out
      · by_cases hg3 : G3short n (t + 1) out
        · simp [hgp, hg3]
          split_ifs <;> norm_num
        · rw [ite_eq_left ⟨hgp, hg3⟩]
          by_cases hcq_out : Cq n (t + 1) out
          · have hnot_all : ¬ ∀ p ∈ I, g3shortLineCq n p.1 p.2 (t + 1) out := by
              intro hall
              apply hg3
              intro v hv d hd
              exact hall (v, d) (Finset.mem_product.mpr ⟨hv, hd⟩) hcq_out
            rw [ite_eq_right (fun h => h.2 hcq_out), ite_eq_left ⟨hgp, hnot_all⟩, zero_add]
          · rw [ite_eq_left ⟨hgp, hcq_out⟩]
            split_ifs <;> norm_num
      · simp [hgp]
    refine hsplit.trans (add_le_add le_rfl ?_)
    have hunion := stoppedFailureMass_le_card_mul I (P n) (fun p => g3shortLineCq n p.1 p.2)
      (sc₀ n) t (3 * (n : ℝ) ^ (-25 : ℝ)) hinc hshort (fun p hp => by
        obtain ⟨hv, hd⟩ := Finset.mem_product.mp hp
        have h1 := hsingle t htR p.1 hv p.2 hd
        linarith)
    refine hunion.trans ?_
    calc
      (I.card : ℝ) * (3 * (n : ℝ) ^ (-25 : ℝ))
        ≤ (((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (2 : ℝ)) * (3 * (n : ℝ) ^ (-25 : ℝ)) :=
          mul_le_mul_of_nonneg_right hI_card (by positivity)
      _ = (3 * ((shortDirections cutoff0).card : ℝ)) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-25 : ℝ)) := by ring
      _ = (3 * ((shortDirections cutoff0).card : ℝ)) * (n : ℝ) ^ (-23 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
  calc
    ∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g3short
      ≤ ∑ t ∈ Finset.range (R₀ n),
          (componentMass compSet (compPred n) n t Comp.cq +
            (3 * ((shortDirections cutoff0).card : ℝ)) * (n : ℝ) ^ (-23 : ℝ)) :=
        Finset.sum_le_sum hround
    _ = (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.cq) +
          (R₀ n : ℝ) * ((3 * ((shortDirections cutoff0).card : ℝ)) * (n : ℝ) ^ (-23 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ bG3short n := add_le_add hcq le_rfl

/-- The explicit upper bound `bG3short n` vanishes as `n → ∞`. -/
theorem bG3short_tendsto_zero : Tendsto bG3short atTop (𝓝 0) := by
  have h1 := bCq_tendsto_zero
  have h2 := eventually_round_sum_power_tendsto_zero
    (C := 3 * ((shortDirections cutoff0).card : ℝ)) (A := 23)
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num [eta0])
  have hsum : Tendsto (fun n => bCq n + (R₀ n : ℝ) *
      ((3 * ((shortDirections cutoff0).card : ℝ)) * (n : ℝ) ^ (-23 : ℝ))) atTop (𝓝 0) := by
    simpa only [R₀, add_zero] using h1.add h2
  exact hsum

end Assembly

end NibbleG3shortAssembly
