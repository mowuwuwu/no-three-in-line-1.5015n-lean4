import NibbleG3DriftBudget

/-! One-bit flip bound and reference scale helpers for `medLineObservable` on medium
    directions `cutoff0 < directionSize d ≤ aStar0 n`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000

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
open NibbleG3Proxy NibbleG3Drift NibbleG3DriftBudget
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleG3BitExposure

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst UShort cShortGap

/-- Reference scale `max (|L ∩ rect m| / n, g3Floor n)` for a medium line. -/
noncomputable def medLineRef (n m : ℕ) (v d : Point) : ℝ :=
  let plan := certifiedPlan cutoff0 eta0 n
  max (((lineVertices (plan.grid ∩ plan.rectangle m) v d).card : ℝ) / plan.side) (g3Floor n)

theorem medLineRef_ge_floor (n m : ℕ) (v d : Point) :
    g3Floor n ≤ medLineRef n m v d :=
  le_max_right _ _

theorem medLineRef_nonneg (n m : ℕ) (v d : Point) :
    0 ≤ medLineRef n m v d :=
  (g3Floor_nonneg n).trans (medLineRef_ge_floor n m v d)

/-- Any primitive line through the `n × n` grid contains at most `n` grid points. -/
theorem lineVertices_grid_card_le_side {A n : ℕ} (v d : Point) (hd : d ∈ shortDirections A) :
    (lineVertices (RawNibbleTarget.grid n) v d).card ≤ n := by
  obtain ⟨_, hd_prim, hd_pos, _⟩ := shortDirection_data hd
  have h1 := PrimitiveLineHitting.line_grid_card_mul_step_lt v d n
    (lineVertices (RawNibbleTarget.grid n) v d) hd_prim
    (by simpa [PrimitiveLineHarmonic.step, directionSize] using hd_pos)
    (fun p hp => (RawNibbleTarget.mem_grid_iff n p).mp (Finset.mem_filter.mp hp).1)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have h1N : (lineVertices (RawNibbleTarget.grid n) v d).card * directionSize d <
      n + directionSize d := by
    have h1' : ((lineVertices (RawNibbleTarget.grid n) v d).card : ℤ) * (directionSize d : ℤ) <
        (n : ℤ) + (directionSize d : ℤ) := by
      simpa [PrimitiveLineHarmonic.step, directionSize] using h1
    omega
  by_contra! hgt
  have : (n + 1) * directionSize d ≤
      (lineVertices (RawNibbleTarget.grid n) v d).card * directionSize d :=
    Nat.mul_le_mul_right _ hgt
  nlinarith

theorem medLineRef_le_two {A n m : ℕ} (hn1 : 1 ≤ n) (v d : Point) (hd : d ∈ shortDirections A) :
    medLineRef n m v d ≤ 2 := by
  unfold medLineRef
  apply max_le
  · have hsub : lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
        (certifiedPlan cutoff0 eta0 n).rectangle m) v d ⊆
        lineVertices (RawNibbleTarget.grid n) v d := by
      intro u hu
      simp only [lineVertices, Finset.mem_filter, Finset.mem_inter] at hu ⊢
      exact ⟨certifiedPlan_grid_eq n ▸ hu.1.1, hu.2⟩
    have hcard : ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
        (certifiedPlan cutoff0 eta0 n).rectangle m) v d).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (lineVertices_grid_card_le_side v d hd)
    rw [certifiedPlan_side_eq n]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hdiv : ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
        (certifiedPlan cutoff0 eta0 n).rectangle m) v d).card : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr hcard
    linarith
  · unfold g3Floor
    have hle1 : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num [eta0])
    linarith

/-- Two primitive oriented directions (at any cutoffs `K₁, K₂`) determining the same
    line through `w ≠ z` must be equal. -/
theorem eq_of_mem_shortDirections_detFromLine_gen {K₁ K₂ : ℕ} {d d' w z : Point}
    (hd : d ∈ shortDirections K₁) (hd' : d' ∈ shortDirections K₂)
    (hwz : z ≠ w) (h1 : detFromLine w d z = 0) (h2 : detFromLine w d' z = 0) :
    d = d' := by
  obtain ⟨_, hprim, hor⟩ := mem_shortDirections_iff.mp hd
  obtain ⟨_, hprim', hor'⟩ := mem_shortDirections_iff.mp hd'
  have h1' : d.1 * (z.2 - w.2) = d.2 * (z.1 - w.1) := by unfold detFromLine at h1; linarith
  have h2' : d'.1 * (z.2 - w.2) = d'.2 * (z.1 - w.1) := by unfold detFromLine at h2; linarith
  have hcross : d.1 * d'.2 = d.2 * d'.1 := by
    have ha : (z.1 - w.1) * (d.1 * d'.2 - d.2 * d'.1) = 0 := by
      linear_combination d'.1 * h1' - d.1 * h2'
    have hb : (z.2 - w.2) * (d.1 * d'.2 - d.2 * d'.1) = 0 := by
      linear_combination d'.2 * h1' - d.2 * h2'
    rcases mul_eq_zero.mp ha with hzx | hc
    · rcases mul_eq_zero.mp hb with hzy | hc
      · exfalso; apply hwz; ext <;> omega
      · linarith
    · linarith
  have hnat_eq : d.1.natAbs = d'.1.natAbs ∧ d.2.natAbs = d'.2.natAbs := by
    have hmul : d.1.natAbs * d'.2.natAbs = d.2.natAbs * d'.1.natAbs := by
      have := congrArg Int.natAbs hcross
      simpa [Int.natAbs_mul] using this
    have hc1 : Nat.Coprime d.1.natAbs d.2.natAbs := hprim
    have hc2 : Nat.Coprime d'.1.natAbs d'.2.natAbs := hprim'
    have h1d : d.1.natAbs ∣ d'.1.natAbs := hc1.dvd_of_dvd_mul_left ⟨d'.2.natAbs, by linarith⟩
    have h2d : d'.1.natAbs ∣ d.1.natAbs := hc2.dvd_of_dvd_mul_left ⟨d.2.natAbs, by linarith⟩
    have hx : d.1.natAbs = d'.1.natAbs := Nat.dvd_antisymm h1d h2d
    have h3d : d.2.natAbs ∣ d'.2.natAbs := hc1.symm.dvd_of_dvd_mul_left ⟨d'.1.natAbs, by linarith⟩
    have h4d : d'.2.natAbs ∣ d.2.natAbs := hc2.symm.dvd_of_dvd_mul_left ⟨d.1.natAbs, by linarith⟩
    exact ⟨hx, Nat.dvd_antisymm h3d h4d⟩
  rcases hor with hx1 | rfl <;> rcases hor' with hx1' | rfl
  · have h1eq : d.1 = d'.1 := by omega
    have h2eq : d.2 = d'.2 := mul_left_cancel₀ (by omega : d.1 ≠ 0) (by rw [← h1eq] at hcross; linarith)
    exact Prod.ext h1eq h2eq
  · exfalso; simp at hnat_eq; omega
  · exfalso; simp at hnat_eq; omega
  · rfl

/-- On a vertex `w` that is `IsOpenExceptLine v d raw w` for a medium direction `d`
    (`cutoff0 < directionSize d`), every short direction `d' ∈ shortDirections cutoff0`
    has `(lineSupport raw w d').card < 2`. -/
theorem lineSupport_card_lt_two_of_isOpenExceptLine_med {A : ℕ} (raw : Finset Point)
    {v d w : Point} (hd : d ∈ shortDirections A) (hd_gt : cutoff0 < directionSize d)
    (hOpen : IsOpenExceptLine v d (raw : Set Point) w) (hvw : detFromLine v d w = 0)
    {d' : Point} (hd' : d' ∈ shortDirections cutoff0) :
    (lineSupport raw w d').card < 2 := by
  by_contra! hbad
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hbad)
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have ha_raw : a ∈ raw := (Finset.mem_erase.mp ha'.1).2
  have hb_raw : b ∈ raw := (Finset.mem_erase.mp hb'.1).2
  have haw : a ≠ w := (Finset.mem_erase.mp ha'.1).1
  obtain ⟨hsize', hprim', _⟩ := mem_shortDirections_iff.mp hd'
  have hdet_ab : det w a b = 0 := by
    have ha2 : d'.1 * (a.2 - w.2) - d'.2 * (a.1 - w.1) = 0 := ha'.2
    have hb2 : d'.1 * (b.2 - w.2) - d'.2 * (b.1 - w.1) = 0 := hb'.2
    have hd1 : d'.1 * det w a b = 0 := by
      unfold det
      linear_combination (a.1 - w.1) * hb2 - (b.1 - w.1) * ha2
    have hd2 : d'.2 * det w a b = 0 := by
      unfold det
      linear_combination (a.2 - w.2) * hb2 - (b.2 - w.2) * ha2
    by_contra hne
    have h01 : d'.1 = 0 := (mul_eq_zero.mp hd1).resolve_right hne
    have h02 : d'.2 = 0 := (mul_eq_zero.mp hd2).resolve_right hne
    rw [h01, h02] at hprim'
    simp at hprim'
  have hoff : detFromLine v d a ≠ 0 ∨ detFromLine v d b ≠ 0 := by
    left
    intro hav
    have hwa_d : detFromLine w d a = 0 := by unfold detFromLine at hvw hav ⊢; linarith
    have heq := eq_of_mem_shortDirections_detFromLine_gen hd hd' haw hwa_d ha'.2
    rw [heq] at hd_gt
    omega
  exact hOpen.2 a ha_raw b hb_raw hab hoff hdet_ab

theorem certifiedVertexCap_pos : 0 < certifiedVertexCap := by
  unfold certifiedVertexCap
  exact mul_pos zero_lt_two (pow_pos (zero_lt_one.trans_le one_le_shortFactorCap) _)

theorem certifiedHarmonicLower_pos : 0 < certifiedHarmonicLower := by
  unfold certifiedHarmonicLower
  exact inv_pos.mpr (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one UShort_nonneg) _)

/-- **One-bit flip bound for `medLineObservable`** (refined with `u ≠ w`):
    because `medLineGamma` at round `r + 1` is predictable from the round-`r` state
    (`medLineGamma_transition_succ`) and bounded in `[0, 1]`, flipping `z` affects
    only `w = z` when `z ∈ L`, and otherwise affects only vertices `w ∈ L` collinear
    with `z` along a short direction or a drawn witness `u ≠ w, z`. -/
theorem medLineObservable_flip_le_ne {n r m : ℕ} (hcut : cutoff0 ≤ n) (hrm : r < m)
    (st : State) (hreach : Reachable (sc₀ n) r 0 initial st)
    (v d : Point) (hd : d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d))
    (hlong_p : ∀ w, 0 < st.longSurvival w)
    (y : (sc₀ n).grid → Bool) (z : (sc₀ n).grid) :
    let plan := certifiedPlan cutoff0 eta0 n
    let s0 := transition (sc₀ n) r st (Function.update y z false)
    let s1 := transition (sc₀ n) r st (Function.update y z true)
    |medLineObservable plan (r + 1) m s1 v d -
      medLineObservable plan (r + 1) m s0 v d| ≤
      if z.val ∈ candidates (sc₀ n) r st then
        ∑ w ∈ lineVertices (plan.grid ∩ plan.rectangle m) v d,
          if IsOpenExceptLine v d (st.raw : Set Point) w then
            (certifiedVertexCap / ((plan.side : ℝ) * compensator (sc₀ n) (r + 1) s0 w)) *
              (if w = z.val then (1 : ℝ)
               else if detFromLine v d z.val ≠ 0 ∧
                  ((∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0) ∨
                   (∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0) ∨
                   (∃ u : (sc₀ n).grid, y u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
                      u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0))
               then 1 else 0)
          else 0
      else 0 := by
  intro plan s0 s1
  obtain ⟨hd_aStar, hd_gt⟩ := Finset.mem_filter.mp hd
  have hsc : schedule plan = sc₀ n := NibbleMedLineGamma.schedule_certifiedPlan_eq n
  have hlong_eq : ∀ w, s1.longSurvival w = s0.longSurvival w := fun _ => rfl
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
    have hinc_nn : ∀ j, 0 ≤ (sc₀ n).increment j := fun j => certifiedSchedule_increment_nonneg_all n j
    have hshort_nn : ∀ j u, 0 ≤ (sc₀ n).shortSurvival j u := fun j u => by
      rw [← hsc]; exact schedule_shortSurvival_nonneg plan j u
    have hgam_eq : medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode s1) (r + 1) =
        medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode s0) (r + 1) := by
      rw [medLineGamma_transition_succ (sc₀ n) (lineVertices plan.grid v d) r st
            (Function.update y z true) hreach,
          medLineGamma_transition_succ (sc₀ n) (lineVertices plan.grid v d) r st
            (Function.update y z false) hreach]
    have hgam_nn : 0 ≤ medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode s0) (r + 1) :=
      medLineGamma_nonneg (sc₀ n) (lineVertices plan.grid v d) (decode s0) (r + 1) hinc_nn hshort_nn
    have hgam_le1 : medLineGamma (sc₀ n) (lineVertices plan.grid v d) (decode s0) (r + 1) ≤ 1 :=
      medLineGamma_le_one (sc₀ n) (lineVertices plan.grid v d) (decode s0) (r + 1) hinc_nn hshort_nn
    have hside_nn : (0 : ℝ) ≤ plan.side := Nat.cast_nonneg _
    have hcomp_nn : ∀ w, 0 ≤ compensator (sc₀ n) (r + 1) s0 w := fun w => by
      unfold compensator
      rw [← hsc, schedule_shortSurvival_eq]
      exact mul_nonneg (shortWeight_pos plan (r + 1) w).le
        (transition_longSurvival_nonneg (sc₀ n) r st (fun u => (hlong_p u).le) _ w)
    unfold medLineObservable
    rw [hsc, hgam_eq, ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hgam_nn hside_nn),
      ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (div_nonneg hgam_nn hside_nn)).trans ?_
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
            fun d' hd' => lineSupport_card_lt_two_of_isOpenExceptLine_med s0.raw hd_aStar hd_gt ho0 hvw
              (Finset.mem_of_mem_erase hd')
          have hb0 := certified_vertexHarmonicExcept_bounds hcut hrm s0 w d hlt0
          have h0_nn : 0 ≤ vertexHarmonicExcept plan s0.raw (r + 1) m w d :=
            certifiedHarmonicLower_pos.le.trans hb0.1
          by_cases ho1 : IsOpenExceptLine v d (s1.raw : Set Point) w
          · have hlt1 : ∀ d' ∈ (shortDirections cutoff0).erase d, (lineSupport s1.raw w d').card < 2 :=
              fun d' hd' => lineSupport_card_lt_two_of_isOpenExceptLine_med s1.raw hd_aStar hd_gt ho1 hvw
                (Finset.mem_of_mem_erase hd')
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
          exact (mul_le_mul (div_le_div_of_nonneg_right hgam_le1 hside_nn) hterm_bound
            (abs_nonneg _) (div_nonneg zero_le_one hside_nn)).trans_eq (hid _ _ _)
        · rw [ite_eq_right hwz]
          by_cases hcond : detFromLine v d z.val ≠ 0 ∧
              ((∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0) ∨
               (∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0) ∨
               (∃ u : (sc₀ n).grid, y u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0))
          · rw [ite_eq_left hcond, mul_one]
            have hid : ∀ (C s c : ℝ), 1 / s * (C / c) = C / (s * c) := fun _ _ _ => by ring
            exact (mul_le_mul (div_le_div_of_nonneg_right hgam_le1 hside_nn) hterm_bound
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
                  · have hd_ne : d ≠ (0, 0) := (shortDirection_data hd_aStar).2.2.2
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
                  · have hd_ne : d ≠ (0, 0) := (shortDirection_data hd_aStar).2.2.2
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
              rw [certifiedPlan_cutoff n, shortDirections_erase_of_gt hd_gt]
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
                      have heq_d := eq_of_mem_shortDirections_detFromLine_gen hd_aStar hd' huw hwz_d hud'
                      rw [heq_d] at hd_gt
                      obtain ⟨hsize', _, _⟩ := mem_shortDirections_iff.mp hd'
                      omega
                    · exact hcond ⟨hz_on, Or.inl ⟨d', hd', hud'⟩⟩
                  · exact ⟨⟨huw, hu0⟩, hud'⟩
                · rintro ⟨⟨huw, hu0⟩, hud'⟩
                  exact ⟨⟨huw, Or.inr hu0⟩, hud'⟩
              rw [hls_eq]
            rw [ite_eq_left ho1, ite_eq_left ho0, hvh_eq, hcomp_eq w, sub_self, abs_zero, mul_zero]
      · have ho1 : ¬ IsOpenExceptLine v d (s1.raw : Set Point) w := fun h1 => by
          apply ho0
          refine ⟨fun h => h1.1 (hs0_sub_s1 h), fun a ha b hb hab hdet =>
            h1.2 a (hs0_sub_s1 ha) b (hs0_sub_s1 hb) hab hdet⟩
        rw [ite_eq_right ho1, ite_eq_right ho0, sub_self, abs_zero, mul_zero]
        exact mul_nonneg (div_nonneg certifiedVertexCap_pos.le (mul_nonneg hside_nn (hcomp_nn w)))
          (by split_ifs <;> norm_num)
    · rw [ite_eq_right ho_st]
      have ho0 : ¬ IsOpenExceptLine v d (s0.raw : Set Point) w := fun h0 => by
        apply ho_st
        refine ⟨fun h => h0.1 (hst_sub_s0 h), fun a ha b hb hab hdet =>
          h0.2 a (hst_sub_s0 ha) b (hst_sub_s0 hb) hab hdet⟩
      have ho1 : ¬ IsOpenExceptLine v d (s1.raw : Set Point) w := fun h1 => by
        apply ho_st
        refine ⟨fun h => h1.1 (hs0_sub_s1 (hst_sub_s0 h)), fun a ha b hb hab hdet =>
          h1.2 a (hs0_sub_s1 (hst_sub_s0 ha)) b (hs0_sub_s1 (hst_sub_s0 hb)) hab hdet⟩
      rw [ite_eq_right ho1, ite_eq_right ho0, sub_self, abs_zero, mul_zero]
  · rw [ite_eq_right hzC]
    have hdrawn : drawn (sc₀ n) r st (liftBits (sc₀ n).grid (Function.update y z true)) =
        drawn (sc₀ n) r st (liftBits (sc₀ n).grid (Function.update y z false)) := by
      ext u
      simp only [drawn, Finset.mem_filter]
      constructor <;> rintro ⟨huC, huB⟩ <;> refine ⟨huC, ?_⟩ <;>
        (have huz : u ≠ z.val := fun h => hzC (h ▸ huC);
         have huG : u ∈ (sc₀ n).grid := ((mem_candidates_iff _ _ _ _).mp huC).1;
         rw [liftBits, dite_eq_left huG] at huB ⊢;
         have hne : (⟨u, huG⟩ : (sc₀ n).grid) ≠ z := fun h => huz (congrArg Subtype.val h);
         rw [Function.update_of_ne hne] at huB ⊢; exact huB)
    have htr : s1 = s0 := by
      dsimp only [s1, s0, transition, advance]
      rw [hdrawn]
    rw [htr, sub_self, abs_zero]

end NibbleG3BitExposure
