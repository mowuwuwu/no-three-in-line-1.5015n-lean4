import NibbleQlongDrift
import NibbleG3shortBitExposure

/-! Part 2 (`LongPairFlipBound` + `FutureLongLineException` + `SameRoundEvent2Exception` +
    `QlongFreedmanRates`) of the unconditional `Comp.qlong` closure via bit-exposure
    Freedman concentration. -/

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
open NibbleG3shortBitExposure NibbleQlongDrift
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleQlongBitExposure

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

private theorem certifiedPlan_cutoff (n : ℕ) : (certifiedPlan cutoff0 eta0 n).cutoff = cutoff0 := rfl

private theorem certifiedVertexCap_nonneg : 0 ≤ certifiedVertexCap := by
  unfold certifiedVertexCap
  exact mul_nonneg zero_le_two (pow_nonneg (zero_le_one.trans one_le_shortFactorCap) _)

private theorem certifiedHarmonicLower_nonneg : 0 ≤ certifiedHarmonicLower :=
  certifiedHarmonicLower_pos.le

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst
attribute [local irreducible] qlongAConst qlongBConst qlongStepConst
attribute [local irreducible] compStepRatio wMaxConst

section LongPairFlipBound

/-- Symmetric influence predicate for flipping bit `z` in round `r` on a vertex `w`:
either `w = z.val`, or `z.val` lies on a short line through `w`, or `z.val` is collinear
with `w` and an existing raw point `u ∈ st.raw`, or `z.val` is collinear with `w` and a
same-round drawn candidate `u ≠ z`. -/
def vertexAffected (n r : ℕ) (st : State) (y : (sc₀ n).grid → Bool)
    (z : (sc₀ n).grid) (w : Point) : Prop :=
  w = z.val ∨
  (∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0) ∨
  (∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0) ∨
  (∃ u : (sc₀ n).grid, y u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0)

private theorem transition_raw_update_of_mem_qlong (sc : Schedule) (r : ℕ) (st : State)
    (y : sc.grid → Bool) (z : sc.grid) (hz : z.val ∈ candidates sc r st) :
    (transition sc r st (Function.update y z true)).raw =
      insert z.val (transition sc r st (Function.update y z false)).raw := by
  ext u
  simp only [transition, advance, Finset.mem_union, Finset.mem_insert, drawn, Finset.mem_filter]
  by_cases huz : u = z.val
  · subst huz
    simp only [true_or, iff_true]
    right
    refine ⟨hz, ?_⟩
    have hzG : z.val ∈ sc.grid := z.2
    rw [liftBits, dif_pos hzG]
    have hsub : (⟨z.val, hzG⟩ : sc.grid) = z := Subtype.ext rfl
    rw [hsub, Function.update_self]
  · constructor
    · rintro (h | ⟨huC, huB⟩)
      · exact Or.inr (Or.inl h)
      · right; right
        refine ⟨huC, ?_⟩
        have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
        rw [liftBits, dif_pos huG] at huB ⊢
        have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
        rwa [Function.update_of_ne hne] at huB ⊢
    · rintro (h | h | ⟨huC, huB⟩)
      · exact absurd h huz
      · exact Or.inl h
      · right
        refine ⟨huC, ?_⟩
        have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
        rw [liftBits, dif_pos huG] at huB ⊢
        have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
        rwa [Function.update_of_ne hne] at huB ⊢

private theorem transition_eq_update_of_not_mem_qlong (sc : Schedule) (r : ℕ) (st : State)
    (y : sc.grid → Bool) (z : sc.grid) (hz : z.val ∉ candidates sc r st) :
    transition sc r st (Function.update y z true) =
      transition sc r st (Function.update y z false) := by
  have hdrawn : drawn sc r st (liftBits sc.grid (Function.update y z true)) =
      drawn sc r st (liftBits sc.grid (Function.update y z false)) := by
    ext u
    simp only [drawn, Finset.mem_filter]
    constructor
    · rintro ⟨huC, huB⟩
      refine ⟨huC, ?_⟩
      have huz : u ≠ z.val := fun h => hz (h ▸ huC)
      have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
      rw [liftBits, dif_pos huG] at huB ⊢
      have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
      rwa [Function.update_of_ne hne] at huB ⊢
    · rintro ⟨huC, huB⟩
      refine ⟨huC, ?_⟩
      have huz : u ≠ z.val := fun h => hz (h ▸ huC)
      have huG : u ∈ sc.grid := ((mem_candidates_iff _ _ _ _).mp huC).1
      rw [liftBits, dif_pos huG] at huB ⊢
      have hne : (⟨u, huG⟩ : sc.grid) ≠ z := fun h => huz (congrArg Subtype.val h)
      rwa [Function.update_of_ne hne] at huB ⊢
  dsimp only [transition, advance]
  rw [hdrawn]

private theorem transition_longSurvival_eq_qlong (sc : Schedule) (r : ℕ) (st : State)
    (y₁ y₂ : sc.grid → Bool) :
    (transition sc r st y₁).longSurvival = (transition sc r st y₂).longSurvival := rfl

private theorem isOpen_and_harmonic_preserved_of_not_vertexAffected
    {n r h : ℕ} {st : State} {y : (sc₀ n).grid → Bool} {z : (sc₀ n).grid}
    (hzC : z.val ∈ candidates (sc₀ n) r st) {w : Point}
    (ho0 : OpenFlipWitness.IsOpen ((transition (sc₀ n) r st (Function.update y z false)).raw : Set Point) w)
    (hna : ¬ vertexAffected n r st y z w) :
    OpenFlipWitness.IsOpen ((transition (sc₀ n) r st (Function.update y z true)).raw : Set Point) w ∧
      vertexHarmonic (certifiedPlan cutoff0 eta0 n)
        (transition (sc₀ n) r st (Function.update y z true)).raw (r + 1) h w =
      vertexHarmonic (certifiedPlan cutoff0 eta0 n)
        (transition (sc₀ n) r st (Function.update y z false)).raw (r + 1) h w := by
  let s1 := transition (sc₀ n) r st (Function.update y z true)
  let s0 := transition (sc₀ n) r st (Function.update y z false)
  have hs1_raw : s1.raw = insert z.val s0.raw :=
    transition_raw_update_of_mem_qlong (sc₀ n) r st y z hzC
  have hwz : w ≠ z.val := fun h => hna (Or.inl h)
  have ho1 : OpenFlipWitness.IsOpen (s1.raw : Set Point) w := by
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_coe, hs1_raw, Finset.mem_insert]
      rintro (h | h)
      · exact hwz h
      · exact ho0.1 h
    · intro a ha b hb hab hdet
      rw [Finset.mem_coe, hs1_raw, Finset.mem_insert] at ha hb
      have hno_hit : ∀ u ∈ s0.raw, u ≠ z.val → det w z.val u ≠ 0 := by
        intro u hu huz hdet_u
        have huw : u ≠ w := fun h => ho0.1 (h ▸ hu)
        apply hna
        right; right
        simp only [s0, transition, advance, Finset.mem_union, drawn, Finset.mem_filter] at hu
        rcases hu with hu_st | ⟨huC, huB⟩
        · exact Or.inl ⟨u, hu_st, huw, huz, hdet_u⟩
        · right
          have huG : u ∈ (sc₀ n).grid := ((mem_candidates_iff _ _ _ _).mp huC).1
          rw [liftBits, dif_pos huG] at huB
          have hne : (⟨u, huG⟩ : (sc₀ n).grid) ≠ z := fun h => huz (congrArg Subtype.val h)
          rw [Function.update_of_ne hne] at huB
          exact ⟨⟨u, huG⟩, huB, huC, huw, hne, hdet_u⟩
      rcases ha with rfl | ha0 <;> rcases hb with rfl | hb0
      · exact absurd rfl hab
      · exact absurd hdet (hno_hit b hb0 hab.symm)
      · exact absurd (show det w z.val a = 0 by unfold det at hdet ⊢; linarith) (hno_hit a ha0 hab)
      · exact ho0.2 a ha0 b hb0 hab hdet
  have hvh : vertexHarmonic (certifiedPlan cutoff0 eta0 n) s1.raw (r + 1) h w =
      vertexHarmonic (certifiedPlan cutoff0 eta0 n) s0.raw (r + 1) h w := by
    unfold vertexHarmonic phiProduct
    rw [certifiedPlan_cutoff n]
    refine Finset.prod_congr rfl fun d' hd' => ?_
    have hls : lineSupport s1.raw w d' = lineSupport s0.raw w d' := by
      ext u
      simp only [lineSupport, lineVertices, Finset.mem_filter, Finset.mem_erase, hs1_raw,
        Finset.mem_insert]
      constructor
      · rintro ⟨⟨huw, hu1⟩, hud'⟩
        rcases hu1 with hu_eq | hu0
        · rw [hu_eq] at hud'
          exact absurd (Or.inr (Or.inl ⟨d', hd', hud'⟩)) hna
        · exact ⟨⟨huw, hu0⟩, hud'⟩
      · rintro ⟨⟨huw, hu0⟩, hud'⟩
        exact ⟨⟨huw, Or.inr hu0⟩, hud'⟩
    dsimp only
    rw [hls]
  exact ⟨ho1, hvh⟩

/-- **Single-bit flip bound for `longPairObservable`.**
Flipping bit `z` in round `r` perturbs `longPairObservable n t v i j h₂ (r + 1)` only
through pairs `(p.1, p.2)` that are open in `st.raw` and have at least one endpoint
satisfying `vertexAffected n r st y z`. -/
theorem longPairObservable_flip_le {n t r h₂ : ℕ} (hcut : cutoff0 ≤ n)
    (hrt : r + 1 ≤ t) (hth : t ≤ h₂) (v : Point) (i j : ℕ)
    (st : State) (hlong_p : ∀ u, 0 < st.longSurvival u)
    (y : (sc₀ n).grid → Bool) (z : (sc₀ n).grid) :
    |longPairObservable n t v i j h₂ (r + 1) (transition (sc₀ n) r st (Function.update y z true)) -
      longPairObservable n t v i j h₂ (r + 1) (transition (sc₀ n) r st (Function.update y z false))| ≤
      if z.val ∈ candidates (sc₀ n) r st then
        ∑ d ∈ (shortDirections n).filter (fun d => aStar0 n < directionSize d),
          ∑ p ∈ roundLinePairs (certifiedPlan cutoff0 eta0 n) v d i j,
            if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 then
              (certifiedVertexCap ^ 2 / (((certifiedPlan cutoff0 eta0 n).side : ℝ) ^ 2 *
                compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st (Function.update y z false)) p.1 *
                compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st (Function.update y z false)) p.2)) *
              ((if vertexAffected n r st y z p.1 then (1 : ℝ) else 0) +
               (if vertexAffected n r st y z p.2 then (1 : ℝ) else 0))
            else 0
      else 0 := by
  let plan := certifiedPlan cutoff0 eta0 n
  let s1 := transition (sc₀ n) r st (Function.update y z true)
  let s0 := transition (sc₀ n) r st (Function.update y z false)
  change |longPairObservable n t v i j h₂ (r + 1) s1 -
      longPairObservable n t v i j h₂ (r + 1) s0| ≤ _
  by_cases hzC : z.val ∈ candidates (sc₀ n) r st
  · rw [ite_eq_left hzC]
    have hsc : schedule plan = sc₀ n := NibbleMedLineGamma.schedule_certifiedPlan_eq n
    have hcomp_eq : ∀ w, compensator (sc₀ n) (r + 1) s1 w = compensator (sc₀ n) (r + 1) s0 w := by
      intro w; unfold compensator; rw [transition_longSurvival_eq_qlong]
    have hs1_raw : s1.raw = insert z.val s0.raw :=
      transition_raw_update_of_mem_qlong (sc₀ n) r st y z hzC
    have hst_sub_s0 : st.raw ⊆ s0.raw := fun _ hu => Finset.mem_union_left _ hu
    have hs0_sub_s1 : s0.raw ⊆ s1.raw := by rw [hs1_raw]; exact Finset.subset_insert _ _
    have hcomp_nn : ∀ w, 0 ≤ compensator (sc₀ n) (r + 1) s0 w := fun w => by
      unfold compensator
      rw [← hsc, schedule_shortSurvival_eq]
      exact mul_nonneg (shortWeight_pos plan (r + 1) w).le
        (transition_longSurvival_nonneg (sc₀ n) r st (fun u => (hlong_p u).le) _ w)
    have hden_nn : ∀ p : Point × Point,
        0 ≤ (plan.side : ℝ) ^ 2 * compensator (sc₀ n) (r + 1) s0 p.1 *
          compensator (sc₀ n) (r + 1) s0 p.2 := fun p =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (hcomp_nn p.1)) (hcomp_nn p.2)
    have hrewrite : ∀ s : State,
        longPairObservable n t v i j h₂ (r + 1) s =
          ∑ d ∈ (shortDirections n).filter (fun d => aStar0 n < directionSize d),
            ∑ p ∈ roundLinePairs plan v d i j,
              if OpenFlipWitness.IsOpen (s.raw : Set Point) p.1 ∧
                  OpenFlipWitness.IsOpen (s.raw : Set Point) p.2 then
                vertexHarmonic plan s.raw (r + 1) t p.1 *
                  vertexHarmonic plan s.raw (r + 1) h₂ p.2 /
                  ((plan.side : ℝ) ^ 2 * compensator (sc₀ n) (r + 1) s p.1 *
                    compensator (sc₀ n) (r + 1) s p.2)
              else 0 := by
      intro s
      unfold longPairObservable twoHorizonLongWeight
      rw [certifiedPlan_side_eq n, hsc]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_filter]
    rw [hrewrite s1, hrewrite s0, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    by_cases ho_st : OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
        OpenFlipWitness.IsOpen (st.raw : Set Point) p.2
    · rw [ite_eq_left ho_st]
      by_cases ho0 : OpenFlipWitness.IsOpen (s0.raw : Set Point) p.1 ∧
          OpenFlipWitness.IsOpen (s0.raw : Set Point) p.2
      · by_cases haff : vertexAffected n r st y z p.1 ∨ vertexAffected n r st y z p.2
        · have hind_ge1 : (1 : ℝ) ≤ (if vertexAffected n r st y z p.1 then (1 : ℝ) else 0) +
              (if vertexAffected n r st y z p.2 then (1 : ℝ) else 0) := by
            rcases haff with h1 | h2
            · rw [ite_eq_left h1]; split_ifs <;> norm_num
            · rw [ite_eq_left h2]; split_ifs <;> norm_num
          have hb0_1 := certified_vertexHarmonic_bounds hcut hrt s0 p.1 ho0.1
          have hb0_2 := certified_vertexHarmonic_bounds hcut (hrt.trans hth) s0 p.2 ho0.2
          have hv0_1_nn : 0 ≤ vertexHarmonic plan s0.raw (r + 1) t p.1 :=
            certifiedHarmonicLower_nonneg.trans hb0_1.1
          have hv0_2_nn : 0 ≤ vertexHarmonic plan s0.raw (r + 1) h₂ p.2 :=
            certifiedHarmonicLower_nonneg.trans hb0_2.1
          have hprod0_nn : 0 ≤ vertexHarmonic plan s0.raw (r + 1) t p.1 *
              vertexHarmonic plan s0.raw (r + 1) h₂ p.2 := mul_nonneg hv0_1_nn hv0_2_nn
          have hprod0_le : vertexHarmonic plan s0.raw (r + 1) t p.1 *
              vertexHarmonic plan s0.raw (r + 1) h₂ p.2 ≤ certifiedVertexCap ^ 2 := by
            rw [sq]
            exact mul_le_mul hb0_1.2 hb0_2.2 hv0_2_nn certifiedVertexCap_nonneg
          have hdiff_le :
              |(if OpenFlipWitness.IsOpen (s1.raw : Set Point) p.1 ∧
                    OpenFlipWitness.IsOpen (s1.raw : Set Point) p.2 then
                  vertexHarmonic plan s1.raw (r + 1) t p.1 *
                    vertexHarmonic plan s1.raw (r + 1) h₂ p.2 /
                    ((plan.side : ℝ) ^ 2 * compensator (sc₀ n) (r + 1) s1 p.1 *
                      compensator (sc₀ n) (r + 1) s1 p.2)
                else 0) -
                (if OpenFlipWitness.IsOpen (s0.raw : Set Point) p.1 ∧
                    OpenFlipWitness.IsOpen (s0.raw : Set Point) p.2 then
                  vertexHarmonic plan s0.raw (r + 1) t p.1 *
                    vertexHarmonic plan s0.raw (r + 1) h₂ p.2 /
                    ((plan.side : ℝ) ^ 2 * compensator (sc₀ n) (r + 1) s0 p.1 *
                      compensator (sc₀ n) (r + 1) s0 p.2)
                else 0)| ≤
              certifiedVertexCap ^ 2 / ((plan.side : ℝ) ^ 2 *
                compensator (sc₀ n) (r + 1) s0 p.1 * compensator (sc₀ n) (r + 1) s0 p.2) := by
            rw [hcomp_eq p.1, hcomp_eq p.2, ite_eq_left ho0]
            by_cases ho1 : OpenFlipWitness.IsOpen (s1.raw : Set Point) p.1 ∧
                OpenFlipWitness.IsOpen (s1.raw : Set Point) p.2
            · rw [ite_eq_left ho1, ← sub_div, abs_div, abs_of_nonneg (hden_nn p)]
              refine div_le_div_of_nonneg_right ?_ (hden_nn p)
              have hb1_1 := certified_vertexHarmonic_bounds hcut hrt s1 p.1 ho1.1
              have hb1_2 := certified_vertexHarmonic_bounds hcut (hrt.trans hth) s1 p.2 ho1.2
              have hv1_1_nn : 0 ≤ vertexHarmonic plan s1.raw (r + 1) t p.1 :=
                certifiedHarmonicLower_nonneg.trans hb1_1.1
              have hv1_2_nn : 0 ≤ vertexHarmonic plan s1.raw (r + 1) h₂ p.2 :=
                certifiedHarmonicLower_nonneg.trans hb1_2.1
              have hprod1_nn : 0 ≤ vertexHarmonic plan s1.raw (r + 1) t p.1 *
                  vertexHarmonic plan s1.raw (r + 1) h₂ p.2 := mul_nonneg hv1_1_nn hv1_2_nn
              have hprod1_le : vertexHarmonic plan s1.raw (r + 1) t p.1 *
                  vertexHarmonic plan s1.raw (r + 1) h₂ p.2 ≤ certifiedVertexCap ^ 2 := by
                rw [sq]
                exact mul_le_mul hb1_1.2 hb1_2.2 hv1_2_nn certifiedVertexCap_nonneg
              rw [abs_le]
              exact ⟨by linarith only [hprod0_le, hprod1_nn], by linarith only [hprod1_le, hprod0_nn]⟩
            · rw [ite_eq_right ho1, zero_sub, abs_neg,
                abs_of_nonneg (div_nonneg hprod0_nn (hden_nn p))]
              exact div_le_div_of_nonneg_right hprod0_le (hden_nn p)
          have hfrac_nn : 0 ≤ certifiedVertexCap ^ 2 / ((plan.side : ℝ) ^ 2 *
              compensator (sc₀ n) (r + 1) s0 p.1 * compensator (sc₀ n) (r + 1) s0 p.2) :=
            div_nonneg (sq_nonneg _) (hden_nn p)
          exact hdiff_le.trans (by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hind_ge1 hfrac_nn)
        · push_neg at haff
          obtain ⟨hna1, hna2⟩ := haff
          obtain ⟨ho1_1, hvh1⟩ := isOpen_and_harmonic_preserved_of_not_vertexAffected
            (h := t) hzC ho0.1 hna1
          obtain ⟨ho1_2, hvh2⟩ := isOpen_and_harmonic_preserved_of_not_vertexAffected
            (h := h₂) hzC ho0.2 hna2
          have ho1 : OpenFlipWitness.IsOpen (s1.raw : Set Point) p.1 ∧
              OpenFlipWitness.IsOpen (s1.raw : Set Point) p.2 := ⟨ho1_1, ho1_2⟩
          rw [ite_eq_left ho1, ite_eq_left ho0, hvh1, hvh2, hcomp_eq p.1, hcomp_eq p.2,
            sub_self, abs_zero, ite_eq_right hna1, ite_eq_right hna2, add_zero, mul_zero]
      · have ho1 : ¬ (OpenFlipWitness.IsOpen (s1.raw : Set Point) p.1 ∧
            OpenFlipWitness.IsOpen (s1.raw : Set Point) p.2) := fun h1 =>
          ho0 ⟨⟨fun h => h1.1.1 (hs0_sub_s1 h), fun a ha b hb hab hdet =>
                h1.1.2 a (hs0_sub_s1 ha) b (hs0_sub_s1 hb) hab hdet⟩,
               ⟨fun h => h1.2.1 (hs0_sub_s1 h), fun a ha b hb hab hdet =>
                h1.2.2 a (hs0_sub_s1 ha) b (hs0_sub_s1 hb) hab hdet⟩⟩
        rw [ite_eq_right ho1, ite_eq_right ho0, sub_self, abs_zero]
        exact mul_nonneg (div_nonneg (sq_nonneg _) (hden_nn p))
          (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
    · rw [ite_eq_right ho_st]
      have ho0 : ¬ (OpenFlipWitness.IsOpen (s0.raw : Set Point) p.1 ∧
          OpenFlipWitness.IsOpen (s0.raw : Set Point) p.2) := fun h0 =>
        ho_st ⟨⟨fun h => h0.1.1 (hst_sub_s0 h), fun a ha b hb hab hdet =>
                h0.1.2 a (hst_sub_s0 ha) b (hst_sub_s0 hb) hab hdet⟩,
               ⟨fun h => h0.2.1 (hst_sub_s0 h), fun a ha b hb hab hdet =>
                h0.2.2 a (hst_sub_s0 ha) b (hst_sub_s0 hb) hab hdet⟩⟩
      have ho1 : ¬ (OpenFlipWitness.IsOpen (s1.raw : Set Point) p.1 ∧
          OpenFlipWitness.IsOpen (s1.raw : Set Point) p.2) := fun h1 =>
        ho_st ⟨⟨fun h => h1.1.1 (hs0_sub_s1 (hst_sub_s0 h)), fun a ha b hb hab hdet =>
                h1.1.2 a (hs0_sub_s1 (hst_sub_s0 ha)) b (hs0_sub_s1 (hst_sub_s0 hb)) hab hdet⟩,
               ⟨fun h => h1.2.1 (hs0_sub_s1 (hst_sub_s0 h)), fun a ha b hb hab hdet =>
                h1.2.2 a (hs0_sub_s1 (hst_sub_s0 ha)) b (hs0_sub_s1 (hst_sub_s0 hb)) hab hdet⟩⟩
      rw [ite_eq_right ho1, ite_eq_right ho0, sub_self, abs_zero]
  · rw [ite_eq_right hzC]
    have htr : s1 = s0 := transition_eq_update_of_not_mem_qlong (sc₀ n) r st y z hzC
    rw [htr, sub_self, abs_zero]

end LongPairFlipBound

section FutureLongLineException

/-- Open-vertex inverse-compensator weight along `B ∩ (sc₀ n).rectangle m` at round `q`.
Unlike `hittingWeight` (which restricts to `(sc₀ n).rectangle q`), this supports future
rectangles `m ≥ q`. -/
noncomputable def futureLineWeight (n q : ℕ) (st : State) (m : ℕ) (B : Finset Point) : ℝ :=
  ∑ x ∈ B ∩ (sc₀ n).rectangle m,
    if OpenFlipWitness.IsOpen (st.raw : Set Point) x then
      1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) q st x)
    else 0

private theorem expectationFrom_run_decode_const (sc : Schedule) (f : State → ℝ)
    (q : ℕ) :
    ∀ (d k : ℕ) (st : State), q ≤ k →
      expectationFrom sc (fun out => f (run sc (decode out) q)) d k st =
        f (run sc (decode st) q) := by
  intro d
  induction d with
  | zero =>
    intro k st _
    rfl
  | succ d ih =>
    intro k st hqk
    simp only [expectationFrom]
    have hterm : ∀ bits : sc.grid → Bool,
        expectationFrom sc (fun out => f (run sc (decode out) q)) d (k + 1)
          (transition sc k st bits) = f (run sc (decode st) q) := by
      intro bits
      rw [ih (k + 1) (transition sc k st bits) (Nat.le_succ_of_le hqk)]
      rw [run_decode_transition_eq_of_le sc k st bits hqk]
    simp_rw [hterm]
    have hsum1 : (∑ bits : sc.grid → Bool, roundLaw sc k st bits) = 1 := by
      simpa [expectationFrom] using expectationFrom_one sc 1 k st
    rw [← Finset.sum_mul, hsum1, one_mul]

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

/-- Expectation of a prefix-measurable observable `out ↦ f (run sc (decode out) q)` at
horizon `t ≥ q` equals the expectation of `f` at horizon `q`. -/
theorem expectationFrom_run_decode_eq (sc : Schedule) (f : State → ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    {q t : ℕ} (hqt : q ≤ t) :
    expectationFrom sc (fun out => f (run sc (decode out) q)) t 0 initial =
      expectationFrom sc f q 0 initial := by
  have ht_eq : t = q + (t - q) := by omega
  rw [ht_eq, expectationFrom_split_steps]
  have hinner : ∀ s : State,
      expectationFrom sc (fun out => f (run sc (decode out) q)) (t - q) (0 + q) s =
        f (run sc (decode s) q) := fun s =>
    expectationFrom_run_decode_const sc f q (t - q) (0 + q) s (by omega)
  simp_rw [hinner]
  refine expectationFrom_congr_reachable sc _ _ q 0 initial
    (fun r _ _ => hinc r) (fun r _ _ v => hshort r v) (fun _ => zero_le_one) ?_
  intro out hreach
  rw [reachable_replay sc q out hreach]

/-- Single-check stopped tail bound for `futureLineWeight` on any future rectangle `m ≥ q`
(`q < R₀ n`, `m < R₀ n`), discharging `hcap`, `hinv_le`, and `hoverlap` via
`certified_general_hoverlap g2LineOrder`. -/
theorem futureLineWeight_single_check_stopped_tail :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ q < R₀ n, ∀ m : ℕ, q ≤ m → m < R₀ n →
        ∀ pq ∈ NibbleConcreteG2Closure.g2Checks n, aStar0 n < stepSize pq.1 pq.2 →
          expectationFrom (sc₀ n) (fun out =>
              if GoodPrefix (sc₀ n) (P n) q out ∧
                  (n : ℝ) ^ (-(eta0 / 8)) <
                    futureLineWeight n q out m (NibbleConcreteG2Closure.g2Line n pq)
              then (1 : ℝ) else 0) q 0 initial ≤
            C * (n : ℝ) ^ (-25 : ℝ) := by
  obtain ⟨c_short, hc_pos, _, hShort⟩ := eventually_certifiedSchedule_shortSurvival_lower
  obtain ⟨C_E, hCE_nn, hov⟩ := certified_general_hoverlap g2LineOrder
  let M0 : ℝ := max (2 * c_short⁻¹) 1
  let C_g2 : ℝ := (g2LineOrder : ℝ) ^ g2LineOrder * M0 ^ g2LineOrder
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_nn : 0 ≤ C_g2 * Real.exp C_E := by positivity
  have hlim0 : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ (-(eta0 / 8))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_natCast_rpow_neg_atTop (show (0 : ℝ) < eta0 / 8 by unfold eta0; norm_num)).const_mul 2
  refine ⟨C_g2 * Real.exp C_E, hC_nn, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), certifiedSchedule_setup cutoff0 eta0, hShort, hov,
    sampling_le_half_of_reachable_goodBefore, hlim0.eventually_le_const zero_lt_one] with
    n hn1 hsetup hshort_low hOV hcap_good hsmall0
  obtain ⟨_, _, hinc, hshort_nn⟩ := hsetup
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnR_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hside_eq : (sc₀ n).side = n := sc₀_side_eq n
  have hside_pos : 0 < (sc₀ n).side := by rw [hside_eq]; exact hn_pos
  intro q hq m hqm hmR pq hpq hstep
  cases q with
  | zero =>
    have h0 : futureLineWeight n 0 initial m (NibbleConcreteG2Closure.g2Line n pq) ≤
        (n : ℝ) ^ (-(eta0 / 8)) := by
      unfold futureLineWeight
      have hterm : ∀ x ∈ NibbleConcreteG2Closure.g2Line n pq ∩ (sc₀ n).rectangle m,
          (if OpenFlipWitness.IsOpen (initial.raw : Set Point) x then
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial x) else 0) ≤
          1 / (n : ℝ) := by
        intro x _
        have hc : compensator (sc₀ n) 0 initial x = 1 := by
          rw [show sc₀ n = schedule (certifiedPlan cutoff0 eta0 n) from
            (NibbleMedLineGamma.schedule_certifiedPlan_eq n).symm]
          simp [compensator, initial, schedule, shortWeight_initial]
        rw [hc, mul_one, hside_eq]
        split_ifs
        · exact le_rfl
        · exact div_nonneg zero_le_one hnR_pos.le
      have hcard_le : ((NibbleConcreteG2Closure.g2Line n pq ∩ (sc₀ n).rectangle m).card : ℝ) ≤
          2 * (n : ℝ) ^ (1 - eta0 / 4) := by
        have hsub : ((NibbleConcreteG2Closure.g2Line n pq ∩ (sc₀ n).rectangle m).card : ℝ) ≤
            ((NibbleConcreteG2Closure.g2Line n pq).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_left
        exact hsub.trans (g2line_card_le_of_aStar0_lt hn1 hstep)
      calc
        (∑ x ∈ NibbleConcreteG2Closure.g2Line n pq ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (initial.raw : Set Point) x then
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial x) else 0)
          ≤ ∑ _x ∈ NibbleConcreteG2Closure.g2Line n pq ∩ (sc₀ n).rectangle m, (1 / (n : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((NibbleConcreteG2Closure.g2Line n pq ∩ (sc₀ n).rectangle m).card : ℝ) / (n : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (2 * (n : ℝ) ^ (1 - eta0 / 4)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hcard_le hnR_pos.le
        _ = (2 * (n : ℝ) ^ (-(eta0 / 8))) * (n : ℝ) ^ (-(eta0 / 8)) := by
            have hpow_div : (n : ℝ) ^ (1 - eta0 / 4) / (n : ℝ) = (n : ℝ) ^ (-(eta0 / 4)) := by
              calc
                (n : ℝ) ^ (1 - eta0 / 4) / (n : ℝ)
                  = (n : ℝ) ^ (1 - eta0 / 4) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = (n : ℝ) ^ ((1 - eta0 / 4) - 1) := (Real.rpow_sub hnR_pos _ _).symm
                _ = (n : ℝ) ^ (-(eta0 / 4)) := by ring_nf
            rw [mul_div_assoc, hpow_div, mul_assoc, ← Real.rpow_add hnR_pos]
            congr 2; ring
        _ ≤ 1 * (n : ℝ) ^ (-(eta0 / 8)) :=
            mul_le_mul_of_nonneg_right hsmall0 (Real.rpow_nonneg hnR_pos.le _)
        _ = (n : ℝ) ^ (-(eta0 / 8)) := one_mul _
    simp only [expectationFrom]
    rw [ite_eq_right (fun h => not_lt_of_ge h0 h.2)]
    exact mul_nonneg hC_nn (Real.rpow_nonneg hnR_pos.le _)
  | succ q' =>
    have hq'R : q' < R₀ n := Nat.lt_of_succ_lt hq
    obtain ⟨E_bound, hE_sum, hE_ov⟩ := hOV q' hq'R
    let B := NibbleConcreteG2Closure.g2Line n pq
    let B_rect := B ∩ (sc₀ n).rectangle m
    let active : ℕ → State → Prop := fun r s =>
      r ≤ q' + 1 ∧ goodBefore (sc₀ n) (P n) (q' + 1) r s ∧ (r = q' + 1 → P n (q' + 1) s)
    have hactive_mono : ∀ r s bits, active (r + 1) (transition (sc₀ n) r s bits) → active r s := by
      rintro r s bits ⟨hr1_le, hgb1, _⟩
      exact ⟨by omega, goodBefore_mono (sc₀ n) (P n) (q' + 1) r s bits hgb1, fun hr_eq => by omega⟩
    have hcap : ∀ r < q' + 1, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
        ∀ w : (sc₀ n).grid, sampling (sc₀ n) r s w.val ≤ 1 / 2 := fun r hr s hreach hact w =>
      hcap_good (q' + 1) r s hr hreach hact.2.1 w
    have hinv_le : ∀ out : State, Reachable (sc₀ n) (q' + 1) 0 initial out → active (q' + 1) out →
        ∀ x ∈ B_rect, OpenFlipWitness.IsOpen (out.raw : Set Point) x →
          1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out x) ≤
            (n : ℝ) ^ (-(9 * eta0 / 10)) := by
      intro out _ hact x hx _
      have hG2 : G2 n (q' + 1) out := P_g2 (hact.2.2 rfl)
      have hx_act : x ∈ activeVertices n (q' + 1) :=
        activeVertices_anti hqm (rectangle_subset_activeVertices n m (Finset.mem_inter.mp hx).2)
      have hZ := hG2 x hx_act
      have hinc_le : (sc₀ n).increment (q' + 1) ≤ ((sc₀ n).side : ℝ) ^ (-eta0 / 5) := by
        rw [hside_eq]
        exact certifiedSchedule_increment_le cutoff0 eta0 n (q' + 1) hn_pos
      have hinv := NibbleReplayBridge.G4_inv_compensator_le (sc₀ n) (q' + 1) out x
        (by rw [hside_eq]; exact hnR) eta0_pos alpha_le_one_sub_eta0 hinc_le
        (by simpa only [hside_eq] using hZ)
      simpa only [hside_eq] using hinv
    have hoverlap : ∀ U : Finset Point,
        U ⊆ B_rect → U.card ≤ g2LineOrder →
        ∀ r < q' + 1, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
          roundOverlapCost (sc₀ n) r s ∅ U ≤ E_bound r := by
      intro U hU hUc r hr s hreach hact
      have hU_grid : U ⊆ RawNibbleTarget.grid n := fun x hx =>
        (Finset.mem_filter.mp (Finset.mem_inter.mp (hU hx)).1).1
      exact hE_ov ∅ U (Finset.empty_subset _) hU_grid (by simp) hUc r hr s hreach hact.2.1
    have hshort_pos : ∀ r < q' + 1, ∀ v, 0 < (sc₀ n).shortSurvival r v :=
      fun r _ v => lt_of_lt_of_le hc_pos (hshort_low r v)
    have hshort_q : ∀ x ∈ B_rect,
        0 < (sc₀ n).shortSurvival (q' + 1) x ∧ (c_short⁻¹)⁻¹ ≤ (sc₀ n).shortSurvival (q' + 1) x := by
      intro x _
      rw [inv_inv]
      exact ⟨lt_of_lt_of_le hc_pos (hshort_low (q' + 1) x), hshort_low (q' + 1) x⟩
    have hm_nn : 0 ≤ (n : ℝ) ^ (-(9 * eta0 / 10)) := Real.rpow_nonneg hnR_pos.le _
    have hthresh : 0 < (n : ℝ) ^ (-(eta0 / 8)) := Real.rpow_pos_of_pos hnR_pos _
    have htail := g2_line_tail_le_reachable (sc₀ n) (q' + 1) g2LineOrder B_rect active c_short⁻¹
      ((n : ℝ) ^ (-(9 * eta0 / 10))) ((n : ℝ) ^ (-(eta0 / 8))) E_bound (inv_pos.mpr hc_pos)
      hm_nn hthresh hside_pos hinc hshort_nn hshort_pos hshort_q hactive_mono hcap hinv_le hoverlap
    have hcomp_point :
        expectationFrom (sc₀ n) (fun out =>
            if GoodPrefix (sc₀ n) (P n) (q' + 1) out ∧
                (n : ℝ) ^ (-(eta0 / 8)) < futureLineWeight n (q' + 1) out m B
            then (1 : ℝ) else 0) (q' + 1) 0 initial ≤
          expectationFrom (sc₀ n) (fun out =>
            if active (q' + 1) out ∧ (n : ℝ) ^ (-(eta0 / 8)) ≤ ∑ x ∈ B_rect,
                if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out x) else 0
            then (1 : ℝ) else 0) (q' + 1) 0 initial := by
      apply expectationFrom_le_of_reachable (sc₀ n) _ _ (q' + 1) 0 initial
        (fun r _ _ => hinc r) (fun r _ _ v => hshort_nn r v) (fun _ => zero_le_one)
      intro out hreach
      split_ifs with hl hr
      · exact le_rfl
      · exfalso
        have hgp := hl.1
        have hP_succ : P n (q' + 1) out := by
          have h1 := hgp q' (Nat.lt_succ_self q')
          rwa [reachable_replay (sc₀ n) (q' + 1) out hreach] at h1
        have hgb : goodBefore (sc₀ n) (P n) (q' + 1) (q' + 1) out := by
          intro r hr
          exact hgp r (by omega)
        exact hr ⟨⟨le_rfl, hgb, fun _ => hP_succ⟩, hl.2.le⟩
      · exact zero_le_one
      · exact le_rfl
    have hcomp_point' :
        expectationFrom (sc₀ n) (fun out =>
            if GoodPrefix (sc₀ n) (P n) (q' + 1) out ∧
                (n : ℝ) ^ (-(eta0 / 8)) < futureLineWeight n (q' + 1) out m B
            then (1 : ℝ) else 0) (q' + 1) 0 initial ≤
          (g2LineOrder : ℝ) ^ g2LineOrder *
              ((max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ))
                  ((n : ℝ) ^ (-(9 * eta0 / 10)))) ^ g2LineOrder /
                ((n : ℝ) ^ (-(eta0 / 8))) ^ g2LineOrder) *
              Real.exp (∑ j ∈ Finset.range (q' + 1), E_bound j) := by
      have htail' : expectationFrom (sc₀ n) (fun out =>
            if active (q' + 1) out ∧ (n : ℝ) ^ (-(eta0 / 8)) ≤ ∑ x ∈ B_rect,
                if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) (q' + 1) out x) else 0
            then (1 : ℝ) else 0) (q' + 1) 0 initial ≤
          (g2LineOrder : ℝ) ^ g2LineOrder *
              ((max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ))
                  ((n : ℝ) ^ (-(9 * eta0 / 10)))) ^ g2LineOrder /
                ((n : ℝ) ^ (-(eta0 / 8))) ^ g2LineOrder) *
              Real.exp (∑ j ∈ Finset.range (q' + 1), E_bound j) := by
        refine (le_of_eq ?_).trans (htail.trans_eq (by ring))
        congr 1; ext out; congr 1
      exact hcomp_point.trans htail'
    refine hcomp_point'.trans ?_
    have hB_le : (B_rect.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - eta0 / 4) := by
      have hsub : (B_rect.card : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      exact hsub.trans (g2line_card_le_of_aStar0_lt hn1 hstep)
    have hc_inv_nn : 0 ≤ c_short⁻¹ := (inv_pos.mpr hc_pos).le
    have hmax_le :
        max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (-(9 * eta0 / 10))) ≤
          M0 * (n : ℝ) ^ (-(eta0 / 4)) := by
      apply max_le
      · rw [show ((sc₀ n).side : ℝ) = (n : ℝ) by exact_mod_cast hside_eq]
        have hdiv_le : c_short⁻¹ / (n : ℝ) * (B_rect.card : ℝ) ≤
            (2 * c_short⁻¹) * (n : ℝ) ^ (-(eta0 / 4)) := by
          calc
            c_short⁻¹ / (n : ℝ) * (B_rect.card : ℝ)
              ≤ c_short⁻¹ / (n : ℝ) * (2 * (n : ℝ) ^ (1 - eta0 / 4)) :=
                mul_le_mul_of_nonneg_left hB_le (div_nonneg hc_inv_nn hnR_pos.le)
            _ = (2 * c_short⁻¹) * ((n : ℝ) ^ (1 - eta0 / 4) / (n : ℝ)) := by ring
            _ = (2 * c_short⁻¹) * (n : ℝ) ^ (-(eta0 / 4)) := by
                have hpow_div : (n : ℝ) ^ (1 - eta0 / 4) / (n : ℝ) = (n : ℝ) ^ (-(eta0 / 4)) := by
                  calc
                    (n : ℝ) ^ (1 - eta0 / 4) / (n : ℝ)
                      = (n : ℝ) ^ (1 - eta0 / 4) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
                    _ = (n : ℝ) ^ ((1 - eta0 / 4) - 1) := (Real.rpow_sub hnR_pos _ _).symm
                    _ = (n : ℝ) ^ (-(eta0 / 4)) := by ring_nf
                rw [hpow_div]
        exact hdiv_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · have hp_le : (n : ℝ) ^ (-(9 * eta0 / 10)) ≤ (n : ℝ) ^ (-(eta0 / 4)) :=
          Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
        calc
          (n : ℝ) ^ (-(9 * eta0 / 10)) ≤ 1 * (n : ℝ) ^ (-(eta0 / 4)) := by simpa using hp_le
          _ ≤ M0 * (n : ℝ) ^ (-(eta0 / 4)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hratio_le :
        max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (-(9 * eta0 / 10))) /
            (n : ℝ) ^ (-(eta0 / 8)) ≤
          M0 * (n : ℝ) ^ (-(eta0 / 8)) := by
      calc
        _ ≤ (M0 * (n : ℝ) ^ (-(eta0 / 4))) / (n : ℝ) ^ (-(eta0 / 8)) :=
            div_le_div_of_nonneg_right hmax_le hthresh.le
        _ = M0 * ((n : ℝ) ^ (-(eta0 / 4)) / (n : ℝ) ^ (-(eta0 / 8))) := by ring
        _ = M0 * (n : ℝ) ^ (-(eta0 / 8)) := by
            rw [← Real.rpow_sub hnR_pos]; congr 2; ring
    have hpow_le :
        (max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (-(9 * eta0 / 10)))) ^
            g2LineOrder / ((n : ℝ) ^ (-(eta0 / 8))) ^ g2LineOrder ≤
          M0 ^ g2LineOrder * (n : ℝ) ^ (-25 : ℝ) := by
      rw [← div_pow]
      calc
        (max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (-(9 * eta0 / 10))) /
            (n : ℝ) ^ (-(eta0 / 8))) ^ g2LineOrder
          ≤ (M0 * (n : ℝ) ^ (-(eta0 / 8))) ^ g2LineOrder :=
            pow_le_pow_left₀ (div_nonneg (le_max_of_le_right hm_nn) hthresh.le) hratio_le _
        _ = M0 ^ g2LineOrder * ((n : ℝ) ^ (-(eta0 / 8))) ^ g2LineOrder := by rw [mul_pow]
        _ = M0 ^ g2LineOrder * (n : ℝ) ^ (-((g2LineOrder : ℝ) * (eta0 / 8))) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (-(eta0 / 8))) g2LineOrder,
              ← Real.rpow_mul hnR_pos.le]
            congr 2; ring
        _ ≤ M0 ^ g2LineOrder * (n : ℝ) ^ (-25 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hnR (neg_le_neg g2LineOrder_mul_slack_ge))
              (pow_nonneg hM0_pos.le g2LineOrder)
    have hexp_le : Real.exp (∑ j ∈ Finset.range (q' + 1), E_bound j) ≤ Real.exp C_E :=
      Real.exp_le_exp.mpr hE_sum
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hpow_le
        (pow_nonneg (Nat.cast_nonneg g2LineOrder) g2LineOrder))
      hexp_le (Real.exp_nonneg _)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg g2LineOrder) g2LineOrder)
        (mul_nonneg (pow_nonneg hM0_pos.le g2LineOrder) (Real.rpow_nonneg hnR_pos.le _)))
    have hid : ∀ (a b c d e : ℝ), (a * (b * c)) * d = (a * b * d) * c := fun _ _ _ _ _ => by ring
    calc
      (g2LineOrder : ℝ) ^ g2LineOrder *
          ((max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ))
              ((n : ℝ) ^ (-(9 * eta0 / 10)))) ^ g2LineOrder /
            ((n : ℝ) ^ (-(eta0 / 8))) ^ g2LineOrder) *
          Real.exp (∑ j ∈ Finset.range (q' + 1), E_bound j)
        ≤ (g2LineOrder : ℝ) ^ g2LineOrder * (M0 ^ g2LineOrder * (n : ℝ) ^ (-25 : ℝ)) *
            Real.exp C_E := by
          simpa only [mul_assoc] using h1
      _ = (C_g2 * Real.exp C_E) * (n : ℝ) ^ (-25 : ℝ) := by
          dsimp only [C_g2]; ring

/-- Future-rectangle long-line exception event for `Qlong`: at some round `q ≤ t`,
along `GoodPrefix (sc₀ n) (P n) q sq`, some long line `pq ∈ g2Checks n` exceeds
`n^(-(eta0 / 8))` on `R_i` or `R_j`. -/
def qlongExG2 (n t i j : ℕ) (out : State) : Prop :=
  ∃ q < t + 1,
    let sq := run (sc₀ n) (decode out) q
    GoodPrefix (sc₀ n) (P n) q sq ∧
    ∃ m, (m = i ∨ m = j) ∧
      ∃ pq ∈ NibbleConcreteG2Closure.g2Checks n,
        aStar0 n < stepSize pq.1 pq.2 ∧
        (n : ℝ) ^ (-(eta0 / 8)) <
          futureLineWeight n q sq m (NibbleConcreteG2Closure.g2Line n pq)

/-- Union tail bound for `qlongExG2` at horizon `t + 1`. -/
theorem qlongExG2_prob_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ i j : ℕ,
        t + 1 ≤ i → t + 1 ≤ j → i < R₀ n → j < R₀ n →
        expectationFrom (sc₀ n) (fun out => if qlongExG2 n t i j out then (1 : ℝ) else 0)
            (t + 1) 0 initial ≤
          2 * (R₀ n : ℝ) * ((NibbleConcreteG2Closure.g2Checks n).card : ℝ) *
            (C * (n : ℝ) ^ (-25 : ℝ)) := by
  obtain ⟨C, hC_nn, hsingle⟩ := futureLineWeight_single_check_stopped_tail
  refine ⟨C, hC_nn, ?_⟩
  filter_upwards [hsingle, certifiedSchedule_setup cutoff0 eta0,
    eventually_ge_atTop (1 : ℕ)] with n hsin hsetup hn1
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  intro t ht i j hti htj hiR hjR
  let checks := NibbleConcreteG2Closure.g2Checks n
  let perCheck : ℕ → ℕ → (Point × Point) → State → ℝ := fun q m pq out =>
    if aStar0 n < stepSize pq.1 pq.2 ∧
        GoodPrefix (sc₀ n) (P n) q (run (sc₀ n) (decode out) q) ∧
        (n : ℝ) ^ (-(eta0 / 8)) <
          futureLineWeight n q (run (sc₀ n) (decode out) q) m
            (NibbleConcreteG2Closure.g2Line n pq)
    then (1 : ℝ) else 0
  have hpoint : ∀ out : State,
      (if qlongExG2 n t i j out then (1 : ℝ) else 0) ≤
        ∑ q ∈ Finset.range (t + 1),
          ((∑ pq ∈ checks, perCheck q i pq out) + (∑ pq ∈ checks, perCheck q j pq out)) := by
    intro out
    by_cases hex : qlongExG2 n t i j out
    · rw [ite_eq_left hex]
      obtain ⟨q, hqt, hgp, m, hm_ij, pq, hpq, hstep, hgt⟩ := hex
      have hterm_nn : ∀ q' ∈ Finset.range (t + 1),
          0 ≤ (∑ pq' ∈ checks, perCheck q' i pq' out) + (∑ pq' ∈ checks, perCheck q' j pq' out) :=
        fun _ _ => add_nonneg
          (Finset.sum_nonneg fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num)
          (Finset.sum_nonneg fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num)
      have hsingle_ge : (1 : ℝ) ≤
          (∑ pq' ∈ checks, perCheck q i pq' out) + (∑ pq' ∈ checks, perCheck q j pq' out) := by
        have h1 : perCheck q m pq out = 1 := by
          dsimp only [perCheck]
          exact ite_eq_left ⟨hstep, hgp, hgt⟩
        have hsum_m : (1 : ℝ) ≤ ∑ pq' ∈ checks, perCheck q m pq' out := by
          calc
            (1 : ℝ) = perCheck q m pq out := h1.symm
            _ ≤ ∑ pq' ∈ checks, perCheck q m pq' out :=
              Finset.single_le_sum (f := fun pq' => perCheck q m pq' out)
                (fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num) hpq
        rcases hm_ij with rfl | rfl
        · exact le_add_of_le_of_nonneg hsum_m
            (Finset.sum_nonneg fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num)
        · exact le_add_of_nonneg_of_le
            (Finset.sum_nonneg fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num) hsum_m
      exact hsingle_ge.trans (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr hqt))
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun _ _ => add_nonneg
        (Finset.sum_nonneg fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num)
        (Finset.sum_nonneg fun _ _ => by dsimp only [perCheck]; split_ifs <;> norm_num)
  have hle_exp : expectationFrom (sc₀ n) (fun out => if qlongExG2 n t i j out then (1 : ℝ) else 0)
      (t + 1) 0 initial ≤
      ∑ q ∈ Finset.range (t + 1),
        ((∑ pq ∈ checks, expectationFrom (sc₀ n) (perCheck q i pq) (t + 1) 0 initial) +
         (∑ pq ∈ checks, expectationFrom (sc₀ n) (perCheck q j pq) (t + 1) 0 initial)) := by
    have h1 := expectationFrom_le_of_le (sc₀ n) _ _ (t + 1) 0 initial
      (fun r _ _ => hinc r) (fun r _ _ v => hshort r v) (fun _ => zero_le_one) hpoint
    rw [expectationFrom_sum] at h1
    refine h1.trans_eq (Finset.sum_congr rfl fun q _ => ?_)
    rw [SubPoissonMomentClosures.expectationFrom_add, expectationFrom_sum, expectationFrom_sum]
  have hper_check : ∀ q ∈ Finset.range (t + 1), ∀ m : ℕ, t + 1 ≤ m → m < R₀ n →
      ∀ pq ∈ checks,
        expectationFrom (sc₀ n) (perCheck q m pq) (t + 1) 0 initial ≤ C * (n : ℝ) ^ (-25 : ℝ) := by
    intro q hq m htm hmR pq hpq
    have hqt : q < t + 1 := Finset.mem_range.mp hq
    have hqR : q < R₀ n := by omega
    have hqm : q ≤ m := by omega
    by_cases hstep : aStar0 n < stepSize pq.1 pq.2
    · have hlift := expectationFrom_run_decode_eq (sc₀ n)
        (fun s => if GoodPrefix (sc₀ n) (P n) q s ∧
            (n : ℝ) ^ (-(eta0 / 8)) <
              futureLineWeight n q s m (NibbleConcreteG2Closure.g2Line n pq)
          then (1 : ℝ) else 0) hinc hshort (Nat.le_of_lt hqt)
      have hcongr : expectationFrom (sc₀ n) (perCheck q m pq) (t + 1) 0 initial =
          expectationFrom (sc₀ n)
            (fun out => if GoodPrefix (sc₀ n) (P n) q (run (sc₀ n) (decode out) q) ∧
                (n : ℝ) ^ (-(eta0 / 8)) <
                  futureLineWeight n q (run (sc₀ n) (decode out) q) m
                    (NibbleConcreteG2Closure.g2Line n pq)
              then (1 : ℝ) else 0) (t + 1) 0 initial := by
        refine congrArg (fun f => expectationFrom (sc₀ n) f (t + 1) 0 initial) (funext fun out => ?_)
        dsimp only [perCheck]
        by_cases hgp : GoodPrefix (sc₀ n) (P n) q (run (sc₀ n) (decode out) q) ∧
            (n : ℝ) ^ (-(eta0 / 8)) <
              futureLineWeight n q (run (sc₀ n) (decode out) q) m
                (NibbleConcreteG2Closure.g2Line n pq)
        · rw [ite_eq_left ⟨hstep, hgp.1, hgp.2⟩, ite_eq_left hgp]
        · rw [ite_eq_right (fun h => hgp ⟨h.2.1, h.2.2⟩), ite_eq_right hgp]
      rw [hcongr, hlift]
      exact hsin q hqR m hqm hmR pq hpq hstep
    · have hzero : ∀ out, perCheck q m pq out = 0 := fun out => by
        dsimp only [perCheck]
        exact ite_eq_right fun h => hstep h.1
      have h0 : expectationFrom (sc₀ n) (perCheck q m pq) (t + 1) 0 initial = 0 := by
        have hz : perCheck q m pq = fun _ => (0 : ℝ) * (1 : ℝ) := funext fun out => by
          rw [zero_mul]; exact hzero out
        rw [hz, SubPoissonMomentClosures.expectationFrom_const_mul, zero_mul]
      rw [h0]
      exact mul_nonneg hC_nn (Real.rpow_nonneg hn_pos.le _)
  have hsum_q : ∀ q ∈ Finset.range (t + 1),
      (∑ pq ∈ checks, expectationFrom (sc₀ n) (perCheck q i pq) (t + 1) 0 initial) +
      (∑ pq ∈ checks, expectationFrom (sc₀ n) (perCheck q j pq) (t + 1) 0 initial) ≤
      2 * (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)) := by
    intro q hq
    have hi_le : (∑ pq ∈ checks, expectationFrom (sc₀ n) (perCheck q i pq) (t + 1) 0 initial) ≤
        (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)) := by
      calc
        _ ≤ ∑ _pq ∈ checks, (C * (n : ℝ) ^ (-25 : ℝ)) :=
          Finset.sum_le_sum fun pq hpq => hper_check q hq i hti hiR pq hpq
        _ = (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hj_le : (∑ pq ∈ checks, expectationFrom (sc₀ n) (perCheck q j pq) (t + 1) 0 initial) ≤
        (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)) := by
      calc
        _ ≤ ∑ _pq ∈ checks, (C * (n : ℝ) ^ (-25 : ℝ)) :=
          Finset.sum_le_sum fun pq hpq => hper_check q hq j htj hjR pq hpq
        _ = (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [hi_le, hj_le]
  calc
    expectationFrom (sc₀ n) (fun out => if qlongExG2 n t i j out then (1 : ℝ) else 0)
        (t + 1) 0 initial
      ≤ ∑ _q ∈ Finset.range (t + 1), (2 * (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ))) :=
        hle_exp.trans (Finset.sum_le_sum hsum_q)
    _ = ((t + 1 : ℕ) : ℝ) * (2 * (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (R₀ n : ℝ) * (2 * (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show t + 1 ≤ R₀ n by omega))
          (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
            (mul_nonneg hC_nn (Real.rpow_nonneg hn_pos.le _)))
    _ = 2 * (R₀ n : ℝ) * (checks.card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)) := by ring

end FutureLongLineException

section SameRoundEvent2Exception

/-- First-failure `Cq` exception event at horizon `t + 1`. -/
def qlongEx1 (n t : ℕ) (out : State) : Prop :=
  GoodPrefix (sc₀ n) (P n) t out ∧ ¬ Cq n (t + 1) out

/-- Same-round Event-2 exception event across all active open vertices `w ∈ activeVertices n r`
over rounds `r ≤ t`. -/
def qlongEx2 (n t : ℕ) (out : State) : Prop :=
  ∃ r ≤ t,
    let sr := run (sc₀ n) (decode out) r
    GoodPrefix (sc₀ n) (P n) r sr ∧
    ((r = 0 ∧ sr = initial) ∨ P n r sr) ∧
    ∃ w ∈ activeVertices n r,
      OpenFlipWitness.IsOpen (sr.raw : Set Point) w ∧
      event2Thresh n r <
        WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r sr w)
          (fun u => decode out r u.val)

/-- Combined exception event for `Qlong` bit-exposure Freedman concentration. -/
def qlongException (n t i j : ℕ) (out : State) : Prop :=
  qlongEx1 n t out ∨ qlongExG2 n t i j out ∨ qlongEx2 n t out

/-- Tail bound for `qlongEx2` at horizon `t + 1`, reusing `event2Weight_le_wMax` and
`offDiagPairMass_le_of_active` from `NibbleG3shortBitExposure`. -/
theorem qlongEx2_prob_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n,
      expectationFrom (sc₀ n) (fun out => if qlongEx2 n t out then (1 : ℝ) else 0)
          (t + 1) 0 initial ≤
        (R₀ n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) := by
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
  have hgrid := sc₀_grid_eq n
  intro t ht
  let plan := certifiedPlan cutoff0 eta0 n
  let good2 : ℕ → State → Prop := fun q s =>
    ∀ r < q, r < t + 1 →
      let sr := run (sc₀ n) (decode s) r
      GoodPrefix (sc₀ n) (P n) r sr →
      ((r = 0 ∧ sr = initial) ∨ P n r sr) →
      ∀ w ∈ activeVertices n r, OpenFlipWitness.IsOpen (sr.raw : Set Point) w →
        WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r sr w)
          (fun u => decode s r u.val) ≤ event2Thresh n r
  have hgood0 : good2 0 initial := fun r hr => absurd hr (Nat.not_lt_zero r)
  have hstep : ∀ r st, Reachable (sc₀ n) r 0 initial st → good2 r st →
      (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
        (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) ≤
        if r < t + 1 then (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) else 0 := by
    intro r st hreach hgr
    by_cases hrt : r < t + 1
    · rw [ite_eq_left hrt]
      let G := activeVertices n r
      have hrR : r < R₀ n := by omega
      have hst_sub : st.raw ⊆ (sc₀ n).grid :=
        reachable_raw_subset_grid (sc₀ n) r 0 initial st (by simp [initial]) hreach
      have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
      by_cases hpre : GoodPrefix (sc₀ n) (P n) r st ∧ ((r = 0 ∧ st = initial) ∨ P n r st)
      · obtain ⟨hgp, hP0⟩ := hpre
        have hbad_sub : ∀ bits : (sc₀ n).grid → Bool,
            (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1) ≤
              ∑ w ∈ G,
                if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧
                    event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                then (1 : ℝ) else 0 := by
          intro bits
          by_cases hg1 : good2 (r + 1) (transition (sc₀ n) r st bits)
          · rw [ite_eq_left hg1]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          · rw [ite_eq_right hg1]
            have hex : ∃ w ∈ G, OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧
                event2Thresh n r <
                  WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits := by
              by_contra! hall
              apply hg1
              intro r' hr' hr't
              dsimp only
              intro hgp' hP0' w hwG ho'
              by_cases hr_lt : r' < r
              · have hdec_eq := decode_transition_eq_of_lt (sc₀ n) r st bits hr_lt
                have hrun_eq := run_decode_transition_eq_of_le (sc₀ n) r st bits (Nat.le_of_lt hr_lt)
                simpa only [hdec_eq, hrun_eq] using
                  hgr r' hr_lt hr't (by rwa [hrun_eq] at hgp') (by rwa [hrun_eq] at hP0')
                    w hwG (by rwa [hrun_eq] at ho')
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
                exact hall w hwG ho'
            obtain ⟨w, hwG, ho_w, hgt_w⟩ := hex
            calc
              (1 : ℝ) = if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧
                  event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                then (1 : ℝ) else 0 := by rw [ite_eq_left ⟨ho_w, hgt_w⟩]
              _ ≤ ∑ w' ∈ G, if OpenFlipWitness.IsOpen (st.raw : Set Point) w' ∧
                    event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w') bits
                  then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun w' =>
                  if OpenFlipWitness.IsOpen (st.raw : Set Point) w' ∧
                    event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w') bits
                  then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hwG
        have hswap : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
              (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) ≤
            ∑ w ∈ G,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) w then
                ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                  (if event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                   then (1 : ℝ) else 0)
              else 0 := by
          calc
            _ ≤ ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                  (∑ w ∈ G, if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧
                      event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                    then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun bits _ =>
                  mul_le_mul_of_nonneg_left (hbad_sub bits)
                    (roundLaw_nonneg (sc₀ n) r st bits (hinc r) (hshort r) hlong)
            _ = ∑ bits : (sc₀ n).grid → Bool, ∑ w ∈ G, roundLaw (sc₀ n) r st bits *
                  (if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧
                      event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                    then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
            _ = ∑ w ∈ G, ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                  (if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧
                      event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                    then (1 : ℝ) else 0) :=
                Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun w _ => ?_
                by_cases ho : OpenFlipWitness.IsOpen (st.raw : Set Point) w
                · rw [ite_eq_left ho]
                  refine Finset.sum_congr rfl fun bits _ => by simp [ho]
                · rw [ite_eq_right ho]
                  exact Finset.sum_eq_zero fun bits _ => by simp [ho]
        have hper_w : ∀ w ∈ G,
            (if OpenFlipWitness.IsOpen (st.raw : Set Point) w then
              ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                (if event2Thresh n r < WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st w) bits
                 then (1 : ℝ) else 0)
            else 0) ≤ (n : ℝ) ^ (-30 : ℝ) := by
          intro w hwG
          by_cases ho : OpenFlipWitness.IsOpen (st.raw : Set Point) w
          · rw [ite_eq_left ho]
            have hinc_nn : 0 ≤ plan.increment r := certified_increment_nonneg n r
            by_cases hinc_pos : 0 < plan.increment r
            · have hinc_sc_pos : 0 < (sc₀ n).increment r := by
                rwa [← NibbleMedLineGamma.certifiedPlan_increment_eq n r]
              have hwm := hwmax r hrR st hreach hP0 w (activeVertices_subset_grid n r hwG) ho
              have hpair := hoff r hrR st hreach hP0 w hwG ho
              have hwMax_pos : 0 < wMaxConst * plan.increment r := mul_pos wMaxConst_pos hinc_pos
              have hM_pos : 0 < activeCodegConst * (1 + Real.log (n : ℝ)) := by
                have ha_pos : 0 < activeCodegConst := by
                  unfold activeCodegConst
                  have := g3ShortK_nonneg; have := g3K_nonneg; positivity
                exact mul_pos ha_pos (by linarith)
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
                have hexp_ge1 : (1 : ℝ) ≤ Real.exp 1 := by simpa using Real.add_one_le_exp (1 : ℝ)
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
                have hinc0' : (certifiedPlan cutoff0 eta0 n).increment r ≠ 0 := hinc_pos.ne'
                have hwm0 : wMaxConst ≠ 0 := wMaxConst_pos.ne'
                field_simp [hinc0', hwm0]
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
        have hG_card : (G.card : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hsub : G.card ≤ (RawNibbleTarget.grid n).card :=
            Finset.card_le_card (activeVertices_subset_grid n r)
          have hcg : (RawNibbleTarget.grid n).card = n ^ 2 := by
            simp [RawNibbleTarget.grid, sq]
          exact_mod_cast hsub.trans hcg.le
        calc
          _ ≤ ∑ _w ∈ G, (n : ℝ) ^ (-30 : ℝ) := hswap.trans (Finset.sum_le_sum hper_w)
          _ = (G.card : ℝ) * (n : ℝ) ^ (-30 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) :=
              mul_le_mul_of_nonneg_right hG_card (Real.rpow_nonneg hn_pos.le _)
      · have hgood1 : ∀ bits : (sc₀ n).grid → Bool, good2 (r + 1) (transition (sc₀ n) r st bits) := by
          intro bits r' hr' hr't
          dsimp only
          intro hgp' hP0' w hwG ho'
          by_cases hr_lt : r' < r
          · have hdec_eq := decode_transition_eq_of_lt (sc₀ n) r st bits hr_lt
            have hrun_eq := run_decode_transition_eq_of_le (sc₀ n) r st bits (Nat.le_of_lt hr_lt)
            simpa only [hdec_eq, hrun_eq] using
              hgr r' hr_lt hr't (by rwa [hrun_eq] at hgp') (by rwa [hrun_eq] at hP0')
                w hwG (by rwa [hrun_eq] at ho')
          · have hr_eq : r' = r := by omega
            subst r'
            have hrun_r : run (sc₀ n) (decode (transition (sc₀ n) r st bits)) r = st := by
              rw [run_decode_transition_eq_of_le (sc₀ n) r st bits le_rfl,
                reachable_replay (sc₀ n) r st hreach]
            rw [hrun_r] at hgp' hP0'
            exact absurd ⟨hgp', hP0'⟩ hpre
        have hzero : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
            (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) = 0 := by
          refine Finset.sum_eq_zero fun bits _ => by simp [hgood1 bits]
        rw [hzero]; positivity
    · rw [ite_eq_right hrt]
      have hgood1 : ∀ bits : (sc₀ n).grid → Bool, good2 (r + 1) (transition (sc₀ n) r st bits) := by
        intro bits r' hr' hr't
        dsimp only
        intro hgp' hP0' w hwG ho'
        have hr_lt : r' < r := by omega
        have hdec_eq := decode_transition_eq_of_lt (sc₀ n) r st bits hr_lt
        have hrun_eq := run_decode_transition_eq_of_le (sc₀ n) r st bits (Nat.le_of_lt hr_lt)
        simpa only [hdec_eq, hrun_eq] using
          hgr r' hr_lt hr't (by rwa [hrun_eq] at hgp') (by rwa [hrun_eq] at hP0')
            w hwG (by rwa [hrun_eq] at ho')
      have hzero : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
          (if good2 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) = 0 := by
        refine Finset.sum_eq_zero fun bits _ => by simp [hgood1 bits]
      rw [hzero]
  have hge := expectationFrom_allPrefixesGood_ge (sc₀ n) good2
    (fun r => if r < t + 1 then (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) else 0)
    (fun r => by split_ifs <;> positivity) hinc hshort hstep (t + 1) hgood0
  have hle_comp : expectationFrom (sc₀ n)
        (fun out => if qlongEx2 n t out then (1 : ℝ) else 0) (t + 1) 0 initial ≤
      1 - expectationFrom (sc₀ n) (fun out => if good2 (t + 1) out then (1 : ℝ) else 0)
        (t + 1) 0 initial := by
    have h1 := expectationFrom_one (sc₀ n) (t + 1) 0 initial
    have hsum_le1 : expectationFrom (sc₀ n)
        (fun out => (if qlongEx2 n t out then (1 : ℝ) else 0) +
          (if good2 (t + 1) out then (1 : ℝ) else 0)) (t + 1) 0 initial ≤
        expectationFrom (sc₀ n) (fun _ => (1 : ℝ)) (t + 1) 0 initial := by
      apply expectationFrom_le_of_reachable (sc₀ n) _ _ (t + 1) 0 initial
        (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
      intro out _
      by_cases he : qlongEx2 n t out
      · have hng : ¬ good2 (t + 1) out := by
          intro hg
          obtain ⟨r, hrt, hgp, hP0, w, hwG, ho, hgt_th⟩ := he
          have hle := hg r (Nat.lt_succ_of_le hrt) (Nat.lt_succ_of_le hrt) hgp hP0 w hwG ho
          linarith
        simp [he, hng]
      · rw [ite_eq_right he, zero_add]
        split_ifs <;> norm_num
    rw [SubPoissonMomentClosures.expectationFrom_add, h1] at hsum_le1
    linarith
  have hsum_bd : (∑ r ∈ Finset.range (t + 1),
      if r < t + 1 then (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) else 0) ≤
      (R₀ n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) := by
    have heq : (∑ r ∈ Finset.range (t + 1),
        if r < t + 1 then (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) else 0) =
        ((t + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ)) := by
      calc
        _ = ∑ _r ∈ Finset.range (t + 1), ((n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ)) :=
            Finset.sum_congr rfl fun r hr => by rw [ite_eq_left (Finset.mem_range.mp hr)]
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [heq, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show t + 1 ≤ R₀ n by omega)) (by positivity)
  linarith [hge, hle_comp, hsum_bd]

end SameRoundEvent2Exception

section QlongFlipAndRates

private theorem eq_of_mem_shortDirections_detFromLine_gen {K₁ K₂ : ℕ} {d d' w z : Point}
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
  have hcop1 : Int.gcd d.1 d.2 = 1 := hprim
  have hcop2 : Int.gcd d'.1 d'.2 = 1 := hprim'
  have hnat_eq : d.1.natAbs = d'.1.natAbs ∧ d.2.natAbs = d'.2.natAbs := by
    have hmul : d.1.natAbs * d'.2.natAbs = d.2.natAbs * d'.1.natAbs := by
      have := congrArg Int.natAbs hcross
      simpa [Int.natAbs_mul] using this
    have hc1 : Nat.Coprime d.1.natAbs d.2.natAbs := hcop1
    have hc2 : Nat.Coprime d'.1.natAbs d'.2.natAbs := hcop2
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

/-- Under the future-rectangle long-line cap `≤ n^(-(eta0 / 8))` on `R_i` and `R_j` and the
one-step compensator ratio bound `compStepRatio`, `longPairObservable_flip_le` decouples
into `(certifiedVertexCap^2 * compStepRatio⁻¹^2) * n^(-(eta0 / 8))` times the symmetric sum
of open affected-vertex weights on `R_i` and `R_j`. -/
theorem longPairObservable_flip_le_futureLineWeight {n t r h₂ : ℕ} (hn1 : 1 ≤ n) (hcut : cutoff0 ≤ n)
    (hrt : r + 1 ≤ t) (hth : t ≤ h₂) (v : Point) (hvG : v ∈ RawNibbleTarget.grid n)
    (i j : ℕ) (st : State) (hlong_p : ∀ u, 0 < st.longSurvival u)
    (hR : ∀ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle i ∪ (sc₀ n).grid ∩ (sc₀ n).rectangle j,
      1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st w)
    (hG2_i : ∀ pq ∈ NibbleConcreteG2Closure.g2Checks n, aStar0 n < stepSize pq.1 pq.2 →
      futureLineWeight n r st i (NibbleConcreteG2Closure.g2Line n pq) ≤ (n : ℝ) ^ (-(eta0 / 8)))
    (hG2_j : ∀ pq ∈ NibbleConcreteG2Closure.g2Checks n, aStar0 n < stepSize pq.1 pq.2 →
      futureLineWeight n r st j (NibbleConcreteG2Closure.g2Line n pq) ≤ (n : ℝ) ^ (-(eta0 / 8)))
    (y : (sc₀ n).grid → Bool) (z : (sc₀ n).grid) :
    |longPairObservable n t v i j h₂ (r + 1) (transition (sc₀ n) r st (Function.update y z true)) -
      longPairObservable n t v i j h₂ (r + 1) (transition (sc₀ n) r st (Function.update y z false))| ≤
      if z.val ∈ candidates (sc₀ n) r st then
        (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) * (n : ℝ) ^ (-(eta0 / 8)) *
          ((∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle i,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) +
           (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle j,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0))
      else 0 := by
  let plan := certifiedPlan cutoff0 eta0 n
  let s0 := transition (sc₀ n) r st (Function.update y z false)
  have hflip := longPairObservable_flip_le hcut hrt hth v i j st hlong_p y z
  by_cases hzC : z.val ∈ candidates (sc₀ n) r st
  · rw [ite_eq_left hzC] at hflip ⊢
    refine hflip.trans ?_
    have hsc : schedule plan = sc₀ n := NibbleMedLineGamma.schedule_certifiedPlan_eq n
    have hside : plan.side = n := certifiedPlan_side_eq n
    have hsc_side : (sc₀ n).side = n := sc₀_side_eq n
    have hgrid : plan.grid = RawNibbleTarget.grid n := certifiedPlan_grid_eq n
    have hsc_grid : (sc₀ n).grid = RawNibbleTarget.grid n := sc₀_grid_eq n
    have hrect_eq : ∀ m, plan.rectangle m = (sc₀ n).rectangle m := fun m =>
      certifiedPlan_rectangle_eq n m
    have hcomp_pos : ∀ w, 0 < compensator (sc₀ n) r st w := fun w => by
      unfold compensator
      rw [← hsc, schedule_shortSurvival_eq]
      exact mul_pos (shortWeight_pos plan r w) (hlong_p w)
    have hinv_step : ∀ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle i ∪ (sc₀ n).grid ∩ (sc₀ n).rectangle j,
        1 / compensator (sc₀ n) (r + 1) s0 w ≤ compStepRatio⁻¹ / compensator (sc₀ n) r st w := by
      intro w hw
      have hge := compensator_step_ge_ratio hcut st (Function.update y z false) w
        (hlong_p w).le (hR w hw)
      have hc0_pos : 0 < compStepRatio * compensator (sc₀ n) r st w :=
        mul_pos compStepRatio_pos (hcomp_pos w)
      have h1 : 1 / compensator (sc₀ n) (r + 1) s0 w ≤
          1 / (compStepRatio * compensator (sc₀ n) r st w) :=
        one_div_le_one_div_of_le hc0_pos hge
      have hid : ∀ (a b : ℝ), 1 / (a * b) = a⁻¹ / b := fun a b => by
        rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_inv, mul_comm]
      exact h1.trans_eq (hid _ _)
    have hside_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hpair_step : ∀ d ∈ (shortDirections n).filter (fun d => aStar0 n < directionSize d),
        ∀ p ∈ roundLinePairs plan v d i j,
          certifiedVertexCap ^ 2 / ((plan.side : ℝ) ^ 2 *
              compensator (sc₀ n) (r + 1) s0 p.1 * compensator (sc₀ n) (r + 1) s0 p.2) ≤
            (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) *
              ((1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
               (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))) := by
      intro d _ p hp
      have hp1_mem : p.1 ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle i := by
        have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        unfold lineVertices at h1
        rw [Finset.mem_filter] at h1
        have h1' := Finset.mem_inter.mp h1.1
        exact Finset.mem_inter.mpr ⟨hsc_grid.symm ▸ hgrid ▸ h1'.1, hrect_eq i ▸ h1'.2⟩
      have hp2_mem : p.2 ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle j := by
        have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        unfold lineVertices at h2
        rw [Finset.mem_filter] at h2
        have h2' := Finset.mem_inter.mp h2.1
        exact Finset.mem_inter.mpr ⟨hsc_grid.symm ▸ hgrid ▸ h2'.1, hrect_eq j ▸ h2'.2⟩
      have hi1 := hinv_step p.1 (Finset.mem_union_left _ hp1_mem)
      have hi2 := hinv_step p.2 (Finset.mem_union_right _ hp2_mem)
      have h1_nn : 0 ≤ 1 / compensator (sc₀ n) (r + 1) s0 p.1 :=
        div_nonneg zero_le_one ((mul_pos compStepRatio_pos (hcomp_pos p.1)).trans_le
          (compensator_step_ge_ratio hcut st _ p.1 (hlong_p p.1).le
            (hR p.1 (Finset.mem_union_left _ hp1_mem)))).le
      have h2_nn : 0 ≤ 1 / compensator (sc₀ n) (r + 1) s0 p.2 :=
        div_nonneg zero_le_one ((mul_pos compStepRatio_pos (hcomp_pos p.2)).trans_le
          (compensator_step_ge_ratio hcut st _ p.2 (hlong_p p.2).le
            (hR p.2 (Finset.mem_union_right _ hp2_mem)))).le
      have hprod := mul_le_mul hi1 hi2 h2_nn (div_nonneg (inv_nonneg.mpr compStepRatio_pos.le) (hcomp_pos p.1).le)
      have hid1 : ∀ (C s a b : ℝ), C ^ 2 / (s ^ 2 * a * b) = (C ^ 2 / s ^ 2) * ((1 / a) * (1 / b)) :=
        fun _ _ _ _ => by ring
      have hid2 : ∀ (C K s a b : ℝ),
          (C ^ 2 / s ^ 2) * ((K / a) * (K / b)) = (C ^ 2 * K ^ 2) * ((1 / (s * a)) * (1 / (s * b))) :=
        fun _ _ _ _ _ => by ring
      rw [hside, hsc_side, hid1]
      exact (mul_le_mul_of_nonneg_left hprod (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
        (hid2 _ _ _ _ _)
    let Dlong := (shortDirections n).filter (fun d => aStar0 n < directionSize d)
    have hsplit :
        (∑ d ∈ Dlong, ∑ p ∈ roundLinePairs plan v d i j,
          if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
              OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 then
            (certifiedVertexCap ^ 2 / ((plan.side : ℝ) ^ 2 *
              compensator (sc₀ n) (r + 1) s0 p.1 * compensator (sc₀ n) (r + 1) s0 p.2)) *
            ((if vertexAffected n r st y z p.1 then (1 : ℝ) else 0) +
             (if vertexAffected n r st y z p.2 then (1 : ℝ) else 0))
          else 0) ≤
        (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) *
          ((∑ d ∈ Dlong, ∑ p ∈ roundLinePairs plan v d i j,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                  OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                  vertexAffected n r st y z p.1 then
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                  (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
              else 0) +
           (∑ d ∈ Dlong, ∑ p ∈ roundLinePairs plan v d i j,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                  OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                  vertexAffected n r st y z p.2 then
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                  (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
              else 0)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d hd => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      by_cases ho : OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
          OpenFlipWitness.IsOpen (st.raw : Set Point) p.2
      · rw [ite_eq_left ho]
        have hstep := hpair_step d hd p hp
        have hind_nn : 0 ≤ (if vertexAffected n r st y z p.1 then (1 : ℝ) else 0) +
            (if vertexAffected n r st y z p.2 then (1 : ℝ) else 0) :=
          add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
        refine (mul_le_mul_of_nonneg_right hstep hind_nn).trans_eq ?_
        by_cases ha1 : vertexAffected n r st y z p.1 <;>
          by_cases ha2 : vertexAffected n r st y z p.2 <;>
          simp only [ho, ha1, ha2, and_true, and_false, ite_true, ite_false,
            mul_one, mul_zero, add_zero, zero_add, mul_add]
      · rw [ite_eq_right ho, ite_eq_right (fun h => ho ⟨h.1, h.2.1⟩),
          ite_eq_right (fun h => ho ⟨h.1, h.2.1⟩), mul_zero, add_zero]
    have hhalf_bound : ∀ (m₁ m₂ : ℕ)
        (hG2_m₂ : ∀ pq ∈ NibbleConcreteG2Closure.g2Checks n, aStar0 n < stepSize pq.1 pq.2 →
          futureLineWeight n r st m₂ (NibbleConcreteG2Closure.g2Line n pq) ≤ (n : ℝ) ^ (-(eta0 / 8))),
        (∑ d ∈ Dlong, ∑ p ∈ roundLinePairs plan v d m₁ m₂,
            if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                vertexAffected n r st y z p.1 then
              (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
            else 0) ≤
          (n : ℝ) ^ (-(eta0 / 8)) *
            (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m₁,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) := by
      intro m₁ m₂ hG2_m₂
      have hdir_le : ∀ d ∈ Dlong,
          (∑ p ∈ roundLinePairs plan v d m₁ m₂,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                  OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                  vertexAffected n r st y z p.1 then
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                  (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
              else 0) ≤
            (n : ℝ) ^ (-(eta0 / 8)) *
              (∑ w ∈ ((sc₀ n).grid ∩ (sc₀ n).rectangle m₁).filter
                  (fun w => w ≠ v ∧ detFromLine v d w = 0),
                if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) := by
        intro d hd
        obtain ⟨hd_s, hd_gt⟩ := Finset.mem_filter.mp hd
        obtain ⟨_, hd_prim, hd_pos, hd_ne⟩ := shortDirection_data hd_s
        let S₁ := ((sc₀ n).grid ∩ (sc₀ n).rectangle m₁).filter (fun w => w ≠ v ∧ detFromLine v d w = 0)
        let S₂ := ((sc₀ n).grid ∩ (sc₀ n).rectangle m₂).filter (fun w => w ≠ v ∧ detFromLine v d w = 0)
        have hsub_prod : roundLinePairs plan v d m₁ m₂ ⊆ S₁ ×ˢ S₂ := by
          intro p hp
          obtain ⟨hp_prod, hp1v, hp2v, _⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
          obtain ⟨hp1R, hp1d⟩ := Finset.mem_filter.mp hp1
          obtain ⟨hp2R, hp2d⟩ := Finset.mem_filter.mp hp2
          have hp1' : p.1 ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m₁ := by
            have := Finset.mem_inter.mp hp1R
            exact Finset.mem_inter.mpr ⟨hsc_grid.symm ▸ hgrid ▸ this.1, hrect_eq m₁ ▸ this.2⟩
          have hp2' : p.2 ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m₂ := by
            have := Finset.mem_inter.mp hp2R
            exact Finset.mem_inter.mpr ⟨hsc_grid.symm ▸ hgrid ▸ this.1, hrect_eq m₂ ▸ this.2⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1', hp1v, hp1d⟩,
            Finset.mem_filter.mpr ⟨hp2', hp2v, hp2d⟩⟩
        have hle_prod : (∑ p ∈ roundLinePairs plan v d m₁ m₂,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                  OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                  vertexAffected n r st y z p.1 then
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                  (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
              else 0) ≤
            ∑ w ∈ S₁,
              (if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) *
              (∑ u ∈ S₂, if OpenFlipWitness.IsOpen (st.raw : Set Point) u then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st u) else 0) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_prod fun p _ _ => by
            split_ifs
            · exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hcomp_pos p.1).le))
                (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hcomp_pos p.2).le))
            · exact le_rfl).trans_eq ?_
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hw : OpenFlipWitness.IsOpen (st.raw : Set Point) w <;>
            by_cases hu : OpenFlipWitness.IsOpen (st.raw : Set Point) u <;>
            by_cases ha : vertexAffected n r st y z w <;>
            simp only [hw, hu, ha, and_true, and_false, ite_true, ite_false,
              mul_zero, zero_mul]
        refine hle_prod.trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w hw => ?_
        have hterm_nn : 0 ≤ (if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧
            vertexAffected n r st y z w then
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) := by
          split_ifs
          · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hcomp_pos w).le)
          · exact le_rfl
        have hw_mem := Finset.mem_filter.mp hw
        have hwG : w ∈ RawNibbleTarget.grid n := hsc_grid ▸ (Finset.mem_inter.mp hw_mem.1).1
        have hwv : w ≠ v := hw_mem.2.1
        have hwd : detFromLine v d w = 0 := hw_mem.2.2
        have hstep_eq : stepSize v w = directionSize d := by
          obtain ⟨d', hd'_mem, hd'_nd, hd'_det⟩ := canonical_dir_of_pair v w hwv
          have hd_eq : d' = d :=
            eq_of_mem_shortDirections_detFromLine_gen hd'_mem hd_s hwv hd'_det hwd
          rw [← directionSize_normalizedDirection_eq_stepSize, ← hd'_nd, hd_eq]
        have hS2_sub : S₂ ⊆ NibbleConcreteG2Closure.g2Line n (v, w) ∩ (sc₀ n).rectangle m₂ := by
          intro u hu
          have hu_mem := Finset.mem_filter.mp hu
          have huGR := Finset.mem_inter.mp hu_mem.1
          have hdet_u : det v w u = 0 :=
            (det_eq_zero_iff_detFromLine_eq_zero hd_ne hwv hwd u).mpr hu_mem.2.2
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨hsc_grid ▸ huGR.1, hdet_u⟩, huGR.2⟩
        have hS2_le : (∑ u ∈ S₂, if OpenFlipWitness.IsOpen (st.raw : Set Point) u then
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st u) else 0) ≤
            (n : ℝ) ^ (-(eta0 / 8)) := by
          have h1 : (∑ u ∈ S₂, if OpenFlipWitness.IsOpen (st.raw : Set Point) u then
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st u) else 0) ≤
              futureLineWeight n r st m₂ (NibbleConcreteG2Closure.g2Line n (v, w)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS2_sub fun u _ _ => by
              split_ifs
              · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hcomp_pos u).le)
              · exact le_rfl
          have hpq : (v, w) ∈ NibbleConcreteG2Closure.g2Checks n :=
            Finset.mem_product.mpr ⟨hvG, hwG⟩
          exact h1.trans (hG2_m₂ (v, w) hpq (by rw [hstep_eq]; exact hd_gt))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hS2_le hterm_nn
      have hdisj_sum :
          (∑ d ∈ Dlong, ∑ w ∈ ((sc₀ n).grid ∩ (sc₀ n).rectangle m₁).filter
              (fun w => w ≠ v ∧ detFromLine v d w = 0),
            if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) ≤
          ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m₁,
            if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0 := by
        have hrew : ∀ d ∈ Dlong,
            (∑ w ∈ ((sc₀ n).grid ∩ (sc₀ n).rectangle m₁).filter
                (fun w => w ≠ v ∧ detFromLine v d w = 0),
              if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) =
            ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m₁,
              if w ≠ v ∧ detFromLine v d w = 0 then
                (if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0)
              else 0 := fun d _ => by rw [Finset.sum_filter]
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_le_sum fun w _ => ?_
        have hf_nn : 0 ≤ (if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧
            vertexAffected n r st y z w then
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) := by
          split_ifs
          · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hcomp_pos w).le)
          · exact le_rfl
        by_cases hex : ∃ d ∈ Dlong, w ≠ v ∧ detFromLine v d w = 0
        · obtain ⟨d0, hd0, hwv, hwd0⟩ := hex
          rw [Finset.sum_eq_single d0]
          · rw [ite_eq_left ⟨hwv, hwd0⟩]
          · intro d hd hdd0
            rw [ite_eq_right]
            rintro ⟨_, hwd⟩
            exact hdd0 (eq_of_mem_shortDirections_detFromLine_gen
              (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd0).1 hwv hwd hwd0)
          · intro hnot; exact absurd hd0 hnot
        · push_neg at hex
          have hzero : (∑ d ∈ Dlong, if w ≠ v ∧ detFromLine v d w = 0 then
              (if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) else 0) = 0 :=
            Finset.sum_eq_zero fun d hd => ite_eq_right fun h => hex d hd h.1 h.2
          rw [hzero]
          exact hf_nn
      calc
        _ ≤ ∑ d ∈ Dlong, (n : ℝ) ^ (-(eta0 / 8)) *
              (∑ w ∈ ((sc₀ n).grid ∩ (sc₀ n).rectangle m₁).filter
                  (fun w => w ≠ v ∧ detFromLine v d w = 0),
                if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) :=
          Finset.sum_le_sum hdir_le
        _ = (n : ℝ) ^ (-(eta0 / 8)) *
              (∑ d ∈ Dlong, ∑ w ∈ ((sc₀ n).grid ∩ (sc₀ n).rectangle m₁).filter
                  (fun w => w ≠ v ∧ detFromLine v d w = 0),
                if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) := by
          rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hdisj_sum (Real.rpow_nonneg hside_pos.le _)
    have hleft := hhalf_bound i j hG2_j
    have hright_eq :
        (∑ d ∈ Dlong, ∑ p ∈ roundLinePairs plan v d i j,
            if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                vertexAffected n r st y z p.2 then
              (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
            else 0) =
        (∑ d ∈ Dlong, ∑ p ∈ roundLinePairs plan v d j i,
            if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                vertexAffected n r st y z p.1 then
              (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
            else 0) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_prod, hp1v, hp2v, hpne⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hp2v, hp1v, hpne.symm⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro q hq
        obtain ⟨hq_prod, hq1v, hq2v, hqne⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
        exact ⟨(q.2, q.1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, hq2v, hq1v, hqne.symm⟩, rfl⟩
      · intro p _
        dsimp only
        by_cases h1 : OpenFlipWitness.IsOpen (st.raw : Set Point) p.1
        · by_cases h2 : OpenFlipWitness.IsOpen (st.raw : Set Point) p.2
          · by_cases ha : vertexAffected n r st y z p.2
            · rw [ite_eq_left ⟨h1, h2, ha⟩, ite_eq_left ⟨h2, h1, ha⟩, mul_comm]
            · simp only [h1, h2, ha, and_true, and_false, ite_true, ite_false]
          · simp only [h1, h2, and_true, and_false, false_and, ite_false]
        · simp only [h1, and_false, false_and, ite_false]
    have hright := hright_eq.le.trans (hhalf_bound j i hG2_i)
    have hcoeff_nn : 0 ≤ certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc
      _ ≤ (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) *
            ((n : ℝ) ^ (-(eta0 / 8)) *
              (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle i,
                if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) +
             (n : ℝ) ^ (-(eta0 / 8)) *
              (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle j,
                if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0)) :=
        hsplit.trans (mul_le_mul_of_nonneg_left (add_le_add hleft hright) hcoeff_nn)
      _ = _ := by rw [← mul_add, ← mul_assoc]
  · rw [ite_eq_right hzC] at hflip ⊢
    exact hflip

/-- Target Freedman deviation threshold `(1 / 4) * n^(-(eta0 / 18))` for `Comp.qlong`
(leaving `(1 / 4)` for accumulated drift and `(1 / 2)` margin below `n^(-(eta0 / 18))`). -/
noncomputable def boundary_qlong (n : ℕ) : ℝ :=
  (1 / 4) * (n : ℝ) ^ (-(eta0 / 18))

/-- Power-logarithmic jump amplitude template for `Comp.qlong` (with `eta0 / 400` future-rectangle
slack relative to `n^(-(eta0 / 8))`, still strictly below `boundary_qlong n` with exponent
`-(eta0 / 18)`). -/
noncomputable def M_qlong (CM : ℝ) (n : ℕ) : ℝ :=
  CM * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0))

/-- Power-logarithmic conditional quadratic variation template for `Comp.qlong`. -/
noncomputable def V_qlong (CV : ℝ) (n : ℕ) : ℝ :=
  CV * (1 + Real.log (n : ℝ)) ^ 5 * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0))

/-- Freedman exponential margin for `Comp.qlong`: with `boundary_qlong n = (1/4) * n^(-(eta0 / 18))`,
`M_qlong CM n = CM * (1 + log n)^2 * n^(-(49/400 * eta0))`, and
`V_qlong CV n = CV * (1 + log n)^5 * n^(-(49/400 * eta0))`, the Freedman tail is eventually
`≤ 2 * n^(-25)`. -/
theorem qlong_freedman_tail_le (CM CV : ℝ) (hCM : 0 < CM) (hCV : 0 < CV) :
    ∀ᶠ n : ℕ in atTop,
      2 * Real.exp (-(min (boundary_qlong n ^ 2 / V_qlong CV n)
          (boundary_qlong n / M_qlong CM n)) / 4) ≤
        2 * (n : ℝ) ^ (-25 : ℝ) := by
  refine eventually_g4_tail_of_general_rates
    (M_qlong CM) (V_qlong CV) boundary_qlong 2 5
    (CM := 4 * CM) (CV := 32 * CV) (c := 1 / 4) (β := eta0 / 18)
    (γM := (49 : ℝ) / 400 * eta0) (γV := (49 : ℝ) / 400 * eta0)
    (by norm_num) (by norm_num [eta0]) (by norm_num [eta0]) ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h3 : Real.log 3 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hgt : (1 : ℝ) < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    linarith
  have h1log_le : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  have h1log_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hrpow_pos : 0 < (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) := Real.rpow_pos_of_pos hn_pos _
  refine ⟨?_, ?_, ?_, ?_, le_rfl⟩
  · unfold M_qlong; positivity
  · unfold M_qlong
    have hsq : (1 + Real.log (n : ℝ)) ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ h1log_pos.le h1log_le 2
    have hsq' : (1 + Real.log (n : ℝ)) ^ 2 ≤ 4 * Real.log (n : ℝ) ^ 2 := by
      simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
    calc
      CM * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0))
        ≤ CM * (4 * Real.log (n : ℝ) ^ 2) * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq' hCM.le) hrpow_pos.le
      _ = 4 * CM * Real.log (n : ℝ) ^ 2 * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) := by ring
  · unfold V_qlong; positivity
  · unfold V_qlong
    have h5 : (1 + Real.log (n : ℝ)) ^ 5 ≤ (2 * Real.log (n : ℝ)) ^ 5 :=
      pow_le_pow_left₀ h1log_pos.le h1log_le 5
    have h5' : (1 + Real.log (n : ℝ)) ^ 5 ≤ 32 * Real.log (n : ℝ) ^ 5 := by
      simpa only [mul_pow, show (2 : ℝ) ^ 5 = 32 by norm_num] using h5
    calc
      CV * (1 + Real.log (n : ℝ)) ^ 5 * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0))
        ≤ CV * (32 * Real.log (n : ℝ) ^ 5) * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5' hCV.le) hrpow_pos.le
      _ = 32 * CV * Real.log (n : ℝ) ^ 5 * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) := by ring

end QlongFlipAndRates


end NibbleQlongBitExposure
