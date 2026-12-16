import NibbleG4RoundDrift
import NibbleGammaPairBounds
import NibbleClockHorizonClosure

/-! Conditional drift of the actual two-horizon observable. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights
open NibbleDirectionIndependence NibbleDirectionSupports NibblePhiBounds
open NibbleLongHarmonicObservables NibbleG4RoundDrift NibbleRoundDriftProbability
open NibbleGammaSystem NibbleGammaPairBounds SubPoissonDominance PrefixBernoulli
open scoped BigOperators

namespace NibbleG4PredictableStep

set_option backward.isDefEq.respectTransparency false

private noncomputable def freshFirst (sc : Schedule) (t : ℕ) (st : State) (x : Point) : Finset sc.grid :=
  liftGrid sc.grid ((candidates sc t st).erase x)

private noncomputable def freshSecond (sc : Schedule) (t : ℕ) (st : State) (x : Point)
    (z : sc.grid) : Finset sc.grid :=
  liftGrid sc.grid ((candidates sc t st).filter fun w => w ≠ x ∧ w ≠ z.val ∧ det x z.val w = 0)

noncomputable def exceptionalDrawCount (sc : Schedule) (t : ℕ) (st : State) (x : Point)
    (bits : sc.grid → Bool) : ℝ :=
  (∑ z ∈ liftGrid sc.grid {x}, bit (bits z)) +
    ∑ z ∈ freshFirst sc t st x, ∑ w ∈ freshSecond sc t st x z, bit (bits z) * bit (bits w)

theorem exceptionalDrawCount_nonneg (sc : Schedule) (t : ℕ) (st : State) (x : Point)
    (bits : sc.grid → Bool) : 0 ≤ exceptionalDrawCount sc t st x bits := by
  exact add_nonneg (Finset.sum_nonneg fun _ _ => bit_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (bit_nonneg _) (bit_nonneg _))

private theorem drawn_subtype (sc : Schedule) (t : ℕ) (st : State) (bits : sc.grid → Bool)
    {z : Point} (hz : z ∈ drawn sc t st (liftBits sc.grid bits)) :
    ∃ a : sc.grid, a.val = z ∧ z ∈ candidates sc t st ∧ bits a = true := by
  obtain ⟨hc, hb⟩ := Finset.mem_filter.mp hz
  let a : sc.grid := ⟨z, ((mem_candidates_iff sc t st z).mp hc).1⟩
  exact ⟨a, rfl, hc, (liftBits_at sc.grid bits a).symm.trans hb⟩

theorem no_fresh_witness_of_exceptionalDrawCount_lt_one (sc : Schedule) (t : ℕ)
    (st : State) (x : Point) (bits : sc.grid → Bool) (hcost : exceptionalDrawCount sc t st x bits < 1) :
    let W := drawn sc t st (liftBits sc.grid bits)
    x ∉ W ∧ ∀ z ∈ W, ∀ w ∈ W, z ≠ w → det x z w ≠ 0 := by
  intro W
  have hSelf : x ∉ W := by
    intro hx
    obtain ⟨z, hz, _, hDraw⟩ := drawn_subtype sc t st bits hx
    have hzmem : z ∈ liftGrid sc.grid {x} := (mem_liftGrid _ _ _).mpr (by simp [hz])
    have hself := one_le_hitCount_of_true hzmem hDraw
    exact (not_le_of_gt hcost) (hself.trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (bit_nonneg _) (bit_nonneg _))))
  refine ⟨hSelf, ?_⟩
  intro z hz w hw hzw hcol
  obtain ⟨a, ha, hzc, hab⟩ := drawn_subtype sc t st bits hz
  obtain ⟨b, hb, hwc, hbb⟩ := drawn_subtype sc t st bits hw
  have hzx : z ≠ x := fun h => hSelf (h ▸ hz)
  have hwx : w ≠ x := fun h => hSelf (h ▸ hw)
  have ha' : a ∈ freshFirst sc t st x := (mem_liftGrid _ _ _).mpr
    (Finset.mem_erase.mpr ⟨by simpa only [ha] using hzx, by simpa only [ha] using hzc⟩)
  have hb' : b ∈ freshSecond sc t st x a := (mem_liftGrid _ _ _).mpr
    (Finset.mem_filter.mpr ⟨hb.symm ▸ hwc, by simpa only [ha, hb] using ⟨hwx, hzw.symm, hcol⟩⟩)
  have hSingle := Finset.single_le_sum (s := freshSecond sc t st x a)
    (f := fun w => bit (bits a) * bit (bits w))
    (fun _ _ => mul_nonneg (bit_nonneg _) (bit_nonneg _)) hb'
  have hInner : 1 ≤ ∑ w ∈ freshSecond sc t st x a, bit (bits a) * bit (bits w) := by
    simpa [bit, hab, hbb] using hSingle
  have hOuter := Finset.single_le_sum (f := fun z =>
    ∑ w ∈ freshSecond sc t st x z, bit (bits z) * bit (bits w))
    (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (bit_nonneg _) (bit_nonneg _)) ha'
  exact (not_le_of_gt hcost) (hInner.trans (hOuter.trans (le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ => bit_nonneg _))))

private theorem sum_liftGrid (grid G : Finset Point) (hG : G ⊆ grid) (f : Point → ℝ) :
    (∑ z ∈ liftGrid grid G, f z.val) = ∑ z ∈ G, f z := by
  refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
  · intro z hz
    exact (mem_liftGrid _ _ _).mp hz
  · intro a _ b _ h
    exact Subtype.ext h
  · intro z hz
    exact ⟨⟨z, hG hz⟩, (mem_liftGrid _ _ _).mpr hz, rfl⟩
  · intro z _
    rfl

noncomputable def exceptionalDrawMean (sc : Schedule) (t : ℕ) (st : State) (x : Point) : ℝ :=
  (∑ z ∈ liftGrid sc.grid {x}, sampling sc t st z.val) +
    ∑ z : sc.grid, roundProbs sc t st z * event2Weight sc t st x z

theorem expect_exceptionalDrawCount (sc : Schedule) (t : ℕ) (st : State) (x : Point) :
    expect (roundProbs sc t st) (exceptionalDrawCount sc t st x) = exceptionalDrawMean sc t st x := by
  classical
  let p := roundProbs sc t st
  let pair (bits : sc.grid → Bool) :=
    ∑ z ∈ freshFirst sc t st x, ∑ w ∈ freshSecond sc t st x z, bit (bits z) * bit (bits w)
  have hpair : expect p pair = ∑ z : sc.grid, p z * event2Weight sc t st x z := by
    unfold pair
    simp only [expect_sum]
    rw [freshFirst, liftGrid, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z.val ∈ (candidates sc t st).erase x
    swap
    · have hn : ¬ (z.val ∈ candidates sc t st ∧ z.val ≠ x) := fun h =>
        hz (Finset.mem_erase.mpr ⟨h.2, h.1⟩)
      simp only [ite_eq_right hz, event2Weight, ite_eq_right hn, mul_zero]
    rw [ite_eq_left hz]
    have hz' := Finset.mem_erase.mp hz
    have hp : ∀ w ∈ freshSecond sc t st x z, z ≠ w := by
      intro w hw heq
      have hw' := (Finset.mem_filter.mp ((mem_liftGrid _ _ _).mp hw)).2.2.1
      exact hw' (congrArg Subtype.val heq.symm)
    have hprod : (∑ w ∈ freshSecond sc t st x z,
        expect p (fun bits => bit (bits z) * bit (bits w))) =
        ∑ w ∈ freshSecond sc t st x z, p z * p w :=
      Finset.sum_congr rfl fun w hw => expect_bit_mul_bit p (hp w hw)
    rw [hprod, ← Finset.mul_sum]
    unfold event2Weight
    rw [ite_eq_left ⟨hz'.2, hz'.1⟩]
    congr 1
    exact sum_liftGrid _ _ (fun w hw => ((mem_candidates_iff sc t st w).mp (Finset.mem_filter.mp hw).1).1)
      (sampling sc t st)
  change expect p (fun bits => (∑ z ∈ liftGrid sc.grid {x}, bit (bits z)) + pair bits) = _
  have hexpect (f g : (sc.grid → Bool) → ℝ) :
      expect p (fun bits => f bits + g bits) = expect p f + expect p g := by
    simp [expect, mul_add, Finset.sum_add_distrib]
  rw [hexpect, expect_hitCount, hpair]
  rfl

theorem exceptionalDrawMean_le (plan : Plan) (t : ℕ) (st : State) (x : Point)
    {pmax : ℝ} (hpmax : 0 ≤ pmax) (hCap : ∀ z : (schedule plan).grid, sampling (schedule plan) t st z.val ≤ pmax)
    (hinc : 0 ≤ plan.increment t) (hlong : ∀ z, 0 ≤ st.longSurvival z) :
    exceptionalDrawMean (schedule plan) t st x ≤ pmax + plan.increment t ^ 2 *
      offDiagPairMass (schedule plan) t st x (plan.rectangle t) := by
  let sc := schedule plan
  let L := liftGrid sc.grid {x}
  have hL : L.card ≤ 1 := Finset.card_le_one_iff.mpr (by
    intro a b ha hb
    apply Subtype.ext
    exact (Finset.mem_singleton.mp ((mem_liftGrid _ _ _).mp ha)).trans
      ((Finset.mem_singleton.mp ((mem_liftGrid _ _ _).mp hb)).symm))
  have hs : (∑ z ∈ L, sampling sc t st z.val) ≤ pmax := by
    calc
      _ ≤ ∑ _z ∈ L, pmax := Finset.sum_le_sum fun z _ => hCap z
      _ = (L.card : ℝ) * pmax := by simp
      _ ≤ pmax := by simpa using mul_le_mul_of_nonneg_right (show (L.card : ℝ) ≤ 1 by exact_mod_cast hL) hpmax
  exact add_le_add hs (event2_mean_le sc t st x hinc (fun z => (shortWeight_pos plan t z).le) hlong)

theorem actualVertex_range (plan : Plan) (t horizon : ℕ) (st : State) (x : Point)
    {B : ℝ} (hlong : st.longSurvival x ≠ 0) (hR : longRatio plan t st x ≠ 0)
    (hB : ∀ bits, vertexProxy plan t horizon st x bits ∈ Set.Icc 0 B)
    (bits : (schedule plan).grid → Bool) : actualVertex plan t horizon st x bits ∈ Set.Icc 0 B := by
  classical
  by_cases hopen : OpenFlipWitness.IsOpen ((transition (schedule plan) t st bits).raw : Set Point) x
  · rw [actualVertex_eq_proxy_of_open plan t horizon st x bits hlong hR hopen]
    exact hB bits
  · have hzero : actualVertex plan t horizon st x bits = 0 := ite_eq_right hopen
    rw [hzero]
    exact ⟨le_rfl, (hB bits).1.trans (hB bits).2⟩

theorem abs_actualVertex_sub_proxy_le (plan : Plan) (t horizon : ℕ) (st : State) (x : Point)
    {B : ℝ} (hlong : st.longSurvival x ≠ 0) (hR : longRatio plan t st x ≠ 0)
    (hOpen : OpenFlipWitness.IsOpen (st.raw : Set Point) x)
    (hB : ∀ bits, vertexProxy plan t horizon st x bits ∈ Set.Icc 0 B)
    (bits : (schedule plan).grid → Bool) :
    |actualVertex plan t horizon st x bits - vertexProxy plan t horizon st x bits| ≤
      B * exceptionalDrawCount (schedule plan) t st x bits := by
  let sc := schedule plan
  have hB0 := (hB bits).1.trans (hB bits).2
  rcases lt_or_ge (exceptionalDrawCount sc t st x bits) 1 with hlt | hge
  · obtain ⟨hSelf, hPair⟩ := no_fresh_witness_of_exceptionalDrawCount_lt_one sc t st x bits hlt
    rw [actualVertex_eq_proxy_of_no_fresh_witness plan t horizon st x bits hlong hR hOpen hSelf hPair,
      sub_self, abs_zero]
    exact mul_nonneg hB0 (exceptionalDrawCount_nonneg _ _ _ _ _)
  · have ha := actualVertex_range plan t horizon st x hlong hR hB bits
    have hp := hB bits
    have hb : |actualVertex plan t horizon st x bits - vertexProxy plan t horizon st x bits| ≤ B := by
      rw [abs_le]
      exact ⟨by linarith only [ha.1, hp.2], by linarith only [ha.2, hp.1]⟩
    exact hb.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hge hB0)

noncomputable def proxyOverlapMass (plan : Plan) (t : ℕ) (st : State) (x y : Point) : ℝ :=
  ∑ z ∈ proxySupport plan t st x ∩ proxySupport plan t st y, roundProbs (schedule plan) t st z

noncomputable def pairDriftCost (plan : Plan) (t : ℕ) (st : State) (x y : Point)
    (B E₁ E₂ : ℝ) : ℝ :=
  B ^ 2 * (exceptionalDrawMean (schedule plan) t st x + exceptionalDrawMean (schedule plan) t st y +
    2 * proxyOverlapMass plan t st x y) + B * E₂ + B * E₁

/-- A compensated pair under the actual round law, with explicit overlap
and fresh-witness means. `E₁` and `E₂` are the product short-line drifts. -/
theorem pair_actual_drift_le (plan : Plan) (t h₁ h₂ : ℕ) (st : State) (x y : Point)
    {B E₁ E₂ : ℝ} (hinc : 0 ≤ plan.increment t) (hlong : ∀ z, 0 < st.longSurvival z)
    (hR₁ : longRatio plan t st x ≠ 0) (hR₂ : longRatio plan t st y ≠ 0)
    (hx : OpenFlipWitness.IsOpen (st.raw : Set Point) x) (hy : OpenFlipWitness.IsOpen (st.raw : Set Point) y)
    (hB₁ : ∀ bits, vertexProxy plan t h₁ st x bits ∈ Set.Icc 0 B)
    (hB₂ : ∀ bits, vertexProxy plan t h₂ st y bits ∈ Set.Icc 0 B)
    (hOld₂ : vertexHarmonic plan st.raw t h₂ y ∈ Set.Icc 0 B)
    (hE₁ : |(∏ d ∈ shortDirections plan.cutoff, ∑ bits, roundLaw (schedule plan) t st bits *
        compensatedShortFactor plan t h₁ st x d (shortLineHits plan t st x d bits)) -
        vertexHarmonic plan st.raw t h₁ x| ≤ E₁)
    (hE₂ : |(∏ d ∈ shortDirections plan.cutoff, ∑ bits, roundLaw (schedule plan) t st bits *
        compensatedShortFactor plan t h₂ st y d (shortLineHits plan t st y d bits)) -
        vertexHarmonic plan st.raw t h₂ y| ≤ E₂) :
    let sc := schedule plan
    |(∑ bits, roundLaw sc t st bits *
        (actualVertex plan t h₁ st x bits * actualVertex plan t h₂ st y bits)) -
        vertexHarmonic plan st.raw t h₁ x * vertexHarmonic plan st.raw t h₂ y| ≤
      pairDriftCost plan t st x y B E₁ E₂ := by
  intro sc
  let p := roundProbs sc t st
  have h0 : ∀ z, 0 ≤ p z := roundProbs_nonneg sc t st hinc
    (fun z => (shortWeight_pos plan t z).le) (fun z => (hlong z).le)
  have h1 : ∀ z, p z ≤ 1 := roundProbs_le_one sc t st
  have h1' : |expect p (vertexProxy plan t h₁ st x) - vertexHarmonic plan st.raw t h₁ x| ≤ E₁ := by
    unfold expect
    exact (vertexProxy_expect plan t h₁ st x hR₁).symm ▸ hE₁
  have h2' : |expect p (vertexProxy plan t h₂ st y) - vertexHarmonic plan st.raw t h₂ y| ≤ E₂ := by
    unfold expect
    exact (vertexProxy_expect plan t h₂ st y hR₂).symm ▸ hE₂
  have h := abs_expect_pair_sub_le p h0 h1 (proxySupport plan t st x) (proxySupport plan t st y)
    (X := exceptionalDrawCount sc t st x) (Y := exceptionalDrawCount sc t st y)
    (actualVertex_range plan t h₁ st x (hlong x).ne' hR₁ hB₁) hB₂ hB₁ hOld₂
    (vertexProxy_local plan t h₁ st x) (vertexProxy_local plan t h₂ st y)
    (abs_actualVertex_sub_proxy_le plan t h₁ st x (hlong x).ne' hR₁ hx hB₁)
    (abs_actualVertex_sub_proxy_le plan t h₂ st y (hlong y).ne' hR₂ hy hB₂) h1' h2'
  rw [show p = roundProbs sc t st from rfl, expect_exceptionalDrawCount, expect_exceptionalDrawCount] at h
  rw [roundLaw_eq_law]
  simpa only [expect, pairDriftCost, proxyOverlapMass, pow_two] using h

noncomputable def pairDenominator (plan : Plan) (t : ℕ) (st : State) (x y : Point) : ℝ :=
  (plan.side : ℝ) ^ 2 * compensator (schedule plan) t st x * compensator (schedule plan) t st y

private theorem pairDenominator_pos (plan : Plan) (t : ℕ) (st : State) (x y : Point)
    (hn : 0 < plan.side) (hx : 0 < st.longSurvival x) (hy : 0 < st.longSurvival y) :
    0 < pairDenominator plan t st x y := by
  have hn' : (0 : ℝ) < plan.side := by exact_mod_cast hn
  exact mul_pos (mul_pos (pow_pos hn' 2) (mul_pos (shortWeight_pos plan t x) hx))
    (mul_pos (shortWeight_pos plan t y) hy)

open scoped Classical in
private theorem actualPair_scaled (plan : Plan) (t h₁ h₂ : ℕ) (st : State) (x y : Point)
    (bits : (schedule plan).grid → Bool) (hn : 0 < plan.side)
    (hlong : ∀ z, 0 < st.longSurvival z) (hR : ∀ z, longRatio plan t st z ≠ 0) :
    let sc := schedule plan
    let out := transition sc t st bits
    (if OpenFlipWitness.IsOpen (out.raw : Set Point) x ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) y then
      vertexHarmonic plan out.raw (t + 1) h₁ x * vertexHarmonic plan out.raw (t + 1) h₂ y /
        pairDenominator plan (t + 1) out x y else 0) =
      actualVertex plan t h₁ st x bits * actualVertex plan t h₂ st y bits /
        pairDenominator plan t st x y := by
  classical
  intro sc out
  have hxpos : 0 < compensator sc t st x := mul_pos (shortWeight_pos plan t x) (hlong x)
  have hypos : 0 < compensator sc t st y := mul_pos (shortWeight_pos plan t y) (hlong y)
  have hz (z : Point) : compensator sc (t + 1) out z ≠ 0 := by
    have hOut : out.longSurvival z = st.longSurvival z * longRatio plan t st z :=
      transition_longSurvival_eq_mul_survivalProduct sc t st bits z
    unfold compensator
    rw [hOut]
    exact mul_ne_zero (shortWeight_pos plan (t + 1) z).ne' (mul_ne_zero (hlong z).ne' (hR z))
  have hn' : (plan.side : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have ha (z : Point) (h : ℕ) : actualVertex plan t h st z bits =
      if OpenFlipWitness.IsOpen (out.raw : Set Point) z then vertexHarmonic plan out.raw (t + 1) h z *
        (compensator sc t st z / compensator sc (t + 1) out z) else 0 := rfl
  rw [ha x h₁, ha y h₂]
  by_cases hx : OpenFlipWitness.IsOpen (out.raw : Set Point) x
  · by_cases hy : OpenFlipWitness.IsOpen (out.raw : Set Point) y
    · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left hx, ite_eq_left hy]
      change _ * _ / ((plan.side : ℝ) ^ 2 * compensator sc (t + 1) out x * compensator sc (t + 1) out y) =
        _ * (compensator sc t st x / compensator sc (t + 1) out x) *
          (_ * (compensator sc t st y / compensator sc (t + 1) out y)) /
          ((plan.side : ℝ) ^ 2 * compensator sc t st x * compensator sc t st y)
      field_simp [hn', hxpos.ne', hypos.ne', hz x, hz y]
    · rw [ite_eq_right (fun h => hy h.2), ite_eq_right hy, mul_zero, zero_div]
  · rw [ite_eq_right (fun h => hx h.1), ite_eq_right hx, zero_mul, zero_div]

open scoped Classical in
theorem twoHorizon_actual_drift_le (plan : Plan) (A t h₁ h₂ : ℕ) (st : State)
    (center : Point) (i j : ℕ) {B : ℝ} (E₁ E₂ : Point → ℝ)
    (hn : 0 < plan.side) (hinc : 0 ≤ plan.increment t) (hlong : ∀ z, 0 < st.longSurvival z)
    (hR : ∀ z, longRatio plan t st z ≠ 0)
    (hB₁ : ∀ z bits, vertexProxy plan t h₁ st z bits ∈ Set.Icc 0 B)
    (hB₂ : ∀ z bits, vertexProxy plan t h₂ st z bits ∈ Set.Icc 0 B)
    (hOld : ∀ z, OpenFlipWitness.IsOpen (st.raw : Set Point) z →
      vertexHarmonic plan st.raw t h₂ z ∈ Set.Icc 0 B)
    (hE₁ : ∀ z, OpenFlipWitness.IsOpen (st.raw : Set Point) z →
      |(∏ d ∈ shortDirections plan.cutoff, ∑ bits, roundLaw (schedule plan) t st bits *
        compensatedShortFactor plan t h₁ st z d (shortLineHits plan t st z d bits)) -
        vertexHarmonic plan st.raw t h₁ z| ≤ E₁ z)
    (hE₂ : ∀ z, OpenFlipWitness.IsOpen (st.raw : Set Point) z →
      |(∏ d ∈ shortDirections plan.cutoff, ∑ bits, roundLaw (schedule plan) t st bits *
        compensatedShortFactor plan t h₂ st z d (shortLineHits plan t st z d bits)) -
        vertexHarmonic plan st.raw t h₂ z| ≤ E₂ z) :
    let sc := schedule plan
    let D := (shortDirections plan.side).filter (fun d => A < directionSize d)
    let P := fun d => (NibbleCertifiedLongExposure.roundLinePairs plan center d i j).filter fun p =>
      OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧ OpenFlipWitness.IsOpen (st.raw : Set Point) p.2
    |expectationFrom sc (fun s => twoHorizonLongWeight plan A (t + 1) h₁ h₂ s center i j) 1 t st -
      twoHorizonLongWeight plan A t h₁ h₂ st center i j| ≤
      ∑ d ∈ D, ∑ p ∈ P d, pairDriftCost plan t st p.1 p.2 B (E₁ p.1) (E₂ p.2) /
        pairDenominator plan t st p.1 p.2 := by
  classical
  intro sc D P
  let pLaw := roundProbs sc t st
  let A' (p : Point × Point) (bits : sc.grid → Bool) :=
    actualVertex plan t h₁ st p.1 bits * actualVertex plan t h₂ st p.2 bits
  let H' (p : Point × Point) := vertexHarmonic plan st.raw t h₁ p.1 * vertexHarmonic plan st.raw t h₂ p.2
  let w' (p : Point × Point) := pairDenominator plan t st p.1 p.2
  have hRound : expectationFrom sc (fun s => twoHorizonLongWeight plan A (t + 1) h₁ h₂ s center i j) 1 t st =
      ∑ d ∈ D, ∑ p ∈ P d, expect pLaw (A' p) / w' p := by
    have he (bits : sc.grid → Bool) :
        twoHorizonLongWeight plan A (t + 1) h₁ h₂ (transition sc t st bits) center i j =
          ∑ d ∈ D, ∑ p ∈ P d, A' p bits / w' p := by
      rw [show transition sc t st bits = advance sc t st (liftBits sc.grid bits) from rfl,
        twoHorizonLongWeight_advance_eq_sum]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p _ => ?_
      exact actualPair_scaled plan t h₁ h₂ st p.1 p.2 bits hn hlong hR
    change expect pLaw (fun bits =>
      twoHorizonLongWeight plan A (t + 1) h₁ h₂ (transition sc t st bits) center i j) = _
    simp only [he, expect_sum, div_eq_mul_inv, expect_mul_const]
  have hOldEq : twoHorizonLongWeight plan A t h₁ h₂ st center i j =
      ∑ d ∈ D, ∑ p ∈ P d, H' p / w' p := rfl
  rw [hRound, hOldEq, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have hOpen := (Finset.mem_filter.mp hp).2
  have hw : 0 < w' p := pairDenominator_pos plan t st p.1 p.2 hn (hlong p.1) (hlong p.2)
  rw [abs_div, abs_of_pos hw]
  refine div_le_div_of_nonneg_right ?_ hw.le
  exact pair_actual_drift_le plan t h₁ h₂ st p.1 p.2 hinc hlong (hR _) (hR _)
    hOpen.1 hOpen.2 (hB₁ _) (hB₂ _) (hOld _ hOpen.2) (hE₁ _ hOpen.1) (hE₂ _ hOpen.2)

end NibbleG4PredictableStep
