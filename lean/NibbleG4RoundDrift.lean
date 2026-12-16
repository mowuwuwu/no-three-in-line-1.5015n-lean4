import NibbleLongHarmonicObservables
import NibbleDirectionIndependence
import NibbleHarmonicStep
import SubPoissonDominance
import NibbleRoundDriftProbability

/-! Round-start factorizations for the two-horizon predictable drift in §4.4. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights
open NibbleDirectionSupports NibbleDirectionIndependence NibblePhiBounds
open NibbleLongHarmonicObservables NibbleOverlapFactors SubPoissonDominance
open PrimitiveLineDivisors Bench.Tier1ODE
open PrefixBernoulli NibbleMedDirectionBudget NibbleRoundDriftProbability NibbleGammaSystem
open scoped BigOperators

namespace NibbleG4RoundDrift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

noncomputable def compensatedShortFactor (plan : Plan) (t horizon : ℕ) (st : State)
    (x d : Point) (hits : ℕ) : ℝ :=
  shortLineHarmonic plan (t + 1) horizon x d ((lineSupport st.raw x d).card + hits) *
    (psi (clock (load plan x d t)) / psi (clock (load plan x d (t + 1))))

noncomputable def avoidLong (plan : Plan) (t : ℕ) (st : State) (x : Point)
    (bits : (schedule plan).grid → Bool) : ℝ := by
  classical
  exact if ∀ z ∈ liftGrid (schedule plan).grid (longBlockers (schedule plan) t st x), bits z = false then 1 else 0

noncomputable def longRatio (plan : Plan) (t : ℕ) (st : State) (x : Point) : ℝ :=
  survivalProduct (fun z : (schedule plan).grid => sampling (schedule plan) t st z.val)
    (liftGrid (schedule plan).grid (longBlockers (schedule plan) t st x))

/-- The one-vertex weight with long active blockers forbidden. Short-line
closing events are incorporated in the zero values of the harmonic factors. -/
noncomputable def vertexProxy (plan : Plan) (t horizon : ℕ) (st : State) (x : Point)
    (bits : (schedule plan).grid → Bool) : ℝ :=
  (avoidLong plan t st x bits / longRatio plan t st x) *
    ∏ d ∈ shortDirections plan.cutoff,
      compensatedShortFactor plan t horizon st x d (shortLineHits plan t st x d bits)

theorem lineSupport_transition_card (plan : Plan) (t : ℕ) (st : State) (x d : Point)
    (bits : (schedule plan).grid → Bool) :
    (lineSupport (transition (schedule plan) t st bits).raw x d).card =
      (lineSupport st.raw x d).card + shortLineHits plan t st x d bits := by
  let sc := schedule plan
  let W := drawn sc t st (liftBits sc.grid bits)
  have hsplit : lineSupport (transition sc t st bits).raw x d =
      lineSupport st.raw x d ∪ lineSupport W x d := by
    ext z
    change z ∈ lineSupport (st.raw ∪ W) x d ↔ _
    simp only [lineSupport, lineVertices, Finset.mem_erase, Finset.mem_filter, Finset.mem_union]
    tauto
  have hdisj : Disjoint (lineSupport st.raw x d) (lineSupport W x d) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    apply Finset.disjoint_left.mp (drawn_disjoint_raw sc t st (liftBits sc.grid bits))
    · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hz').1).2
    · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).2
  change (lineSupport (transition sc t st bits).raw x d).card = _
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  symm
  unfold shortLineHits
  refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
  · intro z hz
    simp only [candidateLineSupport, Finset.mem_filter] at hz
    obtain ⟨⟨_, hline⟩, hbit⟩ := hz
    have hpoint := Finset.mem_erase.mp (Finset.mem_filter.mp hline).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpoint.1,
      Finset.mem_filter.mpr ⟨hpoint.2, (liftBits_at sc.grid bits z).trans hbit⟩⟩,
      (Finset.mem_filter.mp hline).2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro z hz
    obtain ⟨hzW, hzdet⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzx, hzdraw⟩ := Finset.mem_erase.mp hzW
    obtain ⟨hzcand, hzbit⟩ := Finset.mem_filter.mp hzdraw
    let y : sc.grid := ⟨z, ((mem_candidates_iff sc t st z).mp hzcand).1⟩
    refine ⟨y, ?_, rfl⟩
    simp only [candidateLineSupport, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzx, hzcand⟩, hzdet⟩,
      (liftBits_at sc.grid bits y).symm.trans hzbit⟩

theorem compensatedShortProduct_eq (plan : Plan) (t horizon : ℕ) (st : State) (x : Point)
    (bits : (schedule plan).grid → Bool) :
    (∏ d ∈ shortDirections plan.cutoff,
      compensatedShortFactor plan t horizon st x d (shortLineHits plan t st x d bits)) =
      vertexHarmonic plan (transition (schedule plan) t st bits).raw (t + 1) horizon x *
        (shortWeight plan t x / shortWeight plan (t + 1) x) := by
  unfold vertexHarmonic phiProduct shortWeight
  rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d _
  beta_reduce
  rw [lineSupport_transition_card plan t st x d bits]
  rfl

private theorem short_support_disjoint_long (plan : Plan) (t : ℕ) (st : State)
    (x d : Point) (hd : d ∈ shortDirections plan.cutoff) :
    Disjoint (candidateLineSupport plan t st x d)
      (liftGrid (schedule plan).grid (longBlockers (schedule plan) t st x)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz hl
  have hline := (Finset.mem_filter.mp hz).2
  have hdet := (Finset.mem_filter.mp hline).2
  have hzx := (Finset.mem_erase.mp (Finset.mem_filter.mp hline).1).1
  have hlong := (Finset.mem_filter.mp ((mem_liftGrid _ _ _).mp hl)).2.2.1
  have hprim := (Finset.mem_filter.mp hd).2.1
  have hdir : x ≠ pointAt x d 1 := by
    intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp [pointAt] at h₁ h₂
    rw [show d = (0, 0) from Prod.ext (by omega) (by omega)] at hprim
    simp at hprim
  have hdet' : det x (pointAt x d 1) z = 0 := by
    simpa [det, detFromLine, pointAt] using hdet
  have hsize : stepSize x (pointAt x d 1) = directionSize d := by
    simp [stepSize, displacementGCD, pointAt, hprim]
  have he := NibbleGammaSystem.stepSize_eq_of_det_zero hdir hzx.symm hdet'
  exact (not_lt_of_ge ((mem_shortDirections_iff.mp hd).1))
    (by simpa [schedule, ← he, hsize] using hlong)

theorem vertexProxy_expect (plan : Plan) (t horizon : ℕ) (st : State) (x : Point)
    (hRatio : longRatio plan t st x ≠ 0) :
    (∑ bits, roundLaw (schedule plan) t st bits * vertexProxy plan t horizon st x bits) =
      ∏ d ∈ shortDirections plan.cutoff, ∑ bits, roundLaw (schedule plan) t st bits *
        compensatedShortFactor plan t horizon st x d (shortLineHits plan t st x d bits) := by
  let sc := schedule plan
  let D := shortDirections plan.cutoff
  let L := liftGrid (schedule plan).grid (longBlockers sc t st x)
  let S := D.biUnion (candidateLineSupport plan t st x)
  let short (bits : (schedule plan).grid → Bool) := ∏ d ∈ D,
    compensatedShortFactor plan t horizon st x d (shortLineHits plan t st x d bits)
  let long (bits : (schedule plan).grid → Bool) := avoidLong plan t st x bits / longRatio plan t st x
  have hdisj : Disjoint L S := by
    apply Finset.disjoint_left.mpr
    intro z hz hzs
    obtain ⟨d, hd, hzd⟩ := Finset.mem_biUnion.mp hzs
    exact Finset.disjoint_left.mp (short_support_disjoint_long plan t st x d hd) hzd hz
  have hlocalL : IsLocal L long := by
    classical
    intro bits other he
    have ha : (∀ z ∈ L, bits z = false) ↔ (∀ z ∈ L, other z = false) := by
      constructor <;> intro h z hz
      · rw [← he z hz, h z hz]
      · rw [he z hz, h z hz]
    change (if ∀ z ∈ L, bits z = false then (1 : ℝ) else 0) / longRatio plan t st x =
      (if ∀ z ∈ L, other z = false then (1 : ℝ) else 0) / longRatio plan t st x
    simp only [ha]
  have hlocalS : IsLocal S short := by
    intro bits other he
    apply Finset.prod_congr rfl
    intro d hd
    unfold shortLineHits
    congr 2
    exact Finset.filter_congr fun z hz => by rw [he z (Finset.mem_biUnion.mpr ⟨d, hd, hz⟩)]
  change (∑ bits, roundLaw sc t st bits * (long bits * short bits)) = _
  rw [show (∑ bits, roundLaw sc t st bits * (long bits * short bits)) =
      (∑ bits, roundLaw sc t st bits * long bits) *
        (∑ bits, roundLaw sc t st bits * short bits) from
      law_expect_mul_of_disjoint _ L S long short hdisj hlocalL hlocalS]
  have hlong : (∑ bits, roundLaw sc t st bits * long bits) = 1 := by
    classical
    have hcyl := include_avoid_cylinder (fun z : (schedule plan).grid => sampling sc t st z.val)
      ∅ L (Finset.disjoint_empty_left L)
    simp only [Finset.notMem_empty, false_implies, implies_true, true_and,
      Finset.prod_empty, one_mul] at hcyl
    let p (z : sc.grid) := sampling sc t st z.val
    have habs : expect p (avoidLong plan t st x) = longRatio plan t st x := by
      change (∑ bits : sc.grid → Bool, law p bits *
        (if ∀ z ∈ L, bits z = false then (1 : ℝ) else 0)) = ∏ z ∈ L, (1 - p z)
      simpa only [mul_ite, mul_one, mul_zero] using hcyl
    change expect p (fun bits => avoidLong plan t st x bits / longRatio plan t st x) = 1
    simp only [div_eq_mul_inv, expect_mul_const, habs, mul_inv_cancel₀ hRatio]
  rw [hlong, one_mul]
  exact round_expect_prod_shortLineHits plan t st x (compensatedShortFactor plan t horizon st x)

/-- The raw vertex contribution after a round, scaled by its old compensator. -/
noncomputable def actualVertex (plan : Plan) (t horizon : ℕ) (st : State) (x : Point)
    (bits : (schedule plan).grid → Bool) : ℝ := by
  classical
  let sc := schedule plan
  let out := transition sc t st bits
  exact if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
    vertexHarmonic plan out.raw (t + 1) horizon x *
      (compensator sc t st x / compensator sc (t + 1) out x) else 0

noncomputable def proxySupport (plan : Plan) (t : ℕ) (st : State) (x : Point) : Finset (schedule plan).grid :=
  liftGrid (schedule plan).grid (longBlockers (schedule plan) t st x) ∪
    (shortDirections plan.cutoff).biUnion (candidateLineSupport plan t st x)

theorem vertexProxy_local (plan : Plan) (t horizon : ℕ) (st : State) (x : Point) :
    IsLocal (proxySupport plan t st x) (vertexProxy plan t horizon st x) := by
  classical
  intro bits other he
  unfold vertexProxy
  congr 1
  · unfold avoidLong
    have ha : (∀ z ∈ liftGrid (schedule plan).grid (longBlockers (schedule plan) t st x), bits z = false) ↔
        (∀ z ∈ liftGrid (schedule plan).grid (longBlockers (schedule plan) t st x), other z = false) := by
      constructor <;> intro h z hz
      · rw [← he z (Finset.mem_union_left _ hz), h z hz]
      · rw [he z (Finset.mem_union_left _ hz), h z hz]
    simp only [ha]
  · refine Finset.prod_congr rfl fun d hd => ?_
    unfold shortLineHits
    have hh : ∀ z ∈ candidateLineSupport plan t st x d, bits z = other z := fun z hz =>
      he z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, hd, hz⟩))
    congr 2
    ext z
    simp only [Finset.mem_filter]
    exact and_congr_right fun hz => by rw [hh z hz]

theorem actualVertex_eq_proxy_of_open (plan : Plan) (t horizon : ℕ) (st : State) (x : Point)
    (bits : (schedule plan).grid → Bool) (hlong : st.longSurvival x ≠ 0) (hR : longRatio plan t st x ≠ 0)
    (hopen : OpenFlipWitness.IsOpen ((transition (schedule plan) t st bits).raw : Set Point) x) :
    actualVertex plan t horizon st x bits = vertexProxy plan t horizon st x bits := by
  classical
  let sc := schedule plan
  let L := liftGrid (schedule plan).grid (longBlockers sc t st x)
  have havoid : ∀ z ∈ L, bits z = false := by
    intro z hz
    have hblock := (mem_liftGrid _ _ _).mp hz
    have hdisj := RawNibbleOverlap.open_after_avoids_blockers sc t st (liftBits sc.grid bits) hopen
    cases hb : bits z
    · rfl
    · exfalso
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hblock).1, (liftBits_at sc.grid bits z).trans hb⟩)
        hblock
  unfold actualVertex vertexProxy avoidLong
  dsimp only
  rw [ite_eq_left hopen, ite_eq_left havoid, compensatedShortProduct_eq]
  unfold compensator
  rw [transition_longSurvival_eq_mul_survivalProduct sc t st bits x]
  change _ * ((shortWeight plan t x * st.longSurvival x) /
    (shortWeight plan (t + 1) x * (st.longSurvival x * longRatio plan t st x))) = _
  field_simp [(shortWeight_pos plan (t + 1) x).ne', hlong, hR]

theorem open_lineSupport_card_lt_two (plan : Plan) (raw : Finset Point) (t : ℕ) (x : Point)
    (hopen : OpenFlipWitness.IsOpen (raw : Set Point) x) (d : Point)
    (hd : d ∈ shortDirections plan.cutoff) : (lineSupport raw x d).card < 2 := by
  by_contra! hbad
  have h := vertexHarmonic_terminal plan raw t x hopen
  unfold vertexHarmonic phiProduct at h
  have hzero : shortLineHarmonic plan t t x d ((lineSupport raw x d).card) = 0 :=
    NibbleHarmonicStep.harmonic_of_two_le hbad _ _
  rw [Finset.prod_eq_zero hd hzero] at h
  norm_num at h

private theorem exists_short_direction {A : ℕ} {x z : Point} (hne : z ≠ x)
    (hstep : stepSize x z ≤ A) : ∃ d ∈ shortDirections A, detFromLine x d z = 0 := by
  let dx : ℤ := z.1 - x.1
  let dy : ℤ := z.2 - x.2
  let g : ℕ := displacementGCD x z
  have hg : 0 < g := by
    by_cases hx : dx = 0
    · have hy : dy ≠ 0 := fun h => hne (Prod.ext (by omega) (by omega))
      exact Int.gcd_pos_of_ne_zero_right dx hy
    · exact Int.gcd_pos_of_ne_zero_left dy hx
  let e : Point := (dx / (g : ℤ), dy / (g : ℤ))
  have he : Int.gcd e.1 e.2 = 1 := Int.gcd_ediv_gcd_ediv_gcd hg
  have hx : dx = (g : ℤ) * e.1 := (Int.mul_ediv_cancel' (Int.gcd_dvd_left dx dy)).symm
  have hy : dy = (g : ℤ) * e.2 := (Int.mul_ediv_cancel' (Int.gcd_dvd_right dx dy)).symm
  have hsize : directionSize e = stepSize x z := by
    change max e.1.natAbs e.2.natAbs = max dx.natAbs dy.natAbs / g
    have hxa := congrArg Int.natAbs hx
    have hya := congrArg Int.natAbs hy
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hxa hya
    rw [hxa, hya, Nat.mul_max_mul_left, Nat.mul_div_cancel_left _ hg]
  have hdet : detFromLine x e z = 0 := by
    change e.1 * dy - e.2 * dx = 0
    rw [hx, hy]
    ring
  rcases lt_trichotomy 0 e.1 with hpos | hzero | hneg
  · exact ⟨e, mem_shortDirections_iff.mpr ⟨hsize.le.trans hstep, he, Or.inl hpos⟩, hdet⟩
  · have hdy : dx = 0 := by rw [hx, ← hzero, mul_zero]
    have hbound : 1 ≤ A := by
      have habs : e.2.natAbs = 1 := by simpa [← hzero] using he
      calc
        1 = e.2.natAbs := habs.symm
        _ ≤ directionSize e := le_max_right _ _
        _ ≤ A := hsize.le.trans hstep
    exact ⟨(0, 1), mem_shortDirections_iff.mpr ⟨by simpa [directionSize] using hbound,
      by decide, Or.inr rfl⟩, by unfold detFromLine dx at *; dsimp; omega⟩
  · let d : Point := (-e.1, -e.2)
    exact ⟨d, mem_shortDirections_iff.mpr ⟨by simpa [d, directionSize] using hsize.le.trans hstep,
      by simpa [d, Int.gcd] using he, Or.inl (by simpa [d] using neg_pos.mpr hneg)⟩,
      by simp only [d, detFromLine] at hdet ⊢; linear_combination -hdet⟩

private theorem shortLine_spans_of_det_zero {x z a d : Point} (hzx : z ≠ x)
    (hd : detFromLine x d z = 0) (ha : det x z a = 0) : detFromLine x d a = 0 := by
  have h₁ : (z.1 - x.1) * detFromLine x d a = 0 := by
    unfold det detFromLine at *
    linear_combination d.1 * ha + (a.1 - x.1) * hd
  have h₂ : (z.2 - x.2) * detFromLine x d a = 0 := by
    unfold det detFromLine at *
    linear_combination d.2 * ha + (a.2 - x.2) * hd
  by_contra hn
  exact hzx (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hn))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hn)))

private theorem witnesses_card_eq_one_of_open (st : State) {x z a : Point}
    (hopen : OpenFlipWitness.IsOpen (st.raw : Set Point) x) (hzx : z ≠ x)
    (ha : a ∈ st.raw) (hcol : det x z a = 0) : (witnesses st x z).card = 1 := by
  have hwit : a ∈ witnesses st x z := Finset.mem_filter.mpr
    ⟨ha, fun h => hopen.1 (h ▸ ha), hcol⟩
  apply le_antisymm _ (Finset.card_pos.mpr ⟨a, hwit⟩)
  refine Finset.card_le_one_iff.mpr fun {b c} hb hc => ?_
  by_contra hbc
  obtain ⟨hbraw, _, hbdet⟩ := Finset.mem_filter.mp hb
  obtain ⟨hcraw, _, hcdet⟩ := Finset.mem_filter.mp hc
  have hdet := (det_collinear_trans hzx.symm hbc hbdet hcdet).2 (det_self_left _ _)
  apply hopen.2 b hbraw c hcraw hbc
  unfold det at hdet ⊢
  linear_combination (norm := ring_nf) hdet

theorem vertexProxy_zero_of_mixed_witness (plan : Plan) (t horizon : ℕ) (st : State) (x : Point)
    (bits : (schedule plan).grid → Bool) (hopen : OpenFlipWitness.IsOpen (st.raw : Set Point) x)
    {z a : Point} (hz : z ∈ drawn (schedule plan) t st (liftBits (schedule plan).grid bits))
    (hzx : z ≠ x) (ha : a ∈ st.raw) (hcol : det x z a = 0) :
    vertexProxy plan t horizon st x bits = 0 := by
  classical
  let sc := schedule plan
  by_cases hlong : plan.cutoff < stepSize x z
  · have hzc := (Finset.mem_filter.mp hz).1
    let z' : (schedule plan).grid := ⟨z, ((mem_candidates_iff sc t st z).mp hzc).1⟩
    have hblocked : z ∈ longBlockers sc t st x := Finset.mem_filter.mpr
      ⟨hzc, hzx, hlong, witnesses_card_eq_one_of_open st hopen hzx ha hcol⟩
    have hbit : bits z' = true := (liftBits_at sc.grid bits z').symm.trans (Finset.mem_filter.mp hz).2
    have hfail : ¬ ∀ w ∈ liftGrid (schedule plan).grid (longBlockers sc t st x), bits w = false := by
      intro h
      exact Bool.noConfusion (hbit.symm.trans (h z' ((mem_liftGrid _ _ _).mpr hblocked)))
    have hzero : avoidLong plan t st x bits = 0 := ite_eq_right hfail
    unfold vertexProxy
    rw [hzero, zero_div, zero_mul]
  · obtain ⟨d, hd, hdcol⟩ := exists_short_direction hzx (le_of_not_gt hlong)
    have had := shortLine_spans_of_det_zero hzx hdcol hcol
    let out := transition sc t st bits
    have ha' : a ∈ lineSupport out.raw x d := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨fun h => hopen.1 (h ▸ ha), Finset.mem_union_left _ ha⟩, had⟩
    have hz' : z ∈ lineSupport out.raw x d := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hzx, Finset.mem_union_right _ hz⟩, hdcol⟩
    have hne : z ≠ a := fun h => Finset.disjoint_left.mp
      (drawn_disjoint_raw sc t st (liftBits sc.grid bits)) hz (h ▸ ha)
    have htwo : 2 ≤ (lineSupport out.raw x d).card := by
      have hsub : ({z, a} : Finset Point) ⊆ lineSupport out.raw x d := by
        simpa [Finset.insert_subset_iff] using And.intro hz' ha'
      simpa [Finset.card_insert_of_notMem, hne] using Finset.card_le_card hsub
    rw [lineSupport_transition_card] at htwo
    have hzero : compensatedShortFactor plan t horizon st x d (shortLineHits plan t st x d bits) = 0 := by
      unfold compensatedShortFactor shortLineHarmonic
      rw [NibbleHarmonicStep.harmonic_of_two_le htwo, zero_mul]
    unfold vertexProxy
    rw [Finset.prod_eq_zero hd hzero, mul_zero]

/-- If the actual process closes an old open point, its proxy can charge a
nonzero value only when the point itself is drawn or two new draws are collinear through it. -/
theorem actualVertex_eq_proxy_of_no_fresh_witness (plan : Plan) (t horizon : ℕ) (st : State)
    (x : Point) (bits : (schedule plan).grid → Bool) (hlong : st.longSurvival x ≠ 0)
    (hR : longRatio plan t st x ≠ 0) (hopen : OpenFlipWitness.IsOpen (st.raw : Set Point) x)
    (hself : x ∉ drawn (schedule plan) t st (liftBits (schedule plan).grid bits))
    (hpair : ∀ z ∈ drawn (schedule plan) t st (liftBits (schedule plan).grid bits),
      ∀ a ∈ drawn (schedule plan) t st (liftBits (schedule plan).grid bits), z ≠ a → det x z a ≠ 0) :
    actualVertex plan t horizon st x bits = vertexProxy plan t horizon st x bits := by
  classical
  by_cases hnew : OpenFlipWitness.IsOpen ((transition (schedule plan) t st bits).raw : Set Point) x
  · exact actualVertex_eq_proxy_of_open plan t horizon st x bits hlong hR hnew
  have hmixed : ∃ z ∈ drawn (schedule plan) t st (liftBits (schedule plan).grid bits),
      ∃ a ∈ st.raw, det x z a = 0 := by
    by_contra! habs
    apply hnew
    change OpenFlipWitness.IsOpen ((st.raw ∪ drawn (schedule plan) t st
      (liftBits (schedule plan).grid bits) : Finset Point) : Set Point) x
    constructor
    · intro hx
      exact (Finset.mem_union.mp hx).elim hopen.1 hself
    · intro a ha b hb hab hDet
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact hopen.2 a ha b hb hab hDet
      · apply habs b hb a ha
        unfold det at hDet ⊢
        linear_combination -hDet
      · exact habs a ha b hb hDet
      · exact hpair a ha b hb hab hDet
  obtain ⟨z, hz, a, ha, hcol⟩ := hmixed
  have hzNe : z ≠ x := fun h => hself (h ▸ hz)
  rw [vertexProxy_zero_of_mixed_witness plan t horizon st x bits hopen hz hzNe ha hcol]
  exact ite_eq_right hnew

end NibbleG4RoundDrift
