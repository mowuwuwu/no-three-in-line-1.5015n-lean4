import NibbleCertifiedLongExposure
import NibblePhiBounds

open GridLineSupports RawNibbleProcess NibbleClockWeights NibbleDirectionSupports
open NibbleGammaSystem NibblePhiBounds NibbleCertifiedLongExposure NibbleGammaEventOne
open PrimitiveLineDivisors
open scoped BigOperators Classical

namespace NibbleLongHarmonicObservables

/-- The statistics of the state used by the leave-one-out observable.
Only the erased raw set and the existing survival function enter its value. -/
def leaveOutState (st : State) (v : Point) : State :=
  ⟨st.raw.erase v, st.longSurvival, fun _ => 0⟩

noncomputable def vertexHarmonic (plan : Plan) (raw : Finset Point)
    (t horizon : ℕ) (w : Point) : ℝ :=
  phiProduct plan t horizon w (fun d => (lineSupport raw w d).card)

theorem vertexHarmonic_terminal (plan : Plan) (raw : Finset Point) (t : ℕ) (w : Point)
    (hw : OpenFlipWitness.IsOpen (raw : Set Point) w) : vertexHarmonic plan raw t t w = 1 := by
  apply phiProduct_horizon
  intro d hd
  refine lt_of_le_of_lt (Finset.card_le_one_iff.mpr ?_) (by decide)
  intro a b ha hb
  by_contra hab
  obtain ⟨ha₀, hda⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb₀, hdb⟩ := Finset.mem_filter.mp hb
  let w' := pointAt w d 1
  have hne : w ≠ w' := by
    intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp [w', pointAt] at h₁ h₂
    have hd₀ : d = (0, 0) := Prod.ext (by omega) (by omega)
    have hprim := (Finset.mem_filter.mp hd).2.1
    rw [hd₀] at hprim
    norm_num at hprim
  have hrebase (x : Point) : det w w' x = detFromLine w d x := by
    simp [w', det, detFromLine, pointAt]
  have hz : det a b w = 0 :=
    (det_collinear_trans hne hab ((hrebase a).trans hda) ((hrebase b).trans hdb)).2 (det_self_left _ _)
  apply hw.2 a (Finset.mem_of_mem_erase ha₀) b (Finset.mem_of_mem_erase hb₀) hab
  unfold det at hz ⊢
  linear_combination (norm := ring_nf) hz

noncomputable def leaveOutLongWeight (plan : Plan) (A t horizon : ℕ) (st : State)
    (v : Point) (rect : Finset Point) : ℝ :=
  let sc := schedule plan
  let sv := leaveOutState st v
  ∑ w ∈ activeLongNeighborhood sc t sv A v rect,
    vertexHarmonic plan sv.raw t horizon w / ((sc.side : ℝ) * compensator sc t sv w)

theorem leaveOutLongWeight_advance_congr (plan : Plan) (A t horizon : ℕ) (st : State)
    (v : Point) (rect : Finset Point) (bits bits' : Point → Bool)
    (hbits : ∀ w ≠ v, bits w = bits' w) :
    leaveOutLongWeight plan A (t + 1) horizon (advance (schedule plan) t st bits) v rect =
      leaveOutLongWeight plan A (t + 1) horizon (advance (schedule plan) t st bits') v rect := by
  have he : leaveOutState (advance (schedule plan) t st bits) v =
      leaveOutState (advance (schedule plan) t st bits') v := by
    simp only [leaveOutState, advance, State.mk.injEq, eq_self, and_true]
    ext w
    simp only [Finset.mem_erase, Finset.mem_union, drawn, Finset.mem_filter]
    by_cases hw : w = v
    · simp [hw]
    · simp only [hbits w hw]
  unfold leaveOutLongWeight
  rw [he]

theorem leaveOutLongWeight_initial (plan : Plan) (A horizon : ℕ) (v : Point) (rect : Finset Point) :
    leaveOutLongWeight plan A 0 horizon initial v rect = 0 := by
  simp [leaveOutLongWeight, activeLongNeighborhood, leaveOutState, initial, witnesses]

theorem leaveOutLongWeight_terminal (plan : Plan) (A t : ℕ) (st : State)
    (v : Point) (rect : Finset Point) (hv : v ∉ st.raw) :
    leaveOutLongWeight plan A t t st v rect =
      ∑ w ∈ activeLongNeighborhood (schedule plan) t st A v rect,
        1 / (((schedule plan).side : ℝ) * compensator (schedule plan) t st w) := by
  let sv := leaveOutState st v
  have hr : sv.raw = st.raw := Finset.erase_eq_of_notMem hv
  have he : activeLongNeighborhood (schedule plan) t sv A v rect =
      activeLongNeighborhood (schedule plan) t st A v rect := by
    ext w
    simp only [activeLongNeighborhood, Finset.mem_filter, mem_openInRectangle, hr]
    have hw : witnesses sv v w = witnesses st v w := by
      unfold witnesses
      rw [hr]
    rw [hw]
  unfold leaveOutLongWeight
  dsimp only
  change (∑ w ∈ activeLongNeighborhood (schedule plan) t sv A v rect, _) = _
  rw [he]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw' := (mem_openInRectangle _ _ _ _).mp (Finset.mem_filter.mp hw).1
  rw [vertexHarmonic_terminal plan sv.raw t w (by rw [hr]; exact hw'.2.2)]
  rfl

/-- Once the center is raw, a candidate cannot share its line with a
second raw point. Hence its contribution to later exposure vanishes. -/
theorem longBlockers_eq_empty_of_center_raw (sc : Schedule) (t : ℕ) (st : State)
    (v : Point) (hv : v ∈ st.raw) : longBlockers sc t st v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hc, _, _, hcard⟩ := Finset.mem_filter.mp hw
  obtain ⟨z, hz⟩ : (witnesses st v w).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hzraw, hzv, hdet⟩ := Finset.mem_filter.mp hz
  have hop := ((mem_candidates_iff sc t st w).mp hc).2.2
  apply hop.2 v hv z hzraw hzv.symm
  unfold det at hdet ⊢
  linear_combination -hdet

theorem longBlockers_eq_empty_after_center_draw (sc : Schedule) (bits : ℕ → Point → Bool)
    {r t : ℕ} (hrt : r ≤ t) (v : Point) (hv : v ∈ (run sc bits r).raw) :
    longBlockers sc t (run sc bits t) v = ∅ :=
  longBlockers_eq_empty_of_center_raw sc t _ v (run_raw_mono sc bits hrt hv)

/-- The two-horizon observable uses ordered off-diagonal pairs, with the
first and second endpoints separately restricted to their round rectangles. -/
noncomputable def twoHorizonLongWeight (plan : Plan) (A t h₁ h₂ : ℕ) (st : State)
    (v : Point) (i j : ℕ) : ℝ :=
  let sc := schedule plan
  ∑ d ∈ (shortDirections plan.side).filter (fun d => A < directionSize d),
    ∑ p ∈ (roundLinePairs plan v d i j).filter (fun p =>
      OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧ OpenFlipWitness.IsOpen (st.raw : Set Point) p.2),
      (vertexHarmonic plan st.raw t h₁ p.1 * vertexHarmonic plan st.raw t h₂ p.2) /
        ((plan.side : ℝ) ^ 2 * compensator sc t st p.1 * compensator sc t st p.2)

theorem twoHorizonLongWeight_initial (plan : Plan) (A h₁ h₂ : ℕ) (v : Point) (i j : ℕ) :
    twoHorizonLongWeight plan A 0 h₁ h₂ initial v i j = discreteLongPairWeight plan A v i j := by
  unfold twoHorizonLongWeight discreteLongPairWeight
  dsimp only
  refine Finset.sum_congr rfl fun d _ => ?_
  have hopen (w : Point) : OpenFlipWitness.IsOpen (initial.raw : Set Point) w := by
    simp [OpenFlipWitness.IsOpen, initial]
  have hinit (h : ℕ) (w : Point) : vertexHarmonic plan initial.raw 0 h w = 1 := by
    simpa [vertexHarmonic, lineSupport, lineVertices, initial] using phiProduct_initial plan h w
  simp [hopen, hinit, schedule_compensator_initial, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem twoHorizonLongWeight_first_terminal (plan : Plan) (A t h : ℕ) (st : State)
    (v : Point) (i j : ℕ) :
    twoHorizonLongWeight plan A t t h st v i j =
      ∑ d ∈ (shortDirections plan.side).filter (fun d => A < directionSize d),
        ∑ p ∈ (roundLinePairs plan v d i j).filter (fun p =>
          OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧ OpenFlipWitness.IsOpen (st.raw : Set Point) p.2),
          vertexHarmonic plan st.raw t h p.2 /
            ((plan.side : ℝ) ^ 2 * compensator (schedule plan) t st p.1 *
              compensator (schedule plan) t st p.2) := by
  unfold twoHorizonLongWeight
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p hp => ?_
  rw [vertexHarmonic_terminal plan st.raw t p.1 (Finset.mem_filter.mp hp).2.1, one_mul]

/-- Fix the set of summands before revealing the round. The surviving
ordered pairs contribute their updated harmonic weights. -/
theorem twoHorizonLongWeight_advance_eq_sum (plan : Plan) (A t h₁ h₂ : ℕ) (st : State)
    (v : Point) (i j : ℕ) (bits : Point → Bool) :
    let sc := schedule plan
    let out := advance sc t st bits
    twoHorizonLongWeight plan A (t + 1) h₁ h₂ out v i j =
      ∑ d ∈ (shortDirections plan.side).filter (fun d => A < directionSize d),
        ∑ p ∈ (roundLinePairs plan v d i j).filter (fun p =>
          OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧ OpenFlipWitness.IsOpen (st.raw : Set Point) p.2),
          if OpenFlipWitness.IsOpen (out.raw : Set Point) p.1 ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) p.2 then
            (vertexHarmonic plan out.raw (t + 1) h₁ p.1 * vertexHarmonic plan out.raw (t + 1) h₂ p.2) /
              ((plan.side : ℝ) ^ 2 * compensator sc (t + 1) out p.1 * compensator sc (t + 1) out p.2)
          else 0 := by
  intro sc out
  unfold twoHorizonLongWeight
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : OpenFlipWitness.IsOpen (out.raw : Set Point) p.1 ∧ OpenFlipWitness.IsOpen (out.raw : Set Point) p.2
  · have hsub : (st.raw : Set Point) ⊆ (out.raw : Set Point) := advance_raw_subset sc t st bits
    have hold : OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧ OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 :=
      ⟨OpenFlipWitness.isOpen_of_subset hsub h.1, OpenFlipWitness.isOpen_of_subset hsub h.2⟩
    simp only [ite_eq_left h, ite_eq_left hold]
    rfl
  · simp only [ite_eq_right h, ite_self]

end NibbleLongHarmonicObservables
