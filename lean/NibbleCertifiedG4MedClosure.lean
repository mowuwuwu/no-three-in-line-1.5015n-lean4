import NibbleCertifiedG4Active
import NibbleCertifiedMedHitTail
import NibbleMedLineGamma
import NibbleFirstFailureUnion
import NibbleCertifiedPlanMass
import NibbleG4FirstFailure

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 100000

/-! Medium-exposure closure and active-vertex wavefront infrastructure for `(G4)`:
1. Piece-interval ordering (`flatMap_take_lt_length_interval`, `round_piece_le_of_le`)
   and `activeVertices n t := ⋃_{q ∈ [t, R₀ n)} rectangle q`, ensuring both
   `rectangle t ⊆ activeVertices n t` for all `t` and `(s ≤ r, t + 1 ≤ pieceEndRound n s)`
   for every `v ∈ activeVertices n t`.
2. Eliminates `hv_not` from `NibbleCertifiedG4Closure.medBlockers_sum_le_of_G3`
   (`medBlockers_sum_le_of_G3_no_hv`) by showing `v ∈ st.raw → medBlockers = ∅` and
   splitting at the first arrival round of `v`.
3. Aligns `medFloorBound := 40 * B0 ^ 2` with both `medRadonMain` and the occupied-line
   floor sum (`occupied_floor_sum_le`), and closes the medium-exposure vertex tail under
   `SourceWavefrontBounds`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw RawNibbleOverlap
open NibbleClockWeights NibbleDirectionSupports NibblePlanBounds NibblePlanSubdivision
open NibbleRectanglePlan NibbleConcreteInstantiation CertificateScheduleSetup
open CertificateLeafPartition CertificateRectangleSchedule CertificatePrefixAlpha
open NibbleConcreteG1G2G3G4Defs NibbleConcreteG3G4Closure NibbleCertifiedDiscreteRadon
open NibbleCertifiedG4Closure NibbleCertifiedG4Active NibbleCertifiedMedHitTail NibbleCertifiedLineLoad
open NibbleMedFirstHitLoad NibbleMedInputs NibbleMedLineGamma NibbleReplayHistory
open NibbleReachableExpectation NibbleFirstFailureUnion NibbleCertifiedPlanMass
open NibbleAggregateClosure
open Filter
open scoped BigOperators Topology Classical

namespace NibbleCertifiedG4MedClosure

attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix

private theorem stages_eq_map_rectangle (lp : List CertificateLeafCover.Leaf) :
    stages lp = (orderedPieces lp).map rectangle := rfl

private theorem certifiedStages_eq_map_rectangle :
    certifiedStages = (orderedPieces fullLeaves).map rectangle := rfl

private theorem certifiedSchedule_eq_rectangleSchedule_certifiedStages (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    certifiedSchedule cutoff η n = rectangleSchedule certifiedStages cutoff η n := rfl

private theorem certifiedSchedule_eq_rectangleSchedule_pieces' (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    certifiedSchedule cutoff η n =
      rectangleSchedule ((orderedPieces fullLeaves).map rectangle) cutoff η n := rfl

private theorem certifiedRounds_eq_len (η : ℝ) (n : ℕ) :
    certifiedRounds η n = (subdividedStages (certifiedStages.map (latticeStage n)) η n).length := rfl

private theorem certifiedRounds_eq_pieces_length (η : ℝ) (n : ℕ) :
    certifiedRounds η n =
      (subdividedStages (((orderedPieces fullLeaves).map rectangle).map (latticeStage n)) η n).length := rfl

private theorem certifiedPlan_side (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    (certifiedPlan cutoff η n).side = n := rfl

private theorem certifiedPlan_cutoff (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    (certifiedPlan cutoff η n).cutoff = cutoff := rfl

private theorem subdividedStages_eq_rounds (sts : List Stage) (η : ℝ) (n : ℕ) :
    subdividedStages sts η n = rounds ((n : ℝ) ^ (η / 5)) sts := rfl

private theorem rectangleSchedule_eq_schedule_subdivided (sts : List RectangleStage)
    (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    rectangleSchedule sts cutoff η n =
      schedule (subdividedPlan (sts.map (latticeStage n)) cutoff η n) := rfl

private theorem pieceEndRound_eq_subdividedStages_length (n : ℕ)
    (s : Fin (orderedPieces fullLeaves).length) :
    pieceEndRound n s =
      (subdividedStages (((orderedPieces fullLeaves).map (fun p => latticeStage n (rectangle p))).take
        (s.val + 1)) eta0 n).length := rfl

attribute [local irreducible] certifiedSchedule NibbleCertifiedLineLoad.certifiedPlan
  certifiedStages certifiedRounds stages subdividedStages shortDirections

section ActiveVerticesAndPieceOrder

private theorem subdividedPlan_side (l : List Stage) (c : ℕ) (η : ℝ) (n : ℕ) :
    (subdividedPlan l c η n).side = n := rfl

private theorem schedule_plan_grid_poly (plan : Plan) :
    (schedule plan).grid = plan.grid := rfl

private theorem rectangleSchedule_rectangle_eq_empty_of_length_le
    (sts : List RectangleStage) (cutoff : ℕ) (η : ℝ) (n q : ℕ)
    (hq : (subdividedStages (sts.map (latticeStage n)) η n).length ≤ q) :
    (rectangleSchedule sts cutoff η n).rectangle q = ∅ := by
  change ((subdividedStages (sts.map (latticeStage n)) η n)[q]?.getD ⟨∅, 0⟩).rectangle = ∅
  rw [List.getElem?_eq_none hq]
  rfl

theorem certifiedSchedule_rectangle_eq_empty_of_rounds_le
    (n q : ℕ) (hq : certifiedRounds eta0 n ≤ q) :
    (certifiedSchedule cutoff0 eta0 n).rectangle q = ∅ := by
  rw [certifiedSchedule_eq_rectangleSchedule_certifiedStages]
  rw [certifiedRounds_eq_len] at hq
  exact rectangleSchedule_rectangle_eq_empty_of_length_le certifiedStages cutoff0 eta0 n q hq

theorem flatMap_take_lt_length_interval {α β : Type*} (f : α → List β) (l : List α) {q : ℕ}
    (hq : q < (l.flatMap f).length) :
    ∃ r : Fin l.length,
      ((l.take r.val).flatMap f).length ≤ q ∧
      q < ((l.take (r.val + 1)).flatMap f).length ∧
      (l.flatMap f)[q] ∈ f (l.get r) := by
  induction l generalizing q with
  | nil => simp at hq
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append] at hq ⊢
    by_cases hqa : q < (f a).length
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_, ?_, ?_⟩
      · simp
      · simp [hqa]
      · simp only [List.getElem_append_left hqa, List.get_eq_getElem, List.getElem_cons_zero]
        exact List.getElem_mem hqa
    · have hle : (f a).length ≤ q := Nat.le_of_not_lt hqa
      have hq' : q - (f a).length < (tl.flatMap f).length := by omega
      obtain ⟨r', hr'low, hr'high, hr'mem⟩ := ih hq'
      refine ⟨r'.succ, ?_, ?_, ?_⟩
      · simp only [Fin.val_succ, List.take_succ_cons, List.flatMap_cons, List.length_append]
        omega
      · simp only [Fin.val_succ, List.take_succ_cons, List.flatMap_cons, List.length_append]
        omega
      · simp only [List.getElem_append_right hle, List.get_eq_getElem,
          Fin.val_succ, List.getElem_cons_succ]
        exact hr'mem

private theorem flatMap_take_mono {α β : Type*} (f : α → List β) (l : List α)
    {a b : ℕ} (hab : a ≤ b) :
    ((l.take a).flatMap f).length ≤ ((l.take b).flatMap f).length := by
  induction l generalizing a b with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
        exact Nat.add_le_add_left (ih (by omega)) _

private theorem round_exists_piece_interval_of (ps : List Piece) {cutoff : ℕ} {η : ℝ} {n q : ℕ}
    (hq : q < (subdividedStages ((ps.map rectangle).map (latticeStage n)) η n).length) :
    ∃ r : Fin ps.length,
      (subdividedStages ((ps.map (fun p => latticeStage n (rectangle p))).take r.val) η n).length ≤ q ∧
      q < (subdividedStages ((ps.map (fun p => latticeStage n (rectangle p))).take (r.val + 1)) η n).length ∧
      (rectangleSchedule (ps.map rectangle) cutoff η n).rectangle q =
        (latticeStage n (rectangle (ps.get r))).rectangle := by
  let scale : ℝ := (n : ℝ) ^ (η / 5)
  let base : List Stage := ps.map (fun p => latticeStage n (rectangle p))
  have hbase_eq : (ps.map rectangle).map (latticeStage n) = base := by
    simp [base, List.map_map, Function.comp_def]
  have hq_base : q < (base.flatMap (splitStage scale)).length := by
    simpa only [subdividedStages, rounds, scale, hbase_eq] using hq
  obtain ⟨r0, hr0_lo, hr0_hi, hr0_mem⟩ := flatMap_take_lt_length_interval (splitStage scale) base hq_base
  let r : Fin ps.length := ⟨r0.val, by
    have := r0.isLt
    simpa only [base, List.length_map] using this⟩
  have hget_stage : base.get r0 = latticeStage n (rectangle (ps.get r)) := by
    simp only [base, r, List.get_eq_getElem, List.getElem_map]
  have hmem_rep : (base.flatMap (splitStage scale))[q] ∈
      splitStage scale (latticeStage n (rectangle (ps.get r))) := by
    simpa only [hget_stage] using hr0_mem
  have hrect_stage : ((base.flatMap (splitStage scale))[q]).rectangle =
      (latticeStage n (rectangle (ps.get r))).rectangle := by
    rcases List.mem_replicate.mp hmem_rep with ⟨_, heq⟩
    rw [heq]
  have hsched_rect : (rectangleSchedule (ps.map rectangle) cutoff η n).rectangle q =
      ((base.flatMap (splitStage scale))[q]).rectangle := by
    rw [rectangleSchedule_eq_schedule_subdivided]
    change ((subdividedStages ((ps.map rectangle).map (latticeStage n)) η n)[q]?.getD ⟨∅, 0⟩).rectangle = _
    rw [hbase_eq, subdividedStages_eq_rounds]
    change ((base.flatMap (splitStage scale))[q]?.getD ⟨∅, 0⟩).rectangle = _
    rw [List.getElem?_eq_getElem hq_base, Option.getD_some]
  refine ⟨r, ?_, ?_, hsched_rect.trans hrect_stage⟩
  · simpa only [subdividedStages, rounds, base, scale, r] using hr0_lo
  · simpa only [subdividedStages, rounds, base, scale, r] using hr0_hi

private theorem round_piece_le_of_pieces (ps : List Piece) {cutoff : ℕ} {η : ℝ} {n t q : ℕ}
    (htq : t ≤ q)
    (hq : q < (subdividedStages ((ps.map rectangle).map (latticeStage n)) η n).length) :
    ∃ s r : Fin ps.length,
      s ≤ r ∧
      t < (subdividedStages ((ps.map (fun p => latticeStage n (rectangle p))).take (s.val + 1)) η n).length ∧
      q < (subdividedStages ((ps.map (fun p => latticeStage n (rectangle p))).take (r.val + 1)) η n).length ∧
      (rectangleSchedule (ps.map rectangle) cutoff η n).rectangle q =
        (latticeStage n (rectangle (ps.get r))).rectangle ∧
      ∀ v ∈ (rectangleSchedule (ps.map rectangle) cutoff η n).rectangle q,
        v ∈ RawNibbleTarget.grid n ∧
          ((v.1 : ℝ) / n, (v.2 : ℝ) / n) ∈ region (rectangle (ps.get r)) := by
  have ht : t < (subdividedStages ((ps.map rectangle).map (latticeStage n)) η n).length :=
    htq.trans_lt hq
  obtain ⟨s, hs_lo, hs_hi, _⟩ :=
    round_exists_piece_interval_of ps (cutoff := cutoff) (η := η) (n := n) (q := t) ht
  obtain ⟨r, _hr_lo, hr_hi, hr_rect⟩ :=
    round_exists_piece_interval_of ps (cutoff := cutoff) (η := η) (n := n) (q := q) hq
  have hsr : s ≤ r := by
    by_contra hlt
    have hrs : r.val + 1 ≤ s.val := lt_of_not_ge hlt
    let scale : ℝ := (n : ℝ) ^ (η / 5)
    let base : List Stage := ps.map (fun p => latticeStage n (rectangle p))
    have hmono : ((base.take (r.val + 1)).flatMap (splitStage scale)).length ≤
        ((base.take s.val).flatMap (splitStage scale)).length :=
      flatMap_take_mono (splitStage scale) base hrs
    have hr_hi' : q < ((base.take (r.val + 1)).flatMap (splitStage scale)).length := by
      simpa only [subdividedStages, rounds, base, scale] using hr_hi
    have hs_lo' : ((base.take s.val).flatMap (splitStage scale)).length ≤ t := by
      simpa only [subdividedStages, rounds, base, scale] using hs_lo
    omega
  refine ⟨s, r, hsr, hs_hi, hr_hi, hr_rect, ?_⟩
  intro v hv
  rw [hr_rect] at hv
  exact (mem_latticeStage n _ v).mp hv

/-- Given two rounds `t ≤ q < certifiedRounds eta0 n`, their parent piece indices
satisfy `s ≤ r`, `t < pieceEndRound n s`, `q < pieceEndRound n r`, and every point in
`rectangle q` lies in `grid n` and in `region (rectangle r)`. -/
theorem round_piece_le_of_le {n t q : ℕ} (_hn : 0 < n) (htq : t ≤ q)
    (hq : q < certifiedRounds eta0 n) :
    ∃ s r : Fin (orderedPieces fullLeaves).length,
      s ≤ r ∧
      t < pieceEndRound n s ∧
      q < pieceEndRound n r ∧
      (certifiedSchedule cutoff0 eta0 n).rectangle q =
        (latticeStage n (rectangle ((orderedPieces fullLeaves).get r))).rectangle ∧
      ∀ v ∈ (certifiedSchedule cutoff0 eta0 n).rectangle q,
        v ∈ RawNibbleTarget.grid n ∧
          ((v.1 : ℝ) / n, (v.2 : ℝ) / n) ∈
            region (rectangle ((orderedPieces fullLeaves).get r)) := by
  rw [certifiedRounds_eq_pieces_length] at hq
  obtain ⟨s, r, hsr, hs_hi, hr_hi, hr_rect, hmem⟩ :=
    round_piece_le_of_pieces (orderedPieces fullLeaves) (cutoff := cutoff0) (η := eta0) htq hq
  have hr_rect' : (certifiedSchedule cutoff0 eta0 n).rectangle q =
      (latticeStage n (rectangle ((orderedPieces fullLeaves).get r))).rectangle := by
    rw [certifiedSchedule_eq_rectangleSchedule_pieces']
    exact hr_rect
  have hs_end : t < pieceEndRound n s := by
    rw [pieceEndRound_eq_subdividedStages_length]
    exact hs_hi
  have hr_end : q < pieceEndRound n r := by
    rw [pieceEndRound_eq_subdividedStages_length]
    exact hr_hi
  refine ⟨s, r, hsr, hs_end, hr_end, hr_rect', ?_⟩
  intro v hv
  rw [hr_rect'] at hv
  exact (mem_latticeStage n _ v).mp hv

private noncomputable def activeVerticesOf (R : ℕ) (rect : ℕ → Finset Point) (t : ℕ) :
    Finset Point :=
  (Finset.Ico t R).biUnion rect

private theorem subset_activeVerticesOf_of_empty (R : ℕ) (rect : ℕ → Finset Point) (t : ℕ)
    (hEmpty : R ≤ t → rect t = ∅) :
    rect t ⊆ activeVerticesOf R rect t := by
  by_cases ht : t < R
  · intro v hv
    unfold activeVerticesOf
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_Ico.mpr ⟨le_rfl, ht⟩, hv⟩
  · rw [hEmpty (not_lt.mp ht)]
    exact Finset.empty_subset _

private theorem activeVerticesOf_subset_of_subset (R : ℕ) (rect : ℕ → Finset Point)
    (G : Finset Point) (t : ℕ) (hG : ∀ q, rect q ⊆ G) :
    activeVerticesOf R rect t ⊆ G := by
  intro v hv
  unfold activeVerticesOf at hv
  obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hv
  exact hG q hq

private theorem activeVerticesOf_anti (R : ℕ) (rect : ℕ → Finset Point) {t1 t2 : ℕ}
    (h : t1 ≤ t2) :
    activeVerticesOf R rect t2 ⊆ activeVerticesOf R rect t1 := by
  intro v hv
  unfold activeVerticesOf at hv ⊢
  obtain ⟨q, hq, hvq⟩ := Finset.mem_biUnion.mp hv
  rw [Finset.mem_Ico] at hq
  exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_Ico.mpr ⟨h.trans hq.1, hq.2⟩, hvq⟩

private theorem mem_activeVerticesOf_exists {R : ℕ} {rect : ℕ → Finset Point} {t : ℕ} {v : Point}
    (hv : v ∈ activeVerticesOf R rect t) :
    ∃ q, t ≤ q ∧ q < R ∧ v ∈ rect q := by
  unfold activeVerticesOf at hv
  obtain ⟨q, hq, hvq⟩ := Finset.mem_biUnion.mp hv
  rw [Finset.mem_Ico] at hq
  exact ⟨q, hq.1, hq.2, hvq⟩

/-- Active/future vertices at round `t`: all grid points appearing in `(sc₀ n).rectangle q`
for some current or future certified round `q ∈ [t, R₀ n)`. -/
noncomputable def activeVertices (n t : ℕ) : Finset Point :=
  activeVerticesOf (certifiedRounds eta0 n)
    (certifiedSchedule cutoff0 eta0 n).rectangle t

theorem rectangle_subset_activeVertices (n t : ℕ) :
    (certifiedSchedule cutoff0 eta0 n).rectangle t ⊆ activeVertices n t :=
  subset_activeVerticesOf_of_empty (certifiedRounds eta0 n)
    (certifiedSchedule cutoff0 eta0 n).rectangle t
    (certifiedSchedule_rectangle_eq_empty_of_rounds_le n t)

theorem activeVertices_subset_grid (n t : ℕ) :
    activeVertices n t ⊆ RawNibbleTarget.grid n :=
  activeVerticesOf_subset_of_subset (certifiedRounds eta0 n)
    (certifiedSchedule cutoff0 eta0 n).rectangle
    (RawNibbleTarget.grid n) t (certified_rectangle_subset n)

theorem activeVertices_anti {n t1 t2 : ℕ} (h : t1 ≤ t2) :
    activeVertices n t2 ⊆ activeVertices n t1 :=
  activeVerticesOf_anti (certifiedRounds eta0 n)
    (certifiedSchedule cutoff0 eta0 n).rectangle h

theorem piece_prefix_of_mem_activeVertices {n t : ℕ} (hn : 0 < n) {v : Point}
    (hv : v ∈ activeVertices n t) :
    ∃ s r : Fin (orderedPieces fullLeaves).length,
      s ≤ r ∧ t + 1 ≤ pieceEndRound n s ∧ v ∈ RawNibbleTarget.grid n ∧
      ((v.1 : ℝ) / n, (v.2 : ℝ) / n) ∈
        region (rectangle ((orderedPieces fullLeaves).get r)) := by
  obtain ⟨q, htq, hqR, hvq⟩ := mem_activeVerticesOf_exists hv
  obtain ⟨s, r, hsr, hs_end, _, _, hrect⟩ := round_piece_le_of_le hn htq hqR
  obtain ⟨hvg, hvr⟩ := hrect v hvq
  exact ⟨s, r, hsr, hs_end, hvg, hvr⟩

end ActiveVerticesAndPieceOrder

section MedBlockersNoHv

private theorem det_swap_left_mid (v w z : Point) : det w v z = -det v w z := by
  unfold det
  ring

theorem medBlockers_eq_empty_of_mem_raw (sc : Schedule) (j aStar : ℕ) (s : State)
    {v : Point} (hv : v ∈ s.raw) :
    medBlockers sc j s aStar v = ∅ := by
  ext w
  simp only [medBlockers, longBlockers, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro ⟨hwC, _, _, hw_wit⟩ _
  have hne_wit : (witnesses s v w).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z, hz⟩ := hne_wit
  simp only [witnesses, Finset.mem_filter] at hz
  rcases hz with ⟨hz_raw, hzv, hdet⟩
  have hopen := ((mem_candidates_iff sc j s w).mp hwC).2.2
  have hneq : v ≠ z := hzv.symm
  have hdet0 : det w v z = 0 := by
    rw [det_swap_left_mid, hdet, neg_zero]
  exact hopen.2 v hv z hz_raw hneq hdet0

/-- Version of `NibbleCertifiedG4Closure.medBlockers_sum_le_of_G3` without requiring
`v ∉ (run sc bits j).raw`: once `v` arrives at some round `q' < q`, all subsequent rounds
`j ≥ q'` have `medBlockers = ∅`, while the nonnegative prefix `j < q'` is already
controlled by `medBlockers_sum_le_of_G3`. -/
theorem medBlockers_sum_le_of_G3_no_hv
    (plan : Plan) {q aStar : ℕ} (hn : 0 < plan.side)
    (hinc : ∀ j, 0 ≤ plan.increment j) (bits : ℕ → Point → Bool) {v : Point}
    (k floor : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hk : ∀ j, 0 ≤ k j) (hkK : ∀ j < q, k j ≤ K)
    (hf : ∀ j, 0 ≤ floor j)
    (hcomp_pos : ∀ j < q, ∀ w ∈ candidates (schedule plan) j (run (schedule plan) bits j),
      0 < compensator (schedule plan) j (run (schedule plan) bits j) w)
    (hG3 : ∀ j < q,
      let sc := schedule plan
      let st := run sc bits j
      ∀ d ∈ (shortDirections aStar).filter (fun d => plan.cutoff < directionSize d),
        (lineVertices plan.grid v d ∩ st.raw).card ≤ 1 →
        NibbleGammaEventOne.hittingWeight sc j st (lineVertices plan.grid v d) ≤
          k j * ((lineVertices (plan.grid ∩ plan.rectangle j) v d).card : ℝ) / plan.side +
            floor j) :
    let sc := schedule plan
    let D := (shortDirections aStar).filter (fun d => plan.cutoff < directionSize d)
    (∑ j ∈ Finset.range q, ∑ w ∈ medBlockers sc j (run sc bits j) aStar v,
        sampling sc j (run sc bits j) w) ≤
      K * ∑ d ∈ D, singleHitLoad plan q v d (run sc bits q) +
        ∑ j ∈ Finset.range q, ((D.filter fun d =>
          (lineSupport plan.grid v d ∩ (run sc bits j).raw).card = 1).card : ℝ) *
          (plan.increment j * floor j) := by
  intro sc D
  let hitRounds := (Finset.range q).filter (fun j => v ∈ (run sc bits j).raw)
  by_cases hhit : hitRounds.Nonempty
  · let q' := hitRounds.min' hhit
    have hq'_mem : q' ∈ hitRounds := Finset.min'_mem hitRounds hhit
    have hq'_lt : q' < q := Finset.mem_range.mp (Finset.mem_filter.mp hq'_mem).1
    have hq'_raw : v ∈ (run sc bits q').raw := (Finset.mem_filter.mp hq'_mem).2
    have hv_not' : ∀ j < q', v ∉ (run sc bits j).raw := by
      intro j hj hmem
      have hj_hit : j ∈ hitRounds := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hj.trans hq'_lt), hmem⟩
      exact absurd (Finset.min'_le hitRounds j hj_hit) (not_le_of_gt hj)
    have hbase := medBlockers_sum_le_of_G3 plan (q := q') (aStar := aStar) hn hinc bits hv_not'
      k floor K hK hk (fun j hj => hkK j (hj.trans hq'_lt)) hf
      (fun j hj => hcomp_pos j (hj.trans hq'_lt))
      (fun j hj => hG3 j (hj.trans hq'_lt))
    have hsum_eq :
        (∑ j ∈ Finset.range q, ∑ w ∈ medBlockers sc j (run sc bits j) aStar v,
          sampling sc j (run sc bits j) w) =
        (∑ j ∈ Finset.range q', ∑ w ∈ medBlockers sc j (run sc bits j) aStar v,
          sampling sc j (run sc bits j) w) := by
      have hsplit : Finset.range q = Finset.range q' ∪ Finset.Ico q' q := by
        ext j
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hsplit, Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_range] at hj1
        rw [Finset.mem_Ico] at hj2
        omega)]
      have hzero : (∑ j ∈ Finset.Ico q' q, ∑ w ∈ medBlockers sc j (run sc bits j) aStar v,
          sampling sc j (run sc bits j) w) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hqj : q' ≤ j := (Finset.mem_Ico.mp hj).1
        have hvj : v ∈ (run sc bits j).raw := run_raw_mono sc bits hqj hq'_raw
        rw [medBlockers_eq_empty_of_mem_raw sc j aStar (run sc bits j) hvj, Finset.sum_empty]
      rw [hzero, add_zero]
    have hload_eq : ∀ d ∈ D,
        singleHitLoad plan q' v d (run sc bits q') =
          ∑ j ∈ Finset.range q', if (lineSupport plan.grid v d ∩ (run sc bits j).raw).card = 1
            then lineLoadStep plan j v d else 0 := by
      intro d _
      unfold singleHitLoad
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [run_rawBy sc bits (Finset.mem_range.mp hj).le]
    have hload_eq_q : ∀ d ∈ D,
        singleHitLoad plan q v d (run sc bits q) =
          ∑ j ∈ Finset.range q, if (lineSupport plan.grid v d ∩ (run sc bits j).raw).card = 1
            then lineLoadStep plan j v d else 0 := by
      intro d _
      unfold singleHitLoad
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [run_rawBy sc bits (Finset.mem_range.mp hj).le]
    have hload_sum_le :
        (∑ d ∈ D, singleHitLoad plan q' v d (run sc bits q')) ≤
          ∑ d ∈ D, singleHitLoad plan q v d (run sc bits q) := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [hload_eq d hd, hload_eq_q d hd]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq'_lt.le) fun j _ _ => ?_
      split_ifs
      · exact lineLoadStep_nonneg plan j v d (hinc j)
      · exact le_rfl
    have hfloor_le :
        (∑ j ∈ Finset.range q', ((D.filter fun d =>
            (lineSupport plan.grid v d ∩ (run sc bits j).raw).card = 1).card : ℝ) *
            (plan.increment j * floor j)) ≤
          ∑ j ∈ Finset.range q, ((D.filter fun d =>
            (lineSupport plan.grid v d ∩ (run sc bits j).raw).card = 1).card : ℝ) *
            (plan.increment j * floor j) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq'_lt.le) fun j _ _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hinc j) (hf j))
    rw [hsum_eq]
    exact hbase.trans (add_le_add (mul_le_mul_of_nonneg_left hload_sum_le hK) hfloor_le)
  · have hv_not : ∀ j < q, v ∉ (run sc bits j).raw := by
      intro j hj hmem
      exact hhit ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hmem⟩⟩
    exact medBlockers_sum_le_of_G3 plan hn hinc bits hv_not k floor K hK hk hkK hf hcomp_pos hG3

end MedBlockersNoHv

section MedFloorBoundAlignment

/-- Unified constant floor budget dominating both the inner Radon linear floor term
(`≤ 16 * B0^2`) and the occupied-direction outer floor term (`≤ 30 * B0^2`). -/
noncomputable def medFloorBound : ℝ := 40 * B0 ^ 2

theorem medFloorBound_nonneg : 0 ≤ medFloorBound := by
  unfold medFloorBound
  positivity

theorem medRadonMain_le_of_medFloorBound (hden : densityBound0 ≤ B0) {n : ℕ}
    (hn1 : 1 ≤ n) (haStar_ub : (aStar0 n : ℝ) ≤ 2 * (n : ℝ) ^ (eta0 / 4)) (q : ℕ) :
    medRadonMain n q (1 + eta0 / 100) (fun _ => (n : ℝ) ^ (-(eta0 / 4))) ≤
      (1 + eta0 / 100) *
        ((1 + eta0 / 100) * ((249 / 250 : ℝ) * Real.log ((aStar0 n : ℝ) / cutoff0) + radonConstError) +
          medFloorBound) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hB0_nn : 0 ≤ B0 := B0_nonneg
  have hden_nn : 0 ≤ densityBound0 := by norm_num [densityBound0]
  have hpref : (∑ r ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment r) ≤ B0 := by
    simpa only [certifiedPlan_increment_eq] using certifiedSchedule_prefix_increment_le_B0 n q hn1
  have hfloor_sum :
      (∑ r ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment r * (n : ℝ) ^ (-(eta0 / 4))) ≤
        B0 * (n : ℝ) ^ (-(eta0 / 4)) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hpref (Real.rpow_nonneg hn_pos.le _)
  have hinner :
      8 * densityBound0 * (aStar0 n : ℝ) *
          (∑ r ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment r * (n : ℝ) ^ (-(eta0 / 4))) ≤
        medFloorBound := by
    have hpow_cancel : (n : ℝ) ^ (eta0 / 4) * (n : ℝ) ^ (-(eta0 / 4)) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    calc
      8 * densityBound0 * (aStar0 n : ℝ) *
          (∑ r ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment r * (n : ℝ) ^ (-(eta0 / 4)))
        ≤ 8 * densityBound0 * (2 * (n : ℝ) ^ (eta0 / 4)) * (B0 * (n : ℝ) ^ (-(eta0 / 4))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left haStar_ub (by positivity)) hfloor_sum
            (Finset.sum_nonneg fun r _ => mul_nonneg (by
              rw [certifiedPlan_increment_eq]; exact certifiedSchedule_increment_nonneg_all n r)
              (Real.rpow_nonneg hn_pos.le _))
            (by positivity)
      _ = 16 * densityBound0 * B0 * ((n : ℝ) ^ (eta0 / 4) * (n : ℝ) ^ (-(eta0 / 4))) := by ring
      _ = 16 * densityBound0 * B0 := by rw [hpow_cancel, mul_one]
      _ ≤ 16 * B0 * B0 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hden (by norm_num)) hB0_nn
      _ ≤ medFloorBound := by
          unfold medFloorBound
          nlinarith [sq_nonneg B0]
  unfold medRadonMain
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hinner) (by norm_num [eta0])

theorem medExposure_outerFloor_le {n q : ℕ} (hn1 : 1 ≤ n) (v : Point)
    (bits : ℕ → Point → Bool)
    (hocc : ∀ j < q,
      (((shortDirections (aStar0 n)).filter fun d =>
          cutoff0 < directionSize d ∧
            (lineSupport (certifiedPlan cutoff0 eta0 n).grid v d ∩
              (run (schedule (certifiedPlan cutoff0 eta0 n)) bits j).raw).Nonempty).card : ℝ) ≤
        30 * B0 * (n : ℝ) ^ (eta0 / 4)) :
    let plan := certifiedPlan cutoff0 eta0 n
    let D := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
    (∑ j ∈ Finset.range q,
        ((D.filter fun d => (lineSupport plan.grid v d ∩ (run (schedule plan) bits j).raw).card = 1).card : ℝ) *
          (plan.increment j * (n : ℝ) ^ (-(eta0 / 4)))) ≤
      medFloorBound := by
  intro plan D
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  let count : ℕ → ℕ := fun j =>
    (D.filter fun d => (lineSupport plan.grid v d ∩ (run (schedule plan) bits j).raw).card = 1).card
  have hc : ∀ j < q, (count j : ℝ) ≤ (30 * B0) * (n : ℝ) ^ (eta0 / 4) := by
    intro j hj
    have hsub : D.filter (fun d =>
        (lineSupport plan.grid v d ∩ (run (schedule plan) bits j).raw).card = 1) ⊆
        (shortDirections (aStar0 n)).filter fun d =>
          cutoff0 < directionSize d ∧
            (lineSupport plan.grid v d ∩ (run (schedule plan) bits j).raw).Nonempty := by
      intro d hd
      rw [Finset.mem_filter] at hd
      rw [Finset.mem_filter] at hd ⊢
      refine ⟨hd.1.1, hd.1.2, Finset.card_pos.mp (by rw [hd.2]; decide)⟩
    have hcard_le : (count j : ℝ) ≤
        (((shortDirections (aStar0 n)).filter fun d =>
          cutoff0 < directionSize d ∧
            (lineSupport plan.grid v d ∩ (run (schedule plan) bits j).raw).Nonempty).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard_le.trans (hocc j hj)
  have hocc_floor := NibbleCertifiedMedHitTail.occupied_floor_sum_le (κ := eta0 / 4)
    (C := 30 * B0) (F := 1) hn_pos (mul_nonneg (by norm_num) B0_nonneg) q count
    (fun j => plan.increment j) (fun _ => (n : ℝ) ^ (-(eta0 / 4)))
    (fun j _ => by dsimp only [plan]; rw [certifiedPlan_increment_eq]; exact certifiedSchedule_increment_nonneg_all n j)
    (fun _ _ => Real.rpow_nonneg hn_pos.le _)
    hc
    (fun _ _ => by rw [one_mul])
  have hpref : (∑ r ∈ Finset.range q, plan.increment r) ≤ B0 := by
    simpa only [plan, certifiedPlan_increment_eq] using certifiedSchedule_prefix_increment_le_B0 n q hn1
  calc
    _ ≤ 30 * B0 * 1 * ∑ r ∈ Finset.range q, plan.increment r := hocc_floor
    _ ≤ 30 * B0 * 1 * B0 := mul_le_mul_of_nonneg_left hpref (mul_nonneg (mul_nonneg (by norm_num) B0_nonneg) zero_le_one)
    _ ≤ medFloorBound := by
        unfold medFloorBound
        nlinarith [sq_nonneg B0]

end MedFloorBoundAlignment

section MedExposureTailClosure

def medExposureOK (n : ℕ) (sc : Schedule) (floorBound : ℝ) (t : ℕ) (s : State) (v : Point) : Prop :=
  let st := run sc (decode s)
  (∑ j ∈ Finset.range t, ∑ w ∈ medBlockers sc j (st j) (aStar0 n) v,
    sampling sc j (st j) w) ≤ mediumExposureBound n floorBound

def longExposureOK (n : ℕ) (sc : Schedule) (t : ℕ) (s : State) (v : Point) : Prop :=
  let st := run sc (decode s)
  (∑ j ∈ Finset.range t, ∑ w ∈ longLongBlockers sc j (st j) (aStar0 n) v,
    sampling sc j (st j) w) ≤ longExposureBound n

theorem exposureOK_iff_med_and_long (n : ℕ) (sc : Schedule) (floorBound : ℝ)
    (t : ℕ) (s : State) (v : Point) :
    NibbleG4FirstFailure.exposureOK n sc floorBound t s v ↔
      medExposureOK n sc floorBound t s v ∧ longExposureOK n sc t s v := Iff.rfl

private theorem schedule_certifiedPlan_grid' (n : ℕ) :
    (certifiedPlan cutoff0 eta0 n).grid = (certifiedSchedule cutoff0 eta0 n).grid := by
  rw [← schedule_certifiedPlan_eq n]
  exact (schedule_plan_grid_poly _).symm

/-- Unconditional-on-`hBounds` medium-exposure single-vertex stopped tail bound at round
`t + 1` on any active/future vertex `v ∈ activeVertices n (t + 1)`, using the Radon bound
`sMed_radon_plan_log_tail_le` together with `medBlockers_sum_le_of_G3_no_hv` and
`medFloorBound = 40 * B0 ^ 2`. -/
theorem medExposure_vertex_stopped_tail_le
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds)
    (hden : densityBound0 ≤ B0)
    (P : ℕ → ℕ → State → Prop)
    (hP_g3 : ∀ n r s, 1 ≤ n → 0 < r → P n r s → ∀ v ∈ RawNibbleTarget.grid n,
      ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ s.raw).card ≤ 1 →
        NibbleGammaEventOne.hittingWeight (certifiedSchedule cutoff0 eta0 n) r s
            (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d) ≤
          (1 + eta0 / 100) * ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
            (certifiedPlan cutoff0 eta0 n).rectangle r) v d).card : ℝ) /
            (certifiedPlan cutoff0 eta0 n).side + (n : ℝ) ^ (-(eta0 / 4)))
    (hP_comp : ∀ n r s, 0 < r → P n r s → ∀ w ∈ candidates (certifiedSchedule cutoff0 eta0 n) r s,
      (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤
        compensator (certifiedSchedule cutoff0 eta0 n) r s w)
    (hP_g1b : ∀ n r s, 0 < r → P n r s → ∀ v ∈ RawNibbleTarget.grid n,
      (((shortDirections (aStar0 n)).filter fun d =>
          cutoff0 < directionSize d ∧
            (lineSupport (certifiedSchedule cutoff0 eta0 n).grid v d ∩ s.raw).Nonempty).card : ℝ) ≤
        30 * B0 * (n : ℝ) ^ (eta0 / 4))
    (hG3_init : ∀ n v d, 1 ≤ n →
      NibbleGammaEventOne.hittingWeight (certifiedSchedule cutoff0 eta0 n) 0 initial
          (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d) ≤
        (1 + eta0 / 100) * ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
          (certifiedPlan cutoff0 eta0 n).rectangle 0) v d).card : ℝ) /
          (certifiedPlan cutoff0 eta0 n).side + (n : ℝ) ^ (-(eta0 / 4))) :
    ∀ᶠ n in atTop, ∀ t < certifiedRounds eta0 n, ∀ v ∈ activeVertices n (t + 1),
      stoppedFailureMass (certifiedSchedule cutoff0 eta0 n) (P n)
        (fun q s => medExposureOK n (certifiedSchedule cutoff0 eta0 n) medFloorBound q s v) t ≤
        (n : ℝ) ^ (-20 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0] with n hn1 hcut hsetup
  obtain ⟨hside_eq, _, hinc_sc, hshort_sc⟩ := hsetup
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have haStar_n : aStar0 n ≤ n := aStar0_le_side hn1
  have haStar_ub : (aStar0 n : ℝ) ≤ 2 * (n : ℝ) ^ (eta0 / 4) := by
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 4) :=
      Real.one_le_rpow hnR (by unfold eta0; norm_num)
    have hceil : (aStar0 n : ℝ) < (n : ℝ) ^ (eta0 / 4) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  intro t ht v hv
  obtain ⟨q0, hq0_ge, hq0_lt, hvq0⟩ := mem_activeVerticesOf_exists hv
  obtain ⟨s, r, hsr, hs_end, _, _, hrect⟩ := round_piece_le_of_le hn_pos (by omega : t ≤ q0) hq0_lt
  obtain ⟨hv_grid, hvr⟩ := hrect v hvq0
  let plan := certifiedPlan cutoff0 eta0 n
  let sc := certifiedSchedule cutoff0 eta0 n
  let D := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
  let K : ℝ := 1 + eta0 / 100
  let floorFn : ℕ → ℝ := fun _ => (n : ℝ) ^ (-(eta0 / 4))
  have hK_nn : 0 ≤ K := by norm_num [K, eta0]
  have hrad_tail := sMed_radon_plan_log_tail_le hBounds hn1 hcut haStar_n hsr hs_end hv_grid hvr
    (fun j st => goodBefore sc (P n) (t + 1) j st) (fun _ => K) floorFn K
    hK_nn (fun _ => hK_nn) (fun _ _ => le_rfl) (fun _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (fun j st bits hact => goodBefore_mono sc (P n) (t + 1) j st bits hact)
    (fun j hj st hreach hact d hd hcard => by
      cases j with
      | zero =>
        have hs0 : st = initial := hreach
        rw [hs0]
        exact hG3_init n v d hn1
      | succ j' =>
        have hgood_lt : GoodPrefix sc (P n) (j' + 1) st :=
          (goodBefore_of_lt sc (P n) hj st).mp hact
        have hP : P n (j' + 1) st := by
          have hp := hgood_lt j' (Nat.lt_succ_self j')
          rwa [reachable_replay sc (j' + 1) st hreach] at hp
        exact hP_g3 n (j' + 1) st hn1 (Nat.succ_pos _) hP v hv_grid d hd hcard)
  refine le_trans ?_ hrad_tail
  unfold stoppedFailureMass
  apply expectationFrom_le_of_reachable sc _ _ (t + 1) 0 initial
    (fun j _ _ => hinc_sc j) (fun j _ _ => hshort_sc j) (fun _ => zero_le_one)
  intro out hreach
  by_cases hfail : GoodPrefix sc (P n) t out ∧
      ¬ medExposureOK n sc medFloorBound (t + 1) out v
  · rw [ite_eq_left hfail]
    have hgb : goodBefore sc (P n) (t + 1) (t + 1) out :=
      (goodBefore_target sc (P n) (t + 1) out).mpr (by simpa using hfail.1)
    have hsc_eq : schedule plan = sc := schedule_certifiedPlan_eq n
    have hplan_side : 0 < plan.side := by
      have hps : plan.side = n := certifiedPlan_side cutoff0 eta0 n
      omega
    have hplan_inc : ∀ j, 0 ≤ plan.increment j := fun j => certifiedPlan_increment_nonneg n j
    have hreplay : run sc (decode out) (t + 1) = out := reachable_replay sc (t + 1) out hreach
    have hcomp_pos : ∀ j < t + 1, ∀ w ∈ candidates (schedule plan) j
        (run (schedule plan) (decode out) j),
        0 < compensator (schedule plan) j (run (schedule plan) (decode out) j) w := by
      intro j hj w hw
      cases j with
      | zero =>
        change 0 < compensator (schedule plan) 0 initial w
        rw [schedule_compensator_initial plan w]
        exact zero_lt_one
      | succ j' =>
        rw [hsc_eq] at hw ⊢
        have hP : P n (j' + 1) (run sc (decode out) (j' + 1)) := hfail.1 j' (by omega)
        have hZ := hP_comp n (j' + 1) _ (Nat.succ_pos _) hP w hw
        exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hn_pos) _) hZ
    have hG3_path : ∀ j < t + 1,
        ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => plan.cutoff < directionSize d),
          (lineVertices plan.grid v d ∩ (run (schedule plan) (decode out) j).raw).card ≤ 1 →
            NibbleGammaEventOne.hittingWeight (schedule plan) j
                (run (schedule plan) (decode out) j) (lineVertices plan.grid v d) ≤
              K * ((lineVertices (plan.grid ∩ plan.rectangle j) v d).card : ℝ) / plan.side +
                floorFn j := by
      intro j hj d hd hcard
      have hcut_eq : plan.cutoff = cutoff0 := certifiedPlan_cutoff cutoff0 eta0 n
      rw [hcut_eq] at hd
      rw [hsc_eq] at hcard ⊢
      cases j with
      | zero => exact hG3_init n v d hn1
      | succ j' =>
        have hP : P n (j' + 1) (run sc (decode out) (j' + 1)) := hfail.1 j' (by omega)
        exact hP_g3 n (j' + 1) _ hn1 (Nat.succ_pos _) hP v hv_grid d hd hcard
    have hmed_sum := medBlockers_sum_le_of_G3_no_hv plan (q := t + 1) (aStar := aStar0 n)
      (v := v) hplan_side hplan_inc (decode out) (fun _ => K) floorFn K hK_nn
      (fun _ => hK_nn) (fun _ _ => le_rfl) (fun _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      hcomp_pos hG3_path
    have hocc : ∀ j < t + 1,
        (((shortDirections (aStar0 n)).filter fun d =>
            cutoff0 < directionSize d ∧
              (lineSupport plan.grid v d ∩
                (run (schedule plan) (decode out) j).raw).Nonempty).card : ℝ) ≤
          30 * B0 * (n : ℝ) ^ (eta0 / 4) := by
      intro j hj
      rw [hsc_eq]
      cases j with
      | zero =>
        have hempty : ((shortDirections (aStar0 n)).filter fun d =>
            cutoff0 < directionSize d ∧
              (lineSupport plan.grid v d ∩ initial.raw).Nonempty) = ∅ := by
          ext d
          simp [initial]
        change (((shortDirections (aStar0 n)).filter fun d =>
            cutoff0 < directionSize d ∧
              (lineSupport plan.grid v d ∩ initial.raw).Nonempty).card : ℝ) ≤
          30 * B0 * (n : ℝ) ^ (eta0 / 4)
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) B0_nonneg) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      | succ j' =>
        have hP : P n (j' + 1) (run sc (decode out) (j' + 1)) := hfail.1 j' (by omega)
        have hgrid_eq' : plan.grid = sc.grid := schedule_certifiedPlan_grid' n
        simpa only [hgrid_eq'] using hP_g1b n (j' + 1) _ (Nat.succ_pos _) hP v hv_grid
    have houter := medExposure_outerFloor_le hn1 v (decode out) hocc
    have hrad_le := medRadonMain_le_of_medFloorBound hden hn1 haStar_ub (t + 1)
    have hmed_lt : mediumExposureBound n medFloorBound <
        ∑ j ∈ Finset.range (t + 1), ∑ w ∈ medBlockers sc j (run sc (decode out) j) (aStar0 n) v,
          sampling sc j (run sc (decode out) j) w :=
      lt_of_not_ge hfail.2
    have hmed_sum' :
        (∑ j ∈ Finset.range (t + 1), ∑ w ∈ medBlockers sc j (run sc (decode out) j) (aStar0 n) v,
          sampling sc j (run sc (decode out) j) w) ≤
          K * (∑ d ∈ D, singleHitLoad plan (t + 1) v d out) + medFloorBound := by
      have hcut_eq : plan.cutoff = cutoff0 := certifiedPlan_cutoff cutoff0 eta0 n
      dsimp only at hmed_sum houter
      rw [hcut_eq, hsc_eq, hreplay] at hmed_sum
      rw [hsc_eq] at houter
      exact hmed_sum.trans (add_le_add le_rfl houter)
    have hload_ge :
        medRadonMain n (t + 1) K floorFn + eta0 / 25 * Real.log (n : ℝ) ≤
          ∑ d ∈ D, singleHitLoad plan (t + 1) v d out := by
      have hK_pos : (0 : ℝ) < K := by norm_num [K, eta0]
      have hexp_eq :
          mediumExposureBound n medFloorBound =
            K * (K * (K * ((249 / 250 : ℝ) * Real.log ((aStar0 n : ℝ) / cutoff0) + radonConstError) +
              medFloorBound) + eta0 / 25 * Real.log (n : ℝ)) + medFloorBound := rfl
      have hmid :
          K * (medRadonMain n (t + 1) K floorFn + eta0 / 25 * Real.log (n : ℝ)) + medFloorBound ≤
            mediumExposureBound n medFloorBound := by
        rw [hexp_eq]
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hrad_le le_rfl) hK_nn) le_rfl
      have hmul_lt : K * (medRadonMain n (t + 1) K floorFn + eta0 / 25 * Real.log (n : ℝ)) <
          K * ∑ d ∈ D, singleHitLoad plan (t + 1) v d out := by
        linarith only [hmed_lt, hmed_sum', hmid]
      exact (mul_lt_mul_iff_right₀ hK_pos).mp hmul_lt |>.le
    rw [ite_eq_left ⟨hgb, hload_ge⟩]
  · rw [ite_eq_right hfail]
    split_ifs <;> norm_num

end MedExposureTailClosure

end NibbleCertifiedG4MedClosure
