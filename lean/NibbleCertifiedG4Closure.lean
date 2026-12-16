import NibbleCertifiedDiscreteRadon
import NibbleConcreteG3HarmonicAndPlanClosure
import NibbleLogCompensatorBound
import NibbleShortSurvivalClosure
import NibbleG3G4Closure
import RawNibbleOverlap

/-! Certified (G4) compensator closure on `certifiedSchedule cutoff0 eta0`:
1. `round_exists_piece_prefix`: locates any round `q < certifiedRounds eta0 n`
   inside `pieceEndRound n r` for its parent piece `r`, giving `q ≤ pieceEndRound n r`
   and `region (rectangle r)` membership for every `v ∈ rectangle q`.
2. `certifiedPlan_window_square_load_le`: window discrete Radon square-load bound
   `(1 / 2) * ∑ d ∈ (shortDirections B).filter (A < directionSize d), load^2 ≤ (249/250) * log (B / A) + radonConstError`
   for any `1 ≤ A ≤ B ≤ n`, giving both the medium window `(cutoff0, aStar0 n]`
   and the long window `(aStar0 n, n]`.
3. `sMed_radon_plan_log_tail_le` & `sMed_radon_union_tendsto_zero`: medium single-hit
   Chernoff tail using the Radon medium square-load bound `medRadonMain`.
4. `medBlockers_sum_le_of_G3`, `long_survival_neg_log_le_of_med_long`, and
   `compensator_lower_of_med_and_long_bounds`: deterministic Prop 4.4 compensator
   lower bound `n ^ (-249/250 - eta0/10) ≤ compensator (certifiedSchedule cutoff0 eta0 n) q s v`
   from short survival, (G3) medium single-hit load, and long-blocker exposure.
5. `long_lines_log_budget_of_radon` & `eventually_freedman_g4_tail_le`: long-line
   compensator accumulator bound and Freedman `n^(-25)` tail helper. -/

open GridLineSupports PrimitiveLineDivisors RawNibbleProcess RawNibbleLaw RawNibbleOverlap
open NibbleClockWeights NibbleDirectionSupports NibblePlanBounds NibblePlanSubdivision
open NibbleRectanglePlan NibblePhiBounds DiscreteRadonBridge RadonTotalVariation
open NibbleMedDirectionBudget
open NibbleConcreteInstantiation CertificateScheduleSetup CertificateLeafPartition
open CertificateRectangleSchedule CertificateLeafFullCoverage CertificatePrefixAlpha
open CertificateHybridVerifier
open NibbleCertifiedLineLoad NibbleClockHorizonClosure NibbleShortSurvivalClosure
open NibbleConcreteG1G2G3G4Defs NibbleConcreteG3G4Closure NibbleConcreteG3HarmonicAndPlanClosure
open NibbleMedInputs NibbleMedFirstHitLoad NibbleCertifiedDiscreteRadon
open NibbleLogCompensatorBound NibbleG3G4Closure PrimitiveLineHitting
open NibbleAsymptoticRates
open Filter
open scoped BigOperators Topology Classical

namespace NibbleCertifiedG4Closure

set_option maxRecDepth 1024

attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix maxCertDepth

section PieceRoundPrefix

theorem flatMap_take_lt_length {α β : Type*} (f : α → List β) (l : List α) {q : ℕ}
    (hq : q < (l.flatMap f).length) :
    ∃ r : Fin l.length,
      q < ((l.take (r.val + 1)).flatMap f).length ∧
        (l.flatMap f)[q] ∈ f (l.get r) := by
  induction l generalizing q with
  | nil => simp at hq
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append] at hq ⊢
    by_cases hqa : q < (f a).length
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_, ?_⟩
      · simp [hqa]
      · simp only [List.getElem_append_left hqa, List.get_eq_getElem, List.getElem_cons_zero]
        exact List.getElem_mem hqa
    · have hle : (f a).length ≤ q := Nat.le_of_not_lt hqa
      have hq' : q - (f a).length < (tl.flatMap f).length := by omega
      obtain ⟨r', hr'len, hr'mem⟩ := ih hq'
      refine ⟨r'.succ, ?_, ?_⟩
      · simp only [Fin.val_succ, List.take_succ_cons, List.flatMap_cons, List.length_append]
        omega
      · simp only [List.getElem_append_right hle, List.get_eq_getElem,
          Fin.val_succ, List.getElem_cons_succ]
        exact hr'mem

private theorem rectangleSchedule_eq_schedule (sts : List RectangleStage)
    (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    rectangleSchedule sts cutoff η n =
      schedule (subdividedPlan (sts.map (latticeStage n)) cutoff η n) := rfl

private theorem certifiedSchedule_eq_schedule_certifiedPlan (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    certifiedSchedule cutoff η n = schedule (certifiedPlan cutoff η n) :=
  rectangleSchedule_eq_schedule (stages fullLeaves) cutoff η n

private theorem round_exists_piece_prefix_of (ps : List Piece) {cutoff : ℕ} {η : ℝ} {n q : ℕ}
    (hq : q < (subdividedStages ((ps.map rectangle).map (latticeStage n)) η n).length) :
    ∃ r : Fin ps.length,
      q < (subdividedStages ((ps.map (fun p => latticeStage n (rectangle p))).take (r.val + 1)) η n).length ∧
        (rectangleSchedule (ps.map rectangle) cutoff η n).rectangle q =
          (latticeStage n (rectangle (ps.get r))).rectangle := by
  let scale : ℝ := (n : ℝ) ^ (η / 5)
  let base : List Stage := ps.map (fun p => latticeStage n (rectangle p))
  have hbase_eq : (ps.map rectangle).map (latticeStage n) = base := by
    simp [base, List.map_map, Function.comp_def]
  have hq_base : q < (base.flatMap (splitStage scale)).length := by
    simpa only [subdividedStages, rounds, scale, hbase_eq] using hq
  obtain ⟨r0, hr0_len, hr0_mem⟩ := flatMap_take_lt_length (splitStage scale) base hq_base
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
    rw [rectangleSchedule_eq_schedule]
    change ((subdividedStages ((ps.map rectangle).map (latticeStage n)) η n)[q]?.getD ⟨∅, 0⟩).rectangle = _
    rw [hbase_eq]
    change ((base.flatMap (splitStage scale))[q]?.getD ⟨∅, 0⟩).rectangle = _
    rw [List.getElem?_eq_getElem hq_base, Option.getD_some]
  refine ⟨r, ?_, hsched_rect.trans hrect_stage⟩
  simpa only [subdividedStages, rounds, base, scale, r] using hr0_len

private theorem certifiedSchedule_eq_rectangleSchedule_pieces (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    certifiedSchedule cutoff η n =
      rectangleSchedule ((orderedPieces fullLeaves).map rectangle) cutoff η n := rfl

theorem round_exists_piece_prefix {n q : ℕ} (_hn : 0 < n) (hq : q < certifiedRounds eta0 n) :
    ∃ r : Fin (orderedPieces fullLeaves).length,
      q < pieceEndRound n r ∧
        (certifiedSchedule cutoff0 eta0 n).rectangle q =
          (latticeStage n (rectangle ((orderedPieces fullLeaves).get r))).rectangle ∧
        (∀ v ∈ (certifiedSchedule cutoff0 eta0 n).rectangle q,
          v ∈ RawNibbleTarget.grid n ∧
            ((v.1 : ℝ) / n, (v.2 : ℝ) / n) ∈
              region (rectangle ((orderedPieces fullLeaves).get r))) := by
  obtain ⟨r, hr_len, hr_rect⟩ := round_exists_piece_prefix_of (orderedPieces fullLeaves)
    (cutoff := cutoff0) (η := eta0) (n := n) (q := q) hq
  have hr_rect' : (certifiedSchedule cutoff0 eta0 n).rectangle q =
      (latticeStage n (rectangle ((orderedPieces fullLeaves).get r))).rectangle := by
    rw [certifiedSchedule_eq_rectangleSchedule_pieces]
    exact hr_rect
  refine ⟨r, hr_len, hr_rect', ?_⟩
  intro v hv
  rw [hr_rect'] at hv
  exact (mem_latticeStage n _ v).mp hv

end PieceRoundPrefix

section WindowDiscreteRadon

private theorem certifiedPlan_increment_nonneg (n j : ℕ) :
    0 ≤ (certifiedPlan cutoff0 eta0 n).increment j :=
  makePlan_increment_nonneg n cutoff0 _
    (all_round_densities_nonneg _ _ (latticeStages_density_nonneg _ n (stages_density_nonneg fullLeaves))) j

private theorem map_latticeStage_sum_eq (n : ℕ) (ps : List Piece)
    (weight : Finset Point → ℝ) :
    ((ps.map (fun p => latticeStage n (rectangle p))).map
        (fun s => s.density * weight s.rectangle)).sum =
      (ps.map (fun p =>
        (rectangle p).density * weight (latticeStage n (rectangle p)).rectangle)).sum := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.sum_cons, latticeStage]
    congr 1

private theorem list_load_le_piece_prefix (ps : List Piece)
    (n cutoff q : ℕ) (v d : Point) (hn : 0 < n) (s : ℕ) (hs : s < ps.length)
    (hq : q ≤ (subdividedStages ((ps.map (fun p => latticeStage n (rectangle p))).take (s + 1)) eta0 n).length) :
    load (subdividedPlan (ps.map (fun p => latticeStage n (rectangle p))) cutoff eta0 n) v d q ≤
      ((ps.take (s + 1)).map (fun p =>
        (rectangle p).density *
          ((lineVertices (RawNibbleTarget.grid n ∩
            (latticeStage n (rectangle p)).rectangle) v d).card : ℝ) / n)).sum := by
  let stages₀ := ps.map (fun p => latticeStage n (rectangle p))
  let weight : Finset Point → ℝ := fun rect =>
    ((lineVertices (RawNibbleTarget.grid n ∩ rect) v d).card : ℝ) / n
  have hsub : subdividedStages stages₀ eta0 n =
      subdividedStages (stages₀.take (s + 1)) eta0 n ++
        subdividedStages (stages₀.drop (s + 1)) eta0 n := by
    unfold subdividedStages rounds
    rw [← List.flatMap_append, List.take_append_drop]
  have htake : ∀ j < q,
      (subdividedPlan stages₀ cutoff eta0 n).increment j *
        ((lineVertices ((subdividedPlan stages₀ cutoff eta0 n).grid ∩
          (subdividedPlan stages₀ cutoff eta0 n).rectangle j) v d).card : ℝ) / n =
      (subdividedPlan (stages₀.take (s + 1)) cutoff eta0 n).increment j *
        ((lineVertices ((subdividedPlan (stages₀.take (s + 1)) cutoff eta0 n).grid ∩
          (subdividedPlan (stages₀.take (s + 1)) cutoff eta0 n).rectangle j) v d).card : ℝ) / n := by
    intro j hj
    have hj_len : j < (subdividedStages (stages₀.take (s + 1)) eta0 n).length := hj.trans_le hq
    have hstage_eq : (subdividedStages stages₀ eta0 n)[j]? =
        (subdividedStages (stages₀.take (s + 1)) eta0 n)[j]? := by
      rw [hsub, List.getElem?_append_left hj_len]
    simp only [subdividedPlan, makePlan]
    rw [hstage_eq]
  have hload_eq :
      load (subdividedPlan stages₀ cutoff eta0 n) v d q =
        load (subdividedPlan (stages₀.take (s + 1)) cutoff eta0 n) v d q := by
    unfold load
    exact Finset.sum_congr rfl fun j hj => htake j (Finset.mem_range.mp hj)
  have hdens_take : ∀ st ∈ stages₀.take (s + 1), 0 ≤ st.density := by
    intro st hst
    have hm := List.mem_of_mem_take hst
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
    dsimp only [latticeStage, rectangle, StaticDensityCertificate.density]
    exact Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (by norm_num))
  have hsub_le := subdividedPlan_load_le (stages₀.take (s + 1)) cutoff eta0 n q v d hn hdens_take
  have hmap_eq : (stages₀.take (s + 1)).map (fun r => r.density * weight r.rectangle) =
      ((ps.take (s + 1)).map (fun p => latticeStage n (rectangle p))).map
        (fun r => r.density * weight r.rectangle) := by
    simp only [stages₀, List.map_take]
  have hsum_eq := map_latticeStage_sum_eq n (ps.take (s + 1)) weight
  have hrew_sub : ((stages₀.take (s + 1)).map (fun r => r.density *
        ((lineVertices (RawNibbleTarget.grid n ∩ r.rectangle) v d).card : ℝ) / n)) =
      ((stages₀.take (s + 1)).map (fun r => r.density * weight r.rectangle)) := by
    refine List.map_congr_left fun r _ => ?_
    dsimp only [weight]
    ring
  rw [hload_eq]
  refine hsub_le.trans_eq ?_
  rw [hrew_sub, hmap_eq, hsum_eq]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  dsimp only [weight]
  ring

private theorem list_subdividedPlan_eq_of (ps : List Piece) (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    subdividedPlan ((ps.map rectangle).map (latticeStage n)) cutoff η n =
      subdividedPlan (ps.map (fun p => latticeStage n (rectangle p))) cutoff η n := by
  simp [List.map_map, Function.comp_def]

private theorem list_map_sum_eq_fin (l : List Piece) (w : Piece → ℝ) :
    (l.map w).sum = ∑ k : Fin l.length, w (l.get k) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.length_cons,
      List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    congr 1

private theorem int_nonneg_of_real {z : ℤ} (h : (0 : ℝ) ≤ (z : ℝ)) : 0 ≤ z := by
  exact_mod_cast h

private theorem int_lt_nat_of_real {z : ℤ} {n : ℕ} (h : (z : ℝ) < (n : ℝ)) : z < (n : ℤ) := by
  exact_mod_cast h

private theorem list_take_map_sum_eq_iic (ps : List Piece) (w : Piece → ℝ) (s : Fin ps.length) :
    ((ps.take (s.val + 1)).map w).sum = ∑ i ∈ Finset.Iic s, w (ps.get i) := by
  have hsl : s.val + 1 ≤ ps.length := Nat.succ_le_of_lt s.isLt
  have hlen : (ps.take (s.val + 1)).length = s.val + 1 := List.length_take_of_le hsl
  rw [list_map_sum_eq_fin]
  refine Finset.sum_bij (fun k _ => ⟨k.val, k.isLt.trans_le (List.take_sublist _ _).length_le⟩) ?_ ?_ ?_ ?_
  · intro k _
    have hk : k.val < s.val + 1 := Nat.lt_of_lt_of_le k.isLt (by rw [hlen])
    exact Finset.mem_Iic.mpr (Nat.le_of_lt_succ hk)
  · intro k1 _ k2 _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro i hi
    have hi1 : i.val < s.val + 1 := Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hi))
    have hi' : i.val < (ps.take (s.val + 1)).length := by
      rw [List.length_take_of_le hsl]
      exact hi1
    exact ⟨⟨i.val, hi'⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro k _
    simp only [List.get_eq_getElem, List.getElem_take]

private theorem certifiedPlan_load_le_piece_prefix' {n : ℕ} (hn : 0 < n) (v d : Point)
    {q : ℕ} {s : Fin (orderedPieces fullLeaves).length} (hq : q ≤ pieceEndRound n s) :
    load (certifiedPlan cutoff0 eta0 n) v d q ≤
      ∑ i ∈ Finset.Iic s, pieceW i *
        ((lineVertices (RawNibbleTarget.grid n ∩
          (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v d).card : ℝ) / n := by
  have hpref := list_load_le_piece_prefix (orderedPieces fullLeaves) n cutoff0 q v d hn s.val s.isLt hq
  rw [← list_subdividedPlan_eq_of (orderedPieces fullLeaves) cutoff0 eta0 n] at hpref
  change load (certifiedPlan cutoff0 eta0 n) v d q ≤ _ at hpref
  have htake_eq := list_take_map_sum_eq_iic (orderedPieces fullLeaves)
    (fun p => (rectangle p).density *
      ((lineVertices (RawNibbleTarget.grid n ∩ (latticeStage n (rectangle p)).rectangle) v d).card : ℝ) / n)
    s
  refine hpref.trans_eq ?_
  rw [htake_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

private theorem line_count_eq_shrunk_horiz' {n : ℕ} (hn : 0 < n) (v : Point)
    (hv : v ∈ RawNibbleTarget.grid n) (i : Fin (orderedPieces fullLeaves).length)
    {a : ℕ} {b : ℤ} (ha : 0 < a) (hcop : Nat.Coprime a b.natAbs) :
    ((lineVertices (RawNibbleTarget.grid n ∩
      (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v (a, b)).card : ℝ) =
      (((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
        pieceX1 i * n ≤ (v.1 + t * a : ℤ) ∧ (v.1 + t * a : ℤ) ≤ pieceX2 n i * n ∧
        pieceY1 i * n ≤ (v.2 + t * b : ℤ) ∧ (v.2 + t * b : ℤ) ≤ pieceY2 n i * n).card : ℝ) := by
  congr 1
  let lhsSet := lineVertices (RawNibbleTarget.grid n ∩
    (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v (a, b)
  let rhsSet := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
    pieceX1 i * n ≤ (v.1 + t * a : ℤ) ∧ (v.1 + t * a : ℤ) ≤ pieceX2 n i * n ∧
    pieceY1 i * n ≤ (v.2 + t * b : ℤ) ∧ (v.2 + t * b : ℤ) ≤ pieceY2 n i * n
  change lhsSet.card = rhsSet.card
  obtain ⟨hvx0, hvx1, _, _⟩ := (RawNibbleTarget.mem_grid_iff n v).mp hv
  refine Finset.card_bij (fun w _ => (w.1 - v.1) / (a : ℤ)) ?_ ?_ ?_
  · intro w hw
    dsimp only [lhsSet] at hw
    unfold lineVertices at hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hw_int, hdet⟩ := hw
    obtain ⟨hwgrid, hwrect⟩ := Finset.mem_inter.mp hw_int
    obtain ⟨hwx0, hwx1, _, _⟩ := (RawNibbleTarget.mem_grid_iff n w).mp hwgrid
    have hw_reg := ((mem_latticeStage n _ w).mp hwrect).2
    have hdet' : (a : ℤ) * (w.2 - v.2) - b * (w.1 - v.1) = 0 := hdet
    have ha_dvd : (a : ℤ) ∣ b * (w.1 - v.1) := ⟨w.2 - v.2, by linarith⟩
    have hcop_int : IsCoprime (a : ℤ) b := Int.isCoprime_iff_nat_coprime.mpr hcop
    obtain ⟨t, ht⟩ := hcop_int.dvd_of_dvd_mul_left ha_dvd
    have ht_eq : (w.1 - v.1) / (a : ℤ) = t := by
      rw [ht]
      exact Int.mul_ediv_cancel_left t (by exact_mod_cast ha.ne')
    rw [ht_eq]
    have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have hwy : w.2 - v.2 = t * b := by
      apply mul_left_cancel₀ haZ
      calc
        (a : ℤ) * (w.2 - v.2) = b * (w.1 - v.1) := by linarith
        _ = b * ((a : ℤ) * t) := by rw [ht]
        _ = (a : ℤ) * (t * b) := by ring
    have hw1_eq : w.1 = v.1 + t * a := by linarith
    have hw2_eq : w.2 = v.2 + t * b := by linarith
    have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have ht_lo : -(n : ℤ) ≤ t := by nlinarith
    have ht_hi : t ≤ (n : ℤ) := by nlinarith
    have hshr := (piece_lattice_iff_shrunk hn i w.1 w.2).mpr hw_reg
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨ht_lo, ht_hi⟩, ?_⟩
    rw [← hw1_eq, ← hw2_eq]
    exact hshr
  · intro w1 hw1 w2 hw2 heq
    dsimp only [lhsSet] at hw1 hw2
    unfold lineVertices at hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    have hdet1 : (a : ℤ) * (w1.2 - v.2) - b * (w1.1 - v.1) = 0 := hw1.2
    have hdet2 : (a : ℤ) * (w2.2 - v.2) - b * (w2.1 - v.1) = 0 := hw2.2
    have hcop_int : IsCoprime (a : ℤ) b := Int.isCoprime_iff_nat_coprime.mpr hcop
    have hdvd1 : (a : ℤ) ∣ b * (w1.1 - v.1) := ⟨w1.2 - v.2, by linarith⟩
    have hdvd2 : (a : ℤ) ∣ b * (w2.1 - v.1) := ⟨w2.2 - v.2, by linarith⟩
    obtain ⟨t1, ht1⟩ := hcop_int.dvd_of_dvd_mul_left hdvd1
    obtain ⟨t2, ht2⟩ := hcop_int.dvd_of_dvd_mul_left hdvd2
    have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have ht12 : t1 = t2 := by
      have h1 : (w1.1 - v.1) / (a : ℤ) = t1 := by rw [ht1]; exact Int.mul_ediv_cancel_left t1 haZ
      have h2 : (w2.1 - v.1) / (a : ℤ) = t2 := by rw [ht2]; exact Int.mul_ediv_cancel_left t2 haZ
      rw [h1, h2] at heq
      exact heq
    have hw1x : w1.1 = w2.1 := by
      rw [ht12] at ht1
      linarith [ht1, ht2]
    have hw1y : w1.2 = w2.2 := by
      apply mul_left_cancel₀ haZ
      calc
        (a : ℤ) * w1.2 = (a : ℤ) * v.2 + b * (w1.1 - v.1) := by linarith
        _ = (a : ℤ) * v.2 + b * (w2.1 - v.1) := by rw [hw1x]
        _ = (a : ℤ) * w2.2 := by linarith
    exact Prod.ext hw1x hw1y
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    rcases ht with ⟨_, hshr⟩
    let w : Point := (v.1 + t * a, v.2 + t * b)
    have hreg : ((w.1 : ℝ) / n, (w.2 : ℝ) / n) ∈
        region (rectangle ((orderedPieces fullLeaves).get i)) :=
      (piece_lattice_iff_shrunk hn i w.1 w.2).mp hshr
    have hbox := piece_box_bounds hn i
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hwx0 : 0 ≤ w.1 :=
      int_nonneg_of_real (le_trans (mul_nonneg hbox.1 hn_pos.le) hshr.1)
    have hwx1 : w.1 < n :=
      int_lt_nat_of_real (z := w.1) (n := n)
        (lt_of_le_of_lt hshr.2.1 (mul_lt_of_lt_one_left hn_pos hbox.2.1))
    have hwy0 : 0 ≤ w.2 :=
      int_nonneg_of_real (le_trans (mul_nonneg hbox.2.2.1 hn_pos.le) hshr.2.2.1)
    have hwy1 : w.2 < n :=
      int_lt_nat_of_real (z := w.2) (n := n)
        (lt_of_le_of_lt hshr.2.2.2 (mul_lt_of_lt_one_left hn_pos hbox.2.2.2))
    have hwgrid : w ∈ RawNibbleTarget.grid n := (RawNibbleTarget.mem_grid_iff n w).mpr ⟨hwx0, hwx1, hwy0, hwy1⟩
    have hwrect : w ∈ (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle :=
      (mem_latticeStage n _ w).mpr ⟨hwgrid, hreg⟩
    have hwdet : detFromLine v (a, b) w = 0 := by
      unfold detFromLine
      dsimp only [w]
      ring
    have hwmem : w ∈ lhsSet := Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hwgrid, hwrect⟩, hwdet⟩
    have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    refine ⟨w, hwmem, ?_⟩
    dsimp only [w]
    have hdiff : v.1 + t * (a : ℤ) - v.1 = (a : ℤ) * t := by ring
    rw [hdiff]
    exact Int.mul_ediv_cancel_left t haZ

private theorem line_count_eq_shrunk_vert' {n : ℕ} (hn : 0 < n) (v : Point)
    (hv : v ∈ RawNibbleTarget.grid n) (i : Fin (orderedPieces fullLeaves).length)
    {a : ℕ} {b : ℤ} (ha : 0 < a) (hcop : Nat.Coprime a b.natAbs) :
    ((lineVertices (RawNibbleTarget.grid n ∩
      (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v (b, a)).card : ℝ) =
      (((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
        pieceY1 i * n ≤ (v.2 + t * a : ℤ) ∧ (v.2 + t * a : ℤ) ≤ pieceY2 n i * n ∧
        pieceX1 i * n ≤ (v.1 + t * b : ℤ) ∧ (v.1 + t * b : ℤ) ≤ pieceX2 n i * n).card : ℝ) := by
  congr 1
  let lhsSet := lineVertices (RawNibbleTarget.grid n ∩
    (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v (b, a)
  let rhsSet := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
    pieceY1 i * n ≤ (v.2 + t * a : ℤ) ∧ (v.2 + t * a : ℤ) ≤ pieceY2 n i * n ∧
    pieceX1 i * n ≤ (v.1 + t * b : ℤ) ∧ (v.1 + t * b : ℤ) ≤ pieceX2 n i * n
  change lhsSet.card = rhsSet.card
  obtain ⟨_, _, hvy0, hvy1⟩ := (RawNibbleTarget.mem_grid_iff n v).mp hv
  refine Finset.card_bij (fun w _ => (w.2 - v.2) / (a : ℤ)) ?_ ?_ ?_
  · intro w hw
    dsimp only [lhsSet] at hw
    unfold lineVertices at hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hw_int, hdet⟩ := hw
    obtain ⟨hwgrid, hwrect⟩ := Finset.mem_inter.mp hw_int
    obtain ⟨_, _, hwy0, hwy1⟩ := (RawNibbleTarget.mem_grid_iff n w).mp hwgrid
    have hw_reg := ((mem_latticeStage n _ w).mp hwrect).2
    have hdet' : b * (w.2 - v.2) - (a : ℤ) * (w.1 - v.1) = 0 := hdet
    have ha_dvd : (a : ℤ) ∣ b * (w.2 - v.2) := ⟨w.1 - v.1, by linarith⟩
    have hcop_int : IsCoprime (a : ℤ) b := Int.isCoprime_iff_nat_coprime.mpr hcop
    obtain ⟨t, ht⟩ := hcop_int.dvd_of_dvd_mul_left ha_dvd
    have ht_eq : (w.2 - v.2) / (a : ℤ) = t := by
      rw [ht]
      exact Int.mul_ediv_cancel_left t (by exact_mod_cast ha.ne')
    rw [ht_eq]
    have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have hwx : w.1 - v.1 = t * b := by
      apply mul_left_cancel₀ haZ
      calc
        (a : ℤ) * (w.1 - v.1) = b * (w.2 - v.2) := by linarith
        _ = b * ((a : ℤ) * t) := by rw [ht]
        _ = (a : ℤ) * (t * b) := by ring
    have hw1_eq : w.1 = v.1 + t * b := by linarith
    have hw2_eq : w.2 = v.2 + t * a := by linarith
    have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have ht_lo : -(n : ℤ) ≤ t := by nlinarith
    have ht_hi : t ≤ (n : ℤ) := by nlinarith
    have hshr := (piece_lattice_iff_shrunk hn i w.1 w.2).mpr hw_reg
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨ht_lo, ht_hi⟩, ?_⟩
    rw [← hw1_eq, ← hw2_eq]
    exact ⟨hshr.2.2.1, hshr.2.2.2, hshr.1, hshr.2.1⟩
  · intro w1 hw1 w2 hw2 heq
    dsimp only [lhsSet] at hw1 hw2
    unfold lineVertices at hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    have hdet1 : b * (w1.2 - v.2) - (a : ℤ) * (w1.1 - v.1) = 0 := hw1.2
    have hdet2 : b * (w2.2 - v.2) - (a : ℤ) * (w2.1 - v.1) = 0 := hw2.2
    have hcop_int : IsCoprime (a : ℤ) b := Int.isCoprime_iff_nat_coprime.mpr hcop
    have hdvd1 : (a : ℤ) ∣ b * (w1.2 - v.2) := ⟨w1.1 - v.1, by linarith⟩
    have hdvd2 : (a : ℤ) ∣ b * (w2.2 - v.2) := ⟨w2.1 - v.1, by linarith⟩
    obtain ⟨t1, ht1⟩ := hcop_int.dvd_of_dvd_mul_left hdvd1
    obtain ⟨t2, ht2⟩ := hcop_int.dvd_of_dvd_mul_left hdvd2
    have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have ht12 : t1 = t2 := by
      have h1 : (w1.2 - v.2) / (a : ℤ) = t1 := by rw [ht1]; exact Int.mul_ediv_cancel_left t1 haZ
      have h2 : (w2.2 - v.2) / (a : ℤ) = t2 := by rw [ht2]; exact Int.mul_ediv_cancel_left t2 haZ
      rw [h1, h2] at heq
      exact heq
    have hw1y : w1.2 = w2.2 := by
      rw [ht12] at ht1
      linarith [ht1, ht2]
    have hw1x : w1.1 = w2.1 := by
      apply mul_left_cancel₀ haZ
      calc
        (a : ℤ) * w1.1 = (a : ℤ) * v.1 + b * (w1.2 - v.2) := by linarith
        _ = (a : ℤ) * v.1 + b * (w2.2 - v.2) := by rw [hw1y]
        _ = (a : ℤ) * w2.1 := by linarith
    exact Prod.ext hw1x hw1y
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    rcases ht with ⟨_, hshr⟩
    let w : Point := (v.1 + t * b, v.2 + t * a)
    have hshr' : pieceX1 i * n ≤ (w.1 : ℤ) ∧ (w.1 : ℤ) ≤ pieceX2 n i * n ∧
        pieceY1 i * n ≤ (w.2 : ℤ) ∧ (w.2 : ℤ) ≤ pieceY2 n i * n :=
      ⟨hshr.2.2.1, hshr.2.2.2, hshr.1, hshr.2.1⟩
    have hreg : ((w.1 : ℝ) / n, (w.2 : ℝ) / n) ∈
        region (rectangle ((orderedPieces fullLeaves).get i)) :=
      (piece_lattice_iff_shrunk hn i w.1 w.2).mp hshr'
    have hbox := piece_box_bounds hn i
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hwx0 : 0 ≤ w.1 :=
      int_nonneg_of_real (le_trans (mul_nonneg hbox.1 hn_pos.le) hshr'.1)
    have hwx1 : w.1 < n :=
      int_lt_nat_of_real (z := w.1) (n := n)
        (lt_of_le_of_lt hshr'.2.1 (mul_lt_of_lt_one_left hn_pos hbox.2.1))
    have hwy0 : 0 ≤ w.2 :=
      int_nonneg_of_real (le_trans (mul_nonneg hbox.2.2.1 hn_pos.le) hshr'.2.2.1)
    have hwy1 : w.2 < n :=
      int_lt_nat_of_real (z := w.2) (n := n)
        (lt_of_le_of_lt hshr'.2.2.2 (mul_lt_of_lt_one_left hn_pos hbox.2.2.2))
    have hwgrid : w ∈ RawNibbleTarget.grid n := (RawNibbleTarget.mem_grid_iff n w).mpr ⟨hwx0, hwx1, hwy0, hwy1⟩
    have hwrect : w ∈ (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle :=
      (mem_latticeStage n _ w).mpr ⟨hwgrid, hreg⟩
    have hwdet : detFromLine v (b, a) w = 0 := by
      unfold detFromLine
      dsimp only [w]
      ring
    have hwmem : w ∈ lhsSet := Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hwgrid, hwrect⟩, hwdet⟩
    have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    refine ⟨w, hwmem, ?_⟩
    dsimp only [w]
    have hdiff : v.2 + t * (a : ℤ) - v.2 = (a : ℤ) * t := by ring
    rw [hdiff]
    exact Int.mul_ediv_cancel_left t haZ

private theorem certifiedPlan_horiz_window_square_load_le {n A B : ℕ}
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hAB : A ≤ B) (hBn : B ≤ n)
    {q : ℕ} {s : Fin (orderedPieces fullLeaves).length} (hq : q ≤ pieceEndRound n s)
    {v : Point} (hv : v ∈ RawNibbleTarget.grid n) :
    (1 / 2 : ℝ) * ∑ d ∈ ((shortDirections B).filter (fun d => A < directionSize d)).filter
        (fun d => d.2.natAbs ≤ d.1.natAbs),
          load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
      (3 / Real.pi ^ 2) * Real.log ((B : ℝ) / (A : ℝ)) *
        (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
          chordLength (pieceX1 i) (pieceX2 n i) (pieceY1 i) (pieceY2 n i)
            ((v.1 : ℝ) / n) ((v.2 : ℝ) / n) sl) ^ 2) +
        (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2 := by
  have hn0 : 0 < n := hn
  let S := Finset.Iic s
  let D_H := ((shortDirections B).filter (fun d => A < directionSize d)).filter
    (fun d => d.2.natAbs ≤ d.1.natAbs)
  let muDiscH (a : ℕ) (b : ℤ) : ℝ := ∑ i ∈ S, pieceW i *
    ((((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
      pieceX1 i * n ≤ (v.1 + t * a : ℤ) ∧ (v.1 + t * a : ℤ) ≤ pieceX2 n i * n ∧
      pieceY1 i * n ≤ (v.2 + t * b : ℤ) ∧ (v.2 + t * b : ℤ) ≤ pieceY2 n i * n).card : ℝ) / n)
  let pairSet := (Finset.Ioc A B).sigma fun a =>
    (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs)
  have hload_to_pair :
      ∑ d ∈ D_H, load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
        ∑ p ∈ pairSet, (muDiscH p.1 p.2) ^ 2 := by
    refine Finset.sum_le_sum_of_injOn
      (fun d => (⟨d.1.natAbs, d.2⟩ : (a : ℕ) × ℤ)) ?_ ?_ ?_ ?_
    · intro d1 hd1 d2 hd2 heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hd1 hd2
      have h1pos : 0 < d1.1 := by
        rcases (mem_shortDirections_iff.mp hd1.1.1).2.2 with h | rfl
        · exact h
        · have : (1 : ℕ) ≤ 0 := by simpa [directionSize] using hd1.2
          omega
      have h2pos : 0 < d2.1 := by
        rcases (mem_shortDirections_iff.mp hd2.1.1).2.2 with h | rfl
        · exact h
        · have : (1 : ℕ) ≤ 0 := by simpa [directionSize] using hd2.2
          omega
      have hx_nat : d1.1.natAbs = d2.1.natAbs := congrArg Sigma.fst heq
      have hy : d1.2 = d2.2 := congrArg (fun p : (a : ℕ) × ℤ => p.2) heq
      exact Prod.ext (by omega) hy
    · intro p hp
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_filter, Finset.mem_filter] at hd
      obtain ⟨⟨hd_short, hd_gt⟩, hd_h⟩ := hd
      obtain ⟨hd_le, hprim, horient⟩ := mem_shortDirections_iff.mp hd_short
      have hd1_pos : 0 < d.1 := by
        rcases horient with hpos | rfl
        · exact hpos
        · have : (1 : ℕ) ≤ 0 := by simpa [directionSize] using hd_h
          omega
      have hdir_eq : directionSize d = d.1.natAbs := by
        unfold directionSize
        exact max_eq_left hd_h
      have ha_mem : d.1.natAbs ∈ Finset.Ioc A B :=
        Finset.mem_Ioc.mpr ⟨hdir_eq ▸ hd_gt, hdir_eq ▸ hd_le⟩
      have ha_gt1 : 1 < d.1.natAbs := by
        have := (Finset.mem_Ioc.mp ha_mem).1
        omega
      have hcop_ab : Nat.Coprime d.1.natAbs d.2.natAbs := by
        simpa [Int.gcd] using hprim
      have hne_neg : d.2 ≠ -(d.1.natAbs : ℤ) := by
        intro heq
        have habs : d.2.natAbs = d.1.natAbs := by omega
        rw [habs, Nat.coprime_self] at hcop_ab
        omega
      have hb_mem : d.2 ∈ (Finset.Ioc (-(d.1.natAbs : ℤ)) (d.1.natAbs : ℤ)).filter
          (fun b => Nat.Coprime d.1.natAbs b.natAbs) := by
        rw [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by omega, by omega⟩, hcop_ab⟩
      exact Finset.mem_sigma.mpr ⟨ha_mem, hb_mem⟩
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_filter] at hd
      have h1pos : 0 < d.1 := by
        rcases (mem_shortDirections_iff.mp hd.1.1).2.2 with h | rfl
        · exact h
        · have : (1 : ℕ) ≤ 0 := by simpa [directionSize] using hd.2
          omega
      have hcop_ab : Nat.Coprime d.1.natAbs d.2.natAbs := by
        simpa [Int.gcd] using (mem_shortDirections_iff.mp hd.1.1).2.1
      have hload0 : 0 ≤ load (certifiedPlan cutoff0 eta0 n) v d q :=
        load_nonneg _ _ _ _ (fun j _ => certifiedPlan_increment_nonneg n j)
      have hpref := certifiedPlan_load_le_piece_prefix' hn0 v d hq
      have hcnt : ∀ i ∈ S,
          ((lineVertices (RawNibbleTarget.grid n ∩
            (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v d).card : ℝ) =
            (((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
              pieceX1 i * n ≤ (v.1 + t * d.1.natAbs : ℤ) ∧
              (v.1 + t * d.1.natAbs : ℤ) ≤ pieceX2 n i * n ∧
              pieceY1 i * n ≤ (v.2 + t * d.2 : ℤ) ∧
              (v.2 + t * d.2 : ℤ) ≤ pieceY2 n i * n).card : ℝ) := by
        intro i _
        have hd_eq : d = ((d.1.natAbs : ℤ), d.2) := Prod.ext (by omega) rfl
        conv_lhs => rw [hd_eq]
        exact line_count_eq_shrunk_horiz' hn0 v hv i (by omega) hcop_ab
      have hle_mu : load (certifiedPlan cutoff0 eta0 n) v d q ≤ muDiscH d.1.natAbs d.2 := by
        refine hpref.trans_eq ?_
        dsimp only [muDiscH]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hcnt i hi]
        ring
      exact pow_le_pow_left₀ hload0 hle_mu 2
    · intro _ _ _; exact sq_nonneg _
  have hcov : ∀ i ∈ S, ∀ a : ℕ, a ∈ Finset.Ioc A B → ∀ b : ℤ,
      ∀ t : ℤ,
        (pieceX1 i * n ≤ (v.1 + t * a : ℤ) ∧ (v.1 + t * a : ℤ) ≤ pieceX2 n i * n ∧
         pieceY1 i * n ≤ (v.2 + t * b : ℤ) ∧ (v.2 + t * b : ℤ) ≤ pieceY2 n i * n) →
        t ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    intro i _ a ha b t ⟨h1, h2, _, _⟩
    have ha1 : (1 : ℤ) ≤ (a : ℤ) := by
      exact_mod_cast Nat.le_trans hA (Finset.mem_Ioc.mp ha).1.le
    obtain ⟨hvx0, hvx1, _, _⟩ := (RawNibbleTarget.mem_grid_iff n v).mp hv
    have hbox := piece_box_bounds hn0 i
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn0
    have hlo : (0 : ℤ) ≤ v.1 + t * a :=
      int_nonneg_of_real (le_trans (mul_nonneg hbox.1 hn_pos.le) h1)
    have hhi : v.1 + t * a < n :=
      int_lt_nat_of_real (z := v.1 + t * a) (n := n)
        (lt_of_le_of_lt h2 (mul_lt_of_lt_one_left hn_pos hbox.2.1))
    rw [Finset.mem_Icc]
    constructor <;> nlinarith only [hlo, hhi, hvx0, hvx1, ha1]
  have hH_ub := radon_discrete_to_continuous_sum S pieceX1 (pieceX2 n) pieceY1 (pieceY2 n)
    pieceW v.1 v.2 n A B densityBound0 (-(n : ℤ)) (n : ℤ)
    hn0 hA hAB hBn (by norm_num [densityBound0])
    (fun i _ => (pieceX1_lt_pieceX2 hn0 i).le)
    (fun i _ => (pieceY1_lt_pieceY2 hn0 i).le)
    (fun i _ => by have h := piece_box_bounds hn0 i; linarith)
    (fun i _ => by
      rw [abs_of_nonneg (pieceW_nonneg i)]
      exact pieceW_le_bound i)
    (fun sl _ => sum_chordLength_shrunk_le_one hn0 S ((v.1 : ℝ) / n) ((v.2 : ℝ) / n) sl)
    hcov
  have hH_abs := (abs_le.mp hH_ub).2
  have hsum_eq : ∑ p ∈ pairSet, (muDiscH p.1 p.2) ^ 2 =
      ∑ a ∈ Finset.Ioc A B,
        ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
          (muDiscH a b) ^ 2 :=
    (Finset.sum_sigma' (Finset.Ioc A B)
      (fun a => (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs))
      (fun a b => (muDiscH a b) ^ 2)).symm
  have hhalf : (1 / 2 : ℝ) * ∑ d ∈ D_H, load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
      (1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc A B,
        ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
          (muDiscH a b) ^ 2 := by
    rw [← hsum_eq]
    gcongr
  have hH_ub' : (1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc A B,
      ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
        (muDiscH a b) ^ 2 ≤
      (3 / Real.pi ^ 2) * Real.log ((B : ℝ) / (A : ℝ)) *
        (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
          chordLength (pieceX1 i) (pieceX2 n i) (pieceY1 i) (pieceY2 n i)
            ((v.1 : ℝ) / n) ((v.2 : ℝ) / n) sl) ^ 2) +
        (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2 := by
    dsimp only [muDiscH]
    exact sub_le_iff_le_add'.mp hH_abs
  exact hhalf.trans hH_ub'

private theorem certifiedPlan_vert_window_square_load_le {n A B : ℕ}
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hAB : A ≤ B) (hBn : B ≤ n)
    {q : ℕ} {s : Fin (orderedPieces fullLeaves).length} (hq : q ≤ pieceEndRound n s)
    {v : Point} (hv : v ∈ RawNibbleTarget.grid n) :
    (1 / 2 : ℝ) * ∑ d ∈ ((shortDirections B).filter (fun d => A < directionSize d)).filter
        (fun d => ¬ (d.2.natAbs ≤ d.1.natAbs)),
          load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
      (3 / Real.pi ^ 2) * Real.log ((B : ℝ) / (A : ℝ)) *
        (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
          chordLength (pieceY1 i) (pieceY2 n i) (pieceX1 i) (pieceX2 n i)
            ((v.2 : ℝ) / n) ((v.1 : ℝ) / n) sl) ^ 2) +
        (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2 := by
  have hn0 : 0 < n := hn
  let S := Finset.Iic s
  let D_V := ((shortDirections B).filter (fun d => A < directionSize d)).filter
    (fun d => ¬ (d.2.natAbs ≤ d.1.natAbs))
  let muDiscV (a : ℕ) (b : ℤ) : ℝ := ∑ i ∈ S, pieceW i *
    ((((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
      pieceY1 i * n ≤ (v.2 + t * a : ℤ) ∧ (v.2 + t * a : ℤ) ≤ pieceY2 n i * n ∧
      pieceX1 i * n ≤ (v.1 + t * b : ℤ) ∧ (v.1 + t * b : ℤ) ≤ pieceX2 n i * n).card : ℝ) / n)
  let pairSet := (Finset.Ioc A B).sigma fun a =>
    (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs)
  let bMap (d : Point) : ℤ := if 0 ≤ d.2 then d.1 else -d.1
  have hload_to_pair :
      ∑ d ∈ D_V, load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
        ∑ p ∈ pairSet, (muDiscV p.1 p.2) ^ 2 := by
    refine Finset.sum_le_sum_of_injOn
      (fun d => (⟨d.2.natAbs, bMap d⟩ : (a : ℕ) × ℤ)) ?_ ?_ ?_ ?_
    · intro d1 hd1 d2 hd2 heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hd1 hd2
      have h1pos : 0 < d1.2.natAbs := by have := hd1.1.2; have := hd1.2; unfold directionSize at *; omega
      have h2pos : 0 < d2.2.natAbs := by have := hd2.1.2; have := hd2.2; unfold directionSize at *; omega
      have hy_nat : d1.2.natAbs = d2.2.natAbs := congrArg Sigma.fst heq
      have hb_eq : bMap d1 = bMap d2 := congrArg (fun p : (a : ℕ) × ℤ => p.2) heq
      rcases (mem_shortDirections_iff.mp hd1.1.1).2.2 with h1 | h1
      · rcases (mem_shortDirections_iff.mp hd2.1.1).2.2 with h2 | h2
        · have hsgn1 : (0 ≤ d1.2) = (0 ≤ d2.2) := by
            by_cases s1 : 0 ≤ d1.2 <;> by_cases s2 : 0 ≤ d2.2
            · simp [s1, s2]
            · exfalso; unfold bMap at hb_eq; simp [s1, s2] at hb_eq; omega
            · exfalso; unfold bMap at hb_eq; simp [s1, s2] at hb_eq; omega
            · simp [s1, s2]
          by_cases s1 : 0 ≤ d1.2
          · have s2 : 0 ≤ d2.2 := hsgn1 ▸ s1
            have hb1 : d1.1 = d2.1 := by simpa [bMap, s1, s2] using hb_eq
            exact Prod.ext hb1 (by omega)
          · have s2 : ¬ (0 ≤ d2.2) := hsgn1 ▸ s1
            have hb1 : d1.1 = d2.1 := by simpa [bMap, s1, s2] using hb_eq
            exact Prod.ext hb1 (by omega)
        · exfalso
          have hd20 : d2 = (0, 1) := h2
          rw [hd20] at hb_eq
          simp only [bMap, zero_le_one, ↓reduceIte, neg_zero] at hb_eq
          have h10 : d1.1 = 0 := by
            unfold bMap at hb_eq; split_ifs at hb_eq <;> omega
          omega
      · rcases (mem_shortDirections_iff.mp hd2.1.1).2.2 with h2 | h2
        · exfalso
          have hd10 : d1 = (0, 1) := h1
          rw [hd10] at hb_eq
          simp only [bMap, zero_le_one, ↓reduceIte, neg_zero] at hb_eq
          have h20 : d2.1 = 0 := by
            unfold bMap at hb_eq; split_ifs at hb_eq <;> omega
          omega
        · rw [h1, h2]
    · intro p hp
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_filter, Finset.mem_filter] at hd
      obtain ⟨⟨hd_short, hd_gt⟩, hd_v⟩ := hd
      obtain ⟨hd_le, hprim, _⟩ := mem_shortDirections_iff.mp hd_short
      have hdir_eq : directionSize d = d.2.natAbs := by
        unfold directionSize
        exact max_eq_right (by omega)
      have ha_mem : d.2.natAbs ∈ Finset.Ioc A B :=
        Finset.mem_Ioc.mpr ⟨hdir_eq ▸ hd_gt, hdir_eq ▸ hd_le⟩
      have ha_gt1 : 1 < d.2.natAbs := by
        have := (Finset.mem_Ioc.mp ha_mem).1
        omega
      have hcop_ab : Nat.Coprime d.2.natAbs (bMap d).natAbs := by
        have hbabs : (bMap d).natAbs = d.1.natAbs := by
          unfold bMap; split_ifs <;> simp
        rw [hbabs]
        exact Nat.coprime_comm.mp (by simpa [Int.gcd] using hprim)
      have hne_neg : bMap d ≠ -(d.2.natAbs : ℤ) := by
        intro heq
        have habs : (bMap d).natAbs = d.2.natAbs := by omega
        rw [habs, Nat.coprime_self] at hcop_ab
        omega
      have hb_mem : bMap d ∈ (Finset.Ioc (-(d.2.natAbs : ℤ)) (d.2.natAbs : ℤ)).filter
          (fun b => Nat.Coprime d.2.natAbs b.natAbs) := by
        rw [Finset.mem_filter, Finset.mem_Ioc]
        have hbabs : (bMap d).natAbs = d.1.natAbs := by
          unfold bMap; split_ifs <;> simp
        exact ⟨⟨by omega, by omega⟩, hcop_ab⟩
      exact Finset.mem_sigma.mpr ⟨ha_mem, hb_mem⟩
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_filter] at hd
      have ha_pos : 0 < d.2.natAbs := by
        have := hd.1.2; have := hd.2; unfold directionSize at *; omega
      have hcop_ab : Nat.Coprime d.2.natAbs (bMap d).natAbs := by
        have hbabs : (bMap d).natAbs = d.1.natAbs := by
          unfold bMap; split_ifs <;> simp
        rw [hbabs]
        exact Nat.coprime_comm.mp (by simpa [Int.gcd] using (mem_shortDirections_iff.mp hd.1.1).2.1)
      have hload0 : 0 ≤ load (certifiedPlan cutoff0 eta0 n) v d q :=
        load_nonneg _ _ _ _ (fun j _ => certifiedPlan_increment_nonneg n j)
      have hpref := certifiedPlan_load_le_piece_prefix' hn0 v d hq
      have hline_eq : ∀ i ∈ S,
          lineVertices (RawNibbleTarget.grid n ∩
            (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v d =
          lineVertices (RawNibbleTarget.grid n ∩
            (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v
            (bMap d, (d.2.natAbs : ℤ)) := by
        intro i _
        unfold lineVertices
        congr 1
        ext w
        unfold detFromLine bMap
        split_ifs with hsgn
        · have hd2 : (d.2.natAbs : ℤ) = d.2 := by omega
          rw [hd2]
        · have hd2 : (d.2.natAbs : ℤ) = -d.2 := by omega
          rw [hd2]
          constructor <;> intro h <;> linarith
      have hcnt : ∀ i ∈ S,
          ((lineVertices (RawNibbleTarget.grid n ∩
            (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v d).card : ℝ) =
            (((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
              pieceY1 i * n ≤ (v.2 + t * d.2.natAbs : ℤ) ∧
              (v.2 + t * d.2.natAbs : ℤ) ≤ pieceY2 n i * n ∧
              pieceX1 i * n ≤ (v.1 + t * bMap d : ℤ) ∧
              (v.1 + t * bMap d : ℤ) ≤ pieceX2 n i * n).card : ℝ) := by
        intro i hi
        rw [hline_eq i hi]
        exact line_count_eq_shrunk_vert' hn0 v hv i ha_pos hcop_ab
      have hle_mu : load (certifiedPlan cutoff0 eta0 n) v d q ≤ muDiscV d.2.natAbs (bMap d) := by
        refine hpref.trans_eq ?_
        dsimp only [muDiscV]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hcnt i hi]
        ring
      exact pow_le_pow_left₀ hload0 hle_mu 2
    · intro _ _ _; exact sq_nonneg _
  have hcov : ∀ i ∈ S, ∀ a : ℕ, a ∈ Finset.Ioc A B → ∀ b : ℤ,
      ∀ t : ℤ,
        (pieceY1 i * n ≤ (v.2 + t * a : ℤ) ∧ (v.2 + t * a : ℤ) ≤ pieceY2 n i * n ∧
         pieceX1 i * n ≤ (v.1 + t * b : ℤ) ∧ (v.1 + t * b : ℤ) ≤ pieceX2 n i * n) →
        t ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    intro i _ a ha b t ⟨h1, h2, _, _⟩
    have ha1 : (1 : ℤ) ≤ (a : ℤ) := by
      exact_mod_cast Nat.le_trans hA (Finset.mem_Ioc.mp ha).1.le
    obtain ⟨_, _, hvy0, hvy1⟩ := (RawNibbleTarget.mem_grid_iff n v).mp hv
    have hbox := piece_box_bounds hn0 i
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn0
    have hlo : (0 : ℤ) ≤ v.2 + t * a :=
      int_nonneg_of_real (le_trans (mul_nonneg hbox.2.2.1 hn_pos.le) h1)
    have hhi : v.2 + t * a < n :=
      int_lt_nat_of_real (z := v.2 + t * a) (n := n)
        (lt_of_le_of_lt h2 (mul_lt_of_lt_one_left hn_pos hbox.2.2.2))
    rw [Finset.mem_Icc]
    constructor <;> nlinarith only [hlo, hhi, hvy0, hvy1, ha1]
  have hV_ub := radon_discrete_to_continuous_sum S pieceY1 (pieceY2 n) pieceX1 (pieceX2 n)
    pieceW v.2 v.1 n A B densityBound0 (-(n : ℤ)) (n : ℤ)
    hn0 hA hAB hBn (by norm_num [densityBound0])
    (fun i _ => (pieceY1_lt_pieceY2 hn0 i).le)
    (fun i _ => (pieceX1_lt_pieceX2 hn0 i).le)
    (fun i _ => by have h := piece_box_bounds hn0 i; linarith)
    (fun i _ => by
      rw [abs_of_nonneg (pieceW_nonneg i)]
      exact pieceW_le_bound i)
    (fun sl _ => sum_chordLength_shrunk_swap_le_one hn0 S ((v.1 : ℝ) / n) ((v.2 : ℝ) / n) sl)
    hcov
  have hV_abs := (abs_le.mp hV_ub).2
  have hsum_eq : ∑ p ∈ pairSet, (muDiscV p.1 p.2) ^ 2 =
      ∑ a ∈ Finset.Ioc A B,
        ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
          (muDiscV a b) ^ 2 :=
    (Finset.sum_sigma' (Finset.Ioc A B)
      (fun a => (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs))
      (fun a b => (muDiscV a b) ^ 2)).symm
  have hhalf : (1 / 2 : ℝ) * ∑ d ∈ D_V, load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
      (1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc A B,
        ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
          (muDiscV a b) ^ 2 := by
    rw [← hsum_eq]
    gcongr
  have hV_ub' : (1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc A B,
      ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
        (muDiscV a b) ^ 2 ≤
      (3 / Real.pi ^ 2) * Real.log ((B : ℝ) / (A : ℝ)) *
        (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
          chordLength (pieceY1 i) (pieceY2 n i) (pieceX1 i) (pieceX2 n i)
            ((v.2 : ℝ) / n) ((v.1 : ℝ) / n) sl) ^ 2) +
        (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2 := by
    dsimp only [muDiscV]
    exact sub_le_iff_le_add'.mp hV_abs
  exact hhalf.trans hV_ub'

/-- Window discrete Radon square-load bound on `certifiedPlan cutoff0 eta0 n`
for any `1 ≤ A ≤ B ≤ n`. -/
theorem certifiedPlan_window_square_load_le
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds)
    {n A B : ℕ} (hn : 1 ≤ n) (hA : 1 ≤ A) (hAB : A ≤ B) (hBn : B ≤ n)
    {q : ℕ} {s r : Fin (orderedPieces fullLeaves).length} (hsr : s ≤ r)
    (hq : q ≤ pieceEndRound n s) {v : Point} (hv : v ∈ RawNibbleTarget.grid n)
    (hvr : ((v.1 : ℝ) / n, (v.2 : ℝ) / n) ∈
      NibbleRectanglePlan.region (rectangle ((orderedPieces fullLeaves).get r))) :
    (1 / 2 : ℝ) * ∑ d ∈ (shortDirections B).filter (fun d => A < directionSize d),
        load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
      (249 / 250 : ℝ) * Real.log ((B : ℝ) / (A : ℝ)) + radonConstError := by
  let D := (shortDirections B).filter (fun d => A < directionSize d)
  have hpart_D : ∑ d ∈ D, load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 =
      (∑ d ∈ D.filter (fun d => d.2.natAbs ≤ d.1.natAbs), load (certifiedPlan cutoff0 eta0 n) v d q ^ 2) +
        ∑ d ∈ D.filter (fun d => ¬ (d.2.natAbs ≤ d.1.natAbs)), load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not D (fun d => d.2.natAbs ≤ d.1.natAbs)
      (fun d => load (certifiedPlan cutoff0 eta0 n) v d q ^ 2)).symm
  have hH := certifiedPlan_horiz_window_square_load_le hn hA hAB hBn hq hv
  have hV := certifiedPlan_vert_window_square_load_le hn hA hAB hBn hq hv
  obtain ⟨hvx0, hvx1, hvy0, hvy1⟩ := (RawNibbleTarget.mem_grid_iff n v).mp hv
  have halp := shrunk_alpha_le_future_bounds hBounds hn hsr hvx0 hvx1 hvy0 hvy1 hvr
  have hlog_nn : 0 ≤ Real.log ((B : ℝ) / (A : ℝ)) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast hA)).mpr (by exact_mod_cast hAB))
  have herr_mono : (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2 ≤
      radonConstError / 2 := by
    have hS : ((Finset.Iic s).card : ℝ) ≤ ((orderedPieces fullLeaves).length : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (Finset.Iic s)).trans_eq (Fintype.card_fin _)
    unfold radonConstError
    have h1 : (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2 ≤
        (18 + 82 * ((orderedPieces fullLeaves).length : ℝ) +
          ((orderedPieces fullLeaves).length : ℝ) ^ 2) * densityBound0 ^ 2 := by
      gcongr
    linarith
  calc
    (1 / 2 : ℝ) * ∑ d ∈ D, load (certifiedPlan cutoff0 eta0 n) v d q ^ 2
        = (1 / 2 : ℝ) * ∑ d ∈ D.filter (fun d => d.2.natAbs ≤ d.1.natAbs),
            load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 +
          (1 / 2 : ℝ) * ∑ d ∈ D.filter (fun d => ¬ (d.2.natAbs ≤ d.1.natAbs)),
            load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 := by
          rw [hpart_D, mul_add]
    _ ≤ ((3 / Real.pi ^ 2) * Real.log ((B : ℝ) / (A : ℝ)) *
            (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
              chordLength (pieceX1 i) (pieceX2 n i) (pieceY1 i) (pieceY2 n i)
                ((v.1 : ℝ) / n) ((v.2 : ℝ) / n) sl) ^ 2) +
          (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2) +
          ((3 / Real.pi ^ 2) * Real.log ((B : ℝ) / (A : ℝ)) *
            (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
              chordLength (pieceY1 i) (pieceY2 n i) (pieceX1 i) (pieceX2 n i)
                ((v.2 : ℝ) / n) ((v.1 : ℝ) / n) sl) ^ 2) +
          (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2) :=
          add_le_add hH hV
    _ = Real.log ((B : ℝ) / (A : ℝ)) *
            ((3 / Real.pi ^ 2) *
              ((∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
                chordLength (pieceX1 i) (pieceX2 n i) (pieceY1 i) (pieceY2 n i)
                  ((v.1 : ℝ) / n) ((v.2 : ℝ) / n) sl) ^ 2) +
               (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
                chordLength (pieceY1 i) (pieceY2 n i) (pieceX1 i) (pieceX2 n i)
                  ((v.2 : ℝ) / n) ((v.1 : ℝ) / n) sl) ^ 2))) +
          2 * ((18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2) := by ring
    _ ≤ Real.log ((B : ℝ) / (A : ℝ)) * (249 / 250 : ℝ) + radonConstError := by
          refine add_le_add (mul_le_mul_of_nonneg_left halp hlog_nn) (by linarith)
    _ = (249 / 250 : ℝ) * Real.log ((B : ℝ) / (A : ℝ)) + radonConstError := by ring

end WindowDiscreteRadon

section MediumSingleHitRadonTail

noncomputable def medRadonMain (n q : ℕ) (K : ℝ) (floor : ℕ → ℝ) : ℝ :=
  (1 + eta0 / 100) *
    (K * ((249 / 250 : ℝ) * Real.log ((aStar0 n : ℝ) / (cutoff0 : ℝ)) + radonConstError) +
      8 * densityBound0 * (aStar0 n : ℝ) *
        ∑ r ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment r * floor r)

private theorem sMed_radon_plan_log_tail_le_aux
    {n q : ℕ} (hn : 1 ≤ n) (sc : Schedule) (hsc : sc = schedule (certifiedPlan cutoff0 eta0 n))
    (v : Point) (active : ℕ → State → Prop) (k floor : ℕ → ℝ) (K : ℝ)
    (hk : ∀ j, 0 ≤ k j) (hf : ∀ j, 0 ≤ floor j)
    (hinc : ∀ j, 0 ≤ (certifiedPlan cutoff0 eta0 n).increment j)
    (hactive : ∀ j st bits, active (j + 1) (transition sc j st bits) → active j st)
    (hG3 : ∀ j < q, ∀ st, Reachable sc j 0 initial st → active j st →
      ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ st.raw).card ≤ 1 →
        NibbleGammaEventOne.hittingWeight sc j st
            (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d) ≤
          k j * ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
            (certifiedPlan cutoff0 eta0 n).rectangle j) v d).card : ℝ) /
            (certifiedPlan cutoff0 eta0 n).side + floor j)
    (hbudget :
      (∑ j ∈ Finset.range q, ∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        (Real.exp (medTheta * futureLoad (certifiedPlan cutoff0 eta0 n) q j v d) - 1) *
          g3HitCap (certifiedPlan cutoff0 eta0 n) v k floor j d) ≤
        medTheta * medRadonMain n q K floor) :
    let D := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
    expectationFrom sc (fun out =>
      if active q out ∧ medRadonMain n q K floor + eta0 / 25 * Real.log (n : ℝ) ≤
          ∑ d ∈ D, singleHitLoad (certifiedPlan cutoff0 eta0 n) q v d out
      then (1 : ℝ) else 0) q 0 initial ≤ (n : ℝ) ^ (-20 : ℝ) := by
  subst hsc
  have htail := sMed_load_tail_le_of_G3 (certifiedPlan cutoff0 eta0 n) q (aStar0 n) v active k floor
    medTheta (medRadonMain n q K floor + eta0 / 25 * Real.log (n : ℝ)) hinc medTheta_pos.le hk hf
    hactive hG3
  have hexp : Real.exp (-(medTheta * (medRadonMain n q K floor + eta0 / 25 * Real.log (n : ℝ))) +
      ∑ j ∈ Finset.range q, ∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        (Real.exp (medTheta * futureLoad (certifiedPlan cutoff0 eta0 n) q j v d) - 1) *
          g3HitCap (certifiedPlan cutoff0 eta0 n) v k floor j d) ≤
      (n : ℝ) ^ (-20 : ℝ) := by
    have h1 := Real.exp_le_exp.mpr
      (add_le_add_right hbudget (-(medTheta * (medRadonMain n q K floor + eta0 / 25 * Real.log (n : ℝ)))))
    have h2 := med_excess_tail_le (n := (n : ℝ)) (main := medRadonMain n q K floor) (err := 0)
      (by exact_mod_cast hn)
    simp only [add_zero, Real.exp_zero, one_mul] at h2
    exact h1.trans h2
  exact htail.trans hexp

theorem sMed_radon_plan_log_tail_le
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds)
    {n : ℕ} (hn : 1 ≤ n) (hcut : cutoff0 ≤ aStar0 n) (haStar : aStar0 n ≤ n)
    {q : ℕ} {s r : Fin (orderedPieces fullLeaves).length} (hsr : s ≤ r)
    (hq : q ≤ pieceEndRound n s) {v : Point} (hv : v ∈ RawNibbleTarget.grid n)
    (hvr : ((v.1 : ℝ) / n, (v.2 : ℝ) / n) ∈
      NibbleRectanglePlan.region (rectangle ((orderedPieces fullLeaves).get r)))
    (active : ℕ → State → Prop) (k floor : ℕ → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hk : ∀ j, 0 ≤ k j) (hkK : ∀ j < q, k j ≤ K) (hf : ∀ j, 0 ≤ floor j)
    (hactive : ∀ j st bits,
      active (j + 1) (transition (certifiedSchedule cutoff0 eta0 n) j st bits) → active j st)
    (hG3 : ∀ j < q, ∀ st,
      Reachable (certifiedSchedule cutoff0 eta0 n) j 0 initial st → active j st →
      ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d ∩ st.raw).card ≤ 1 →
        NibbleGammaEventOne.hittingWeight (certifiedSchedule cutoff0 eta0 n) j st
            (lineVertices (certifiedPlan cutoff0 eta0 n).grid v d) ≤
          k j * ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
            (certifiedPlan cutoff0 eta0 n).rectangle j) v d).card : ℝ) /
            (certifiedPlan cutoff0 eta0 n).side + floor j) :
    let D := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
    expectationFrom (certifiedSchedule cutoff0 eta0 n) (fun out =>
      if active q out ∧ medRadonMain n q K floor + eta0 / 25 * Real.log (n : ℝ) ≤
          ∑ d ∈ D, singleHitLoad (certifiedPlan cutoff0 eta0 n) q v d out
      then (1 : ℝ) else 0) q 0 initial ≤ (n : ℝ) ^ (-20 : ℝ) := by
  have hinc : ∀ j, 0 ≤ (certifiedPlan cutoff0 eta0 n).increment j :=
    fun j => certifiedPlan_increment_nonneg n j
  have hsq : (1 / 2 : ℝ) * ∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
      load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
      (249 / 250 : ℝ) * Real.log ((aStar0 n : ℝ) / (cutoff0 : ℝ)) + radonConstError :=
    certifiedPlan_window_square_load_le hBounds hn (by norm_num [cutoff0]) hcut haStar hsr hq hv hvr
  have hsum : (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
      load (certifiedPlan cutoff0 eta0 n) v d q) ≤ 8 * densityBound0 * (aStar0 n : ℝ) :=
    med_load_sum_le hn q v
  have hfloor_nn : 0 ≤ ∑ j ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment j * floor j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hinc j) (hf j)
  have hmom := sMed_certified_moment_le hn q v k floor K hK hinc
    (fun j hj => ⟨hk j, hkK j hj⟩) (fun j _ => hf j)
  have hbudget :
      (∑ j ∈ Finset.range q, ∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        (Real.exp (medTheta * futureLoad (certifiedPlan cutoff0 eta0 n) q j v d) - 1) *
          g3HitCap (certifiedPlan cutoff0 eta0 n) v k floor j d) ≤
        medTheta * medRadonMain n q K floor := by
    refine hmom.trans ?_
    have hcoeff_nn : 0 ≤ (1 + eta0 / 100) * medTheta :=
      mul_nonneg (by norm_num [eta0]) medTheta_pos.le
    calc
      ((1 + eta0 / 100) * medTheta) *
          (K * (1 / 2 : ℝ) * (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
            load (certifiedPlan cutoff0 eta0 n) v d q ^ 2) +
            (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
              load (certifiedPlan cutoff0 eta0 n) v d q) *
              ∑ r ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment r * floor r)
          ≤ ((1 + eta0 / 100) * medTheta) *
              (K * ((249 / 250 : ℝ) * Real.log ((aStar0 n : ℝ) / (cutoff0 : ℝ)) + radonConstError) +
                (8 * densityBound0 * (aStar0 n : ℝ)) *
                  ∑ r ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment r * floor r) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hcoeff_nn
            · rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hsq hK
            · exact mul_le_mul_of_nonneg_right hsum hfloor_nn
      _ = medTheta * medRadonMain n q K floor := by
            unfold medRadonMain
            ring
  exact sMed_radon_plan_log_tail_le_aux hn (certifiedSchedule cutoff0 eta0 n)
    (certifiedSchedule_eq_schedule_certifiedPlan cutoff0 eta0 n)
    v active k floor K hk hf hinc hactive hG3 hbudget

theorem sMed_radon_union_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (certifiedRounds eta0 n : ℝ) * ((RawNibbleTarget.grid n).card : ℝ) *
        (n : ℝ) ^ (-20 : ℝ)) atTop (𝓝 0) := by
  simpa only [Real.exp_zero, one_mul] using sMed_log_union_tendsto_zero 0

end MediumSingleHitRadonTail

section CompensatorLowerAssembly

noncomputable def medBlockers (sc : Schedule) (j : ℕ) (s : State) (aStar : ℕ) (v : Point) :
    Finset Point :=
  (longBlockers sc j s v).filter (fun w => stepSize v w ≤ aStar)

noncomputable def longLongBlockers (sc : Schedule) (j : ℕ) (s : State) (aStar : ℕ) (v : Point) :
    Finset Point :=
  (longBlockers sc j s v).filter (fun w => aStar < stepSize v w)

private theorem canonical_dir_of_grid_pair {B : ℕ} (v w : Point)
    (hne : w ≠ v) (hstep : stepSize v w ≤ B) :
    ∃ d ∈ shortDirections B, directionSize d = stepSize v w ∧ detFromLine v d w = 0 := by
  let dx : ℤ := w.1 - v.1
  let dy : ℤ := w.2 - v.2
  let g : ℕ := displacementGCD v w
  have hg : 0 < g := by
    by_cases hx : dx = 0
    · have hy : dy ≠ 0 := fun h => hne (Prod.ext (by omega) (by omega))
      exact Int.gcd_pos_of_ne_zero_right dx hy
    · exact Int.gcd_pos_of_ne_zero_left dy hx
  let d0 : Point := (dx / (g : ℤ), dy / (g : ℤ))
  have hd0_gcd : Int.gcd d0.1 d0.2 = 1 := Int.gcd_ediv_gcd_ediv_gcd hg
  have hxDvd : (g : ℤ) ∣ dx := Int.gcd_dvd_left dx dy
  have hyDvd : (g : ℤ) ∣ dy := Int.gcd_dvd_right dx dy
  have hdx_eq : dx = (g : ℤ) * d0.1 := (Int.mul_ediv_cancel' hxDvd).symm
  have hdy_eq : dy = (g : ℤ) * d0.2 := (Int.mul_ediv_cancel' hyDvd).symm
  have hstep_d0 : directionSize d0 = stepSize v w := by
    unfold stepSize directionSize displacementGCD
    change max (dx / (g : ℤ)).natAbs (dy / (g : ℤ)).natAbs = max dx.natAbs dy.natAbs / g
    have hg_def : g = displacementGCD v w := rfl
    change max d0.1.natAbs d0.2.natAbs = max dx.natAbs dy.natAbs / g
    have hxabs := congrArg Int.natAbs hdx_eq
    have hyabs := congrArg Int.natAbs hdy_eq
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hxabs hyabs
    rw [hxabs, hyabs, Nat.mul_max_mul_left, Nat.mul_div_cancel_left _ hg]
  have hd0_ne : d0 ≠ (0, 0) := by
    intro h0
    rw [h0] at hd0_gcd
    norm_num at hd0_gcd
  let d : Point :=
    if 0 < d0.1 then d0 else if d0.1 < 0 then (-d0.1, -d0.2)
    else if 0 < d0.2 then (0, 1) else (0, 1)
  have hd0_zero : d0.1 = 0 → d0.2 = 1 ∨ d0.2 = -1 := by
    intro h1
    rw [h1, Int.gcd_zero_left] at hd0_gcd
    omega
  have hd_eq_or_neg : d = d0 ∨ d = (-d0.1, -d0.2) := by
    unfold d
    split_ifs with h1 h2 h3
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have h10 : d0.1 = 0 := by omega
      rcases hd0_zero h10 with h21 | h21
      · exact Or.inl (Prod.ext h10.symm h21.symm)
      · exfalso; omega
    · have h10 : d0.1 = 0 := by omega
      rcases hd0_zero h10 with h21 | h21
      · exfalso; omega
      · exact Or.inr (Prod.ext (by omega) (by omega))
  have hd_orient : 0 < d.1 ∨ d = (0, 1) := by
    unfold d
    split_ifs with h1 h2
    · exact Or.inl h1
    · exact Or.inl (by omega)
    · exact Or.inr rfl
    · exact Or.inr rfl
  have hd_gcd : Int.gcd d.1 d.2 = 1 := by
    rcases hd_eq_or_neg with heq | hneg
    · rw [heq]
      exact hd0_gcd
    · rw [hneg]
      simpa [Int.gcd] using hd0_gcd
  have hd_size : directionSize d = stepSize v w := by
    rcases hd_eq_or_neg with heq | hneg
    · rw [heq]
      exact hstep_d0
    · rw [hneg]
      simpa [directionSize] using hstep_d0
  have hd_det : detFromLine v d w = 0 := by
    have h0 : detFromLine v d0 w = 0 := by
      unfold detFromLine
      change d0.1 * dy - d0.2 * dx = 0
      rw [hdx_eq, hdy_eq]
      ring
    rcases hd_eq_or_neg with heq | hneg
    · rw [heq]
      exact h0
    · rw [hneg]
      unfold detFromLine at h0 ⊢
      dsimp only
      linarith
  have hd_mem : d ∈ shortDirections B :=
    mem_shortDirections_iff.mpr ⟨hd_size.le.trans hstep, hd_gcd, hd_orient⟩
  exact ⟨d, hd_mem, hd_size, hd_det⟩

private theorem witnesses_eq_lineSupport_raw {s : State} {grid : Finset Point}
    (hs_sub : s.raw ⊆ grid) {v w d : Point}
    (hd_ne : d ≠ (0, 0)) (hv_not : v ∉ s.raw) (hwv : w ≠ v) (hdet : detFromLine v d w = 0) :
    witnesses s v w = lineSupport grid v d ∩ s.raw := by
  have heq : ∀ z : Point, det v w z = 0 ↔ detFromLine v d z = 0 := by
    intro z
    have h1 : d.1 * (w.2 - v.2) - d.2 * (w.1 - v.1) = 0 := hdet
    have hdx : (w.1 - v.1) * detFromLine v d z = d.1 * det v w z := by
      unfold det detFromLine
      linear_combination (z.1 - v.1) * h1
    have hdy : (w.2 - v.2) * detFromLine v d z = d.2 * det v w z := by
      unfold det detFromLine
      linear_combination (z.2 - v.2) * h1
    have hd_nz : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      by_contra h
      push_neg at h
      exact hd_ne (Prod.ext h.1 h.2)
    have hw_nz : w.1 - v.1 ≠ 0 ∨ w.2 - v.2 ≠ 0 := by
      by_contra h
      push_neg at h
      exact hwv (Prod.ext (by omega) (by omega))
    constructor
    · intro hz
      rw [hz, mul_zero] at hdx hdy
      rcases hw_nz with hwx | hwy
      · exact (mul_eq_zero.mp hdx).resolve_left hwx
      · exact (mul_eq_zero.mp hdy).resolve_left hwy
    · intro hz
      rw [hz, mul_zero] at hdx hdy
      rcases hd_nz with hdx0 | hdy0
      · exact (mul_eq_zero.mp hdx.symm).resolve_left hdx0
      · exact (mul_eq_zero.mp hdy.symm).resolve_left hdy0
  ext z
  simp only [witnesses, lineSupport, lineVertices, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_erase]
  constructor
  · rintro ⟨hzraw, hzv, hdetz⟩
    exact ⟨⟨⟨hzv, hs_sub hzraw⟩, (heq z).mp hdetz⟩, hzraw⟩
  · rintro ⟨⟨⟨hzv, _⟩, hdetz⟩, hzraw⟩
    exact ⟨hzraw, hzv, (heq z).mpr hdetz⟩

private theorem run_raw_subset_grid (sc : Schedule) (bits : ℕ → Point → Bool) (j : ℕ) :
    (run sc bits j).raw ⊆ sc.grid := by
  induction j with
  | zero => exact Finset.empty_subset _
  | succ j ih =>
    intro x hx
    change x ∈ (run sc bits j).raw ∪ drawn sc j (run sc bits j) (bits j) at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ih hx
    · exact ((mem_candidates_iff sc j (run sc bits j) x).mp (Finset.mem_filter.mp hx).1).1

private theorem sampling_le_ratio_of_pos (sc : Schedule) (j : ℕ) (s : State) (w : Point)
    (hinc : 0 ≤ sc.increment j) (hcomp : 0 < compensator sc j s w) (hn : 0 < sc.side) :
    sampling sc j s w ≤ sc.increment j / ((sc.side : ℝ) * compensator sc j s w) := by
  unfold sampling
  split_ifs with hw
  · exact min_le_right _ _
  · exact div_nonneg hinc (mul_nonneg (Nat.cast_nonneg _) hcomp.le)

theorem singleHitDirectionCount_le_hitSum (D : Finset Point) (F : Finset Point)
    (v : Point) (s : State) :
    ((D.filter fun d => (lineSupport F v d ∩ s.raw).card = 1).card : ℝ) ≤
      ∑ d ∈ D, NibbleMedSupermartingale.hitInd (lineSupport F v d) s := by
  calc
    _ = ∑ d ∈ D.filter (fun d => (lineSupport F v d ∩ s.raw).card = 1), (1 : ℝ) := by simp
    _ ≤ _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun d _ => ?_
      unfold NibbleMedSupermartingale.hitInd
      by_cases h : (lineSupport F v d ∩ s.raw).card = 1
      · have hne : (lineSupport F v d ∩ s.raw).Nonempty := Finset.card_pos.mp (by omega)
        simp [h, hne]
      · simp only [ite_eq_right h]
        split <;> norm_num

private theorem sum_biUnion_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (B : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ I.biUnion B, f x) ≤ ∑ i ∈ I, ∑ x ∈ B i, f x := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    calc
      _ ≤ (∑ x ∈ B i ∪ I.biUnion B, f x) + ∑ x ∈ B i ∩ I.biUnion B, f x :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hf x)
      _ = (∑ x ∈ B i, f x) + ∑ x ∈ I.biUnion B, f x := Finset.sum_union_inter
      _ ≤ _ := add_le_add_right ih _

theorem medBlockers_sum_le_of_G3
    (plan : Plan) {q aStar : ℕ} (hn : 0 < plan.side)
    (hinc : ∀ j, 0 ≤ plan.increment j) (bits : ℕ → Point → Bool) {v : Point}
    (hv_not : ∀ j < q, v ∉ (run (schedule plan) bits j).raw)
    (k floor : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hk : ∀ j, 0 ≤ k j) (hkK : ∀ j < q, k j ≤ K)
    (hf : ∀ j, 0 ≤ floor j)
    (hcomp_pos : ∀ j < q, ∀ w ∈ candidates (schedule plan) j
      (run (schedule plan) bits j),
      0 < compensator (schedule plan) j
        (run (schedule plan) bits j) w)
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
  have hsc_inc : ∀ j, 0 ≤ sc.increment j := by
    intro j
    exact hinc j
  have hsc_short : ∀ j w, 0 ≤ sc.shortSurvival j w := by
    intro j w
    exact (shortWeight_pos plan j w).le
  have hgrid_eq : sc.grid = plan.grid := rfl
  have hinc_eq (j : ℕ) : sc.increment j = plan.increment j := rfl
  have hround : ∀ j ∈ Finset.range q,
      (∑ w ∈ medBlockers sc j (run sc bits j) aStar v, sampling sc j (run sc bits j) w) ≤
        ∑ d ∈ D,
          if (lineSupport plan.grid v d ∩ (run sc bits j).raw).card = 1 then
            K * lineLoadStep plan j v d + plan.increment j * floor j
          else 0 := by
    intro j hj
    have hjq : j < q := Finset.mem_range.mp hj
    let st := run sc bits j
    have hsub : medBlockers sc j st aStar v ⊆
        D.biUnion (fun d =>
          if (lineSupport plan.grid v d ∩ st.raw).card = 1 then
            lineSupport (candidates sc j st) v d
          else ∅) := by
      intro w hw
      rw [medBlockers, Finset.mem_filter] at hw
      rcases hw with ⟨hwL, hw_le⟩
      rw [longBlockers, Finset.mem_filter] at hwL
      rcases hwL with ⟨hwC, hwv, hw_gt, hw_wit⟩
      have hw_gt' : plan.cutoff < stepSize v w := hw_gt
      obtain ⟨d, hd_short, hd_size, hd_det⟩ := canonical_dir_of_grid_pair v w hwv hw_le
      have hd_mem : d ∈ D := Finset.mem_filter.mpr ⟨hd_short, by omega⟩
      have hd_ne : d ≠ (0, 0) := by
        intro h0
        have := (mem_shortDirections_iff.mp hd_short).2.1
        rw [h0] at this
        norm_num at this
      have hsub_grid : st.raw ⊆ plan.grid := hgrid_eq ▸ run_raw_subset_grid sc bits j
      have hwit_eq : witnesses st v w = lineSupport plan.grid v d ∩ st.raw :=
        witnesses_eq_lineSupport_raw hsub_grid hd_ne (hv_not j hjq) hwv hd_det
      have hcard1 : (lineSupport plan.grid v d ∩ st.raw).card = 1 := by
        rw [← hwit_eq]
        exact hw_wit
      have hw_supp : w ∈ lineSupport (candidates sc j st) v d :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwv, hwC⟩, hd_det⟩
      rw [Finset.mem_biUnion]
      refine ⟨d, hd_mem, ?_⟩
      simpa only [hcard1, ↓reduceIte] using hw_supp
    have hnn_w : ∀ w, 0 ≤ sampling sc j st w := fun w =>
      sampling_nonneg sc j st w (hsc_inc j) (hsc_short j w) (run_longSurvival_nonneg sc bits j w)
    have hsum1 :
        (∑ w ∈ medBlockers sc j st aStar v, sampling sc j st w) ≤
          ∑ d ∈ D, ∑ w ∈ (if (lineSupport plan.grid v d ∩ st.raw).card = 1 then
              lineSupport (candidates sc j st) v d else ∅), sampling sc j st w := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn_w _).trans ?_
      exact sum_biUnion_le D (fun d =>
        if (lineSupport plan.grid v d ∩ st.raw).card = 1 then
          lineSupport (candidates sc j st) v d else ∅) (sampling sc j st) hnn_w
    refine hsum1.trans (Finset.sum_le_sum fun d hd => ?_)
    by_cases hcard1 : (lineSupport plan.grid v d ∩ st.raw).card = 1
    · rw [ite_eq_left hcard1, ite_eq_left hcard1]
      have hle_hw : (∑ w ∈ lineSupport (candidates sc j st) v d, sampling sc j st w) ≤
          sc.increment j * NibbleGammaEventOne.hittingWeight sc j st (lineVertices plan.grid v d) := by
        let B := NibbleGammaEventOne.eligible sc j st (lineVertices plan.grid v d)
        have hsub_line : lineSupport (candidates sc j st) v d ⊆ B := by
          intro w hw
          have hwC := Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
          have hwG : w ∈ plan.grid := hgrid_eq ▸ ((mem_candidates_iff sc j st w).mp hwC).1
          exact Finset.mem_inter.mpr ⟨hwC, Finset.mem_filter.mpr ⟨hwG, (Finset.mem_filter.mp hw).2⟩⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_line fun w _ _ => hnn_w w).trans ?_
        change (∑ w ∈ B, sampling sc j st w) ≤
          sc.increment j * ∑ w ∈ B, 1 / ((sc.side : ℝ) * compensator sc j st w)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w hw => ?_
        have hwC : w ∈ candidates sc j st := (Finset.mem_inter.mp hw).1
        rw [mul_one_div]
        exact sampling_le_ratio_of_pos sc j st w (hsc_inc j) (hcomp_pos j hjq w hwC) hn
      have hvert_card : (lineVertices plan.grid v d ∩ st.raw).card ≤ 1 := by
        have heq_set : lineVertices plan.grid v d ∩ st.raw = lineSupport plan.grid v d ∩ st.raw := by
          ext z
          simp only [lineSupport, lineVertices, Finset.mem_inter, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hzG, hzdet⟩, hzraw⟩
            have hzv : z ≠ v := fun e => hv_not j hjq (e ▸ hzraw)
            exact ⟨⟨⟨hzv, hzG⟩, hzdet⟩, hzraw⟩
          · rintro ⟨⟨⟨_, hzG⟩, hzdet⟩, hzraw⟩
            exact ⟨⟨hzG, hzdet⟩, hzraw⟩
        rw [heq_set, hcard1]
      have hg3d := hG3 j hjq d hd hvert_card
      refine hle_hw.trans ?_
      have hmul := mul_le_mul_of_nonneg_left hg3d (hsc_inc j)
      refine hmul.trans ?_
      have hload_eq : sc.increment j *
          (k j * ((lineVertices (plan.grid ∩ plan.rectangle j) v d).card : ℝ) / plan.side + floor j) =
          k j * lineLoadStep plan j v d + plan.increment j * floor j := by
        rw [hinc_eq j]
        unfold lineLoadStep
        ring
      rw [hload_eq]
      have hkj := mul_le_mul_of_nonneg_right (hkK j hjq) (lineLoadStep_nonneg plan j v d
        (hinc j))
      linarith
    · rw [ite_eq_right hcard1, ite_eq_right hcard1]
      simp
  calc
    (∑ j ∈ Finset.range q, ∑ w ∈ medBlockers sc j (run sc bits j) aStar v,
        sampling sc j (run sc bits j) w)
        ≤ ∑ j ∈ Finset.range q, ∑ d ∈ D,
            if (lineSupport plan.grid v d ∩ (run sc bits j).raw).card = 1 then
              K * lineLoadStep plan j v d + plan.increment j * floor j
            else 0 := Finset.sum_le_sum hround
    _ = (∑ j ∈ Finset.range q, ∑ d ∈ D,
            if (lineSupport plan.grid v d ∩ (run sc bits j).raw).card = 1 then
              K * lineLoadStep plan j v d else 0) +
          ∑ j ∈ Finset.range q, ∑ d ∈ D,
            if (lineSupport plan.grid v d ∩ (run sc bits j).raw).card = 1 then
              plan.increment j * floor j else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
    _ = _ := by
      congr 1
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold singleHitLoad
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [run_rawBy sc bits (Finset.mem_range.mp hj).le]
        split_ifs <;> simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem long_survival_neg_log_le_of_med_long (sc : Schedule) (q aStar : ℕ)
    (bits : ℕ → Point → Bool) (v : Point) (pMax : ℝ)
    (hp0 : 0 ≤ pMax) (hpMax : pMax ≤ 1 / 2)
    (hinc : ∀ j < q, 0 ≤ sc.increment j) (hshort : ∀ j < q, ∀ w, 0 ≤ sc.shortSurvival j w)
    (hcap : ∀ j < q, ∀ w ∈ longBlockers sc j (run sc bits j) v,
      sampling sc j (run sc bits j) w ≤ pMax) :
    0 < (run sc bits q).longSurvival v ∧
      -Real.log ((run sc bits q).longSurvival v) ≤
        (1 + 2 * pMax) *
          ((∑ j ∈ Finset.range q, ∑ w ∈ medBlockers sc j (run sc bits j) aStar v,
              sampling sc j (run sc bits j) w) +
            ∑ j ∈ Finset.range q, ∑ w ∈ longLongBlockers sc j (run sc bits j) aStar v,
              sampling sc j (run sc bits j) w) := by
  have hpos : 0 < (run sc bits q).longSurvival v := by
    apply longSurvival_pos_on_uncapped_path
    intro j hj w hw
    exact (hcap j hj w hw).trans_lt (by linarith)
  have hexp := longSurvival_expanded sc bits q v
  have hprod_pos : ∀ j ∈ Finset.range q,
      0 < ∏ w ∈ longBlockers sc j (run sc bits j) v,
        (1 - sampling sc j (run sc bits j) w) := by
    intro j hj
    refine Finset.prod_pos fun w hw => sub_pos.mpr ?_
    exact (hcap j (Finset.mem_range.mp hj) w hw).trans_lt (by linarith)
  have hlog_eq : -Real.log ((run sc bits q).longSurvival v) =
      ∑ j ∈ Finset.range q,
        -Real.log (∏ w ∈ longBlockers sc j (run sc bits j) v,
          (1 - sampling sc j (run sc bits j) w)) := by
    rw [hexp, Real.log_prod (fun j hj => (hprod_pos j hj).ne'), Finset.sum_neg_distrib]
  have hstep : ∀ j ∈ Finset.range q,
      -Real.log (∏ w ∈ longBlockers sc j (run sc bits j) v,
        (1 - sampling sc j (run sc bits j) w)) ≤
      (1 + 2 * pMax) *
        ((∑ w ∈ medBlockers sc j (run sc bits j) aStar v, sampling sc j (run sc bits j) w) +
          ∑ w ∈ longLongBlockers sc j (run sc bits j) aStar v, sampling sc j (run sc bits j) w) := by
    intro j hj
    have hjq : j < q := Finset.mem_range.mp hj
    have hlog := neg_log_prod_one_sub_le (longBlockers sc j (run sc bits j) v)
      (fun w => sampling sc j (run sc bits j) w) pMax
      (fun w _ => sampling_nonneg sc j (run sc bits j) w (hinc j hjq) (hshort j hjq w)
        (run_longSurvival_nonneg sc bits j w))
      (fun w hw => hcap j hjq w hw) hpMax
    have hsplit : ∑ w ∈ longBlockers sc j (run sc bits j) v, sampling sc j (run sc bits j) w =
        (∑ w ∈ medBlockers sc j (run sc bits j) aStar v, sampling sc j (run sc bits j) w) +
          ∑ w ∈ longLongBlockers sc j (run sc bits j) aStar v, sampling sc j (run sc bits j) w := by
      unfold medBlockers longLongBlockers
      simpa only [not_le] using
        (Finset.sum_filter_add_sum_filter_not (longBlockers sc j (run sc bits j) v)
          (fun w => stepSize v w ≤ aStar) (fun w => sampling sc j (run sc bits j) w)).symm
    rwa [hsplit] at hlog
  refine ⟨hpos, ?_⟩
  rw [hlog_eq]
  refine (Finset.sum_le_sum hstep).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]

set_option maxHeartbeats 450000 in
theorem eventually_compensator_exponent_budget {C_floor c_short : ℝ}
    (hC_floor : 0 ≤ C_floor) (hc_short : 0 < c_short) (hc_short1 : c_short ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      let pMax : ℝ := (n : ℝ) ^ (-(11 * eta0 / 10))
      let K : ℝ := 1 + eta0 / 100
      let medPart : ℝ := K *
        (K * (K * ((249 / 250 : ℝ) * Real.log ((aStar0 n : ℝ) / (cutoff0 : ℝ)) + radonConstError) +
          C_floor) + eta0 / 25 * Real.log (n : ℝ))
      let longPart : ℝ := (249 / 250 : ℝ) * Real.log ((n : ℝ) / (aStar0 n : ℝ)) + radonConstError +
        eta0 / 100 * Real.log (n : ℝ)
      (1 + 2 * pMax) * (medPart + C_floor + longPart) + Real.log (1 / c_short) ≤
        ((249 : ℝ) / 250 + eta0 / 10) * Real.log (n : ℝ) := by
  have hpMax_lim : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ (-(11 * eta0 / 10))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_natCast_rpow_neg_atTop (show 0 < 11 * eta0 / 10 by unfold eta0; norm_num)).const_mul 2
  have hpMax_ev : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ (-(11 * eta0 / 10)) ≤ eta0 / 100 :=
    hpMax_lim.eventually (ge_mem_nhds (by unfold eta0; norm_num))
  have haStar_ev : ∀ᶠ n : ℕ in atTop,
      cutoff0 ≤ aStar0 n ∧ aStar0 n ≤ n ∧ (aStar0 n : ℝ) ≤ 2 * (n : ℝ) ^ (eta0 / 4) := by
    filter_upwards [eventually_cutoff0_le_aStar0, eventually_ge_atTop (1 : ℕ)] with n hcut hn1
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 4) :=
      Real.one_le_rpow hnR (by unfold eta0; norm_num)
    have hceil : (aStar0 n : ℝ) < (n : ℝ) ^ (eta0 / 4) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    exact ⟨hcut, aStar0_le_side hn1, by linarith⟩
  let C_const : ℝ := (1 + eta0 / 100) ^ 3 * ((249 / 250 : ℝ) * Real.log 2 + radonConstError) +
    (1 + eta0 / 100) ^ 2 * C_floor + C_floor + radonConstError + Real.log (1 / c_short)
  have hlog_2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hrad_nn : 0 ≤ radonConstError := by unfold radonConstError; positivity
  have hc_log_nn : 0 ≤ Real.log (1 / c_short) :=
    Real.log_nonneg ((one_le_div hc_short).mpr hc_short1)
  have hK1 : (1 : ℝ) ≤ 1 + eta0 / 100 := by norm_num [eta0]
  have hK0 : (0 : ℝ) ≤ 1 + eta0 / 100 := zero_le_one.trans hK1
  have hC_nn : 0 ≤ C_const := by
    dsimp only [C_const]
    positivity
  have hlog_ev : ∀ᶠ n : ℕ in atTop, ((1 + eta0 / 100) * C_const) / (eta0 / 50) ≤ Real.log (n : ℝ) := by
    have hlim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_atTop.mp hlim _
  filter_upwards [hpMax_ev, haStar_ev, hlog_ev, eventually_ge_atTop (2 : ℕ)] with n hpMax haStar hlog hn2
  rcases haStar with ⟨hcut, haStar_n, haStar_ub⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hcut_pos : (0 : ℝ) < cutoff0 := by norm_num [cutoff0]
  have hcut1 : (1 : ℝ) ≤ cutoff0 := by norm_num [cutoff0]
  have ha_pos : (0 : ℝ) < aStar0 n := by exact_mod_cast (lt_of_lt_of_le (by norm_num [cutoff0]) hcut)
  have hlog_cut_nn : 0 ≤ Real.log (cutoff0 : ℝ) := Real.log_nonneg hcut1
  have hlog_split1 : Real.log ((aStar0 n : ℝ) / (cutoff0 : ℝ)) =
      Real.log (aStar0 n : ℝ) - Real.log (cutoff0 : ℝ) :=
    Real.log_div ha_pos.ne' hcut_pos.ne'
  have hlog_split2 : Real.log ((n : ℝ) / (aStar0 n : ℝ)) =
      Real.log (n : ℝ) - Real.log (aStar0 n : ℝ) :=
    Real.log_div hn_pos.ne' ha_pos.ne'
  have hlog_aStar_ub : Real.log (aStar0 n : ℝ) ≤ Real.log 2 + (eta0 / 4) * Real.log (n : ℝ) := by
    have h1 : Real.log (aStar0 n : ℝ) ≤ Real.log (2 * (n : ℝ) ^ (eta0 / 4)) :=
      Real.log_le_log ha_pos haStar_ub
    have h2 : Real.log (2 * (n : ℝ) ^ (eta0 / 4)) = Real.log 2 + (eta0 / 4) * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne',
        Real.log_rpow hn_pos]
    exact h1.trans_eq h2
  have hsum_logs :
      (249 / 250 : ℝ) * Real.log ((aStar0 n : ℝ) / (cutoff0 : ℝ)) +
        (249 / 250 : ℝ) * Real.log ((n : ℝ) / (aStar0 n : ℝ)) ≤
      (249 / 250 : ℝ) * Real.log (n : ℝ) := by
    rw [hlog_split1, hlog_split2]
    linarith [hlog_cut_nn]
  have hmed_extra :
      ((1 + eta0 / 100) ^ 3 - 1) * ((249 / 250 : ℝ) * Real.log ((aStar0 n : ℝ) / (cutoff0 : ℝ))) ≤
      ((1 + eta0 / 100) ^ 3 - 1) * ((249 / 250 : ℝ) * (Real.log 2 + (eta0 / 4) * Real.log (n : ℝ))) := by
    have hcoeff : 0 ≤ (1 + eta0 / 100) ^ 3 - 1 := by norm_num [eta0]
    rw [hlog_split1]
    nlinarith [hlog_aStar_ub, hlog_cut_nn]
  have hpMax_nn : 0 ≤ 2 * (n : ℝ) ^ (-(11 * eta0 / 10)) := by positivity
  let rawSum : ℝ :=
    (1 + eta0 / 100) * ((1 + eta0 / 100) *
      ((1 + eta0 / 100) * ((249 / 250 : ℝ) * Real.log ((aStar0 n : ℝ) / (cutoff0 : ℝ)) + radonConstError) +
        C_floor) + eta0 / 25 * Real.log (n : ℝ)) + C_floor +
        ((249 / 250 : ℝ) * Real.log ((n : ℝ) / (aStar0 n : ℝ)) + radonConstError + eta0 / 100 * Real.log (n : ℝ))
  have hraw_nn : 0 ≤ rawSum := by
    have h1 : 0 ≤ Real.log ((aStar0 n : ℝ) / (cutoff0 : ℝ)) :=
      Real.log_nonneg ((one_le_div hcut_pos).mpr (by exact_mod_cast hcut))
    have h2 : 0 ≤ Real.log ((n : ℝ) / (aStar0 n : ℝ)) :=
      Real.log_nonneg ((one_le_div ha_pos).mpr (by exact_mod_cast haStar_n))
    dsimp only [rawSum]
    have he25 : 0 ≤ eta0 / 25 := by norm_num [eta0]
    have he100 : 0 ≤ eta0 / 100 := by norm_num [eta0]
    positivity
  let kMain : ℝ := (249 : ℝ) / 250 + (1 + eta0 / 100) * (eta0 / 25) + eta0 / 100 + ((1 + eta0 / 100) ^ 3 - 1) * (249 / 250) * (eta0 / 4)
  have hmain_raw : rawSum ≤ kMain * Real.log (n : ℝ) + (C_const - Real.log (1 / c_short)) := by
    have hrew : rawSum =
        ((249 / 250 : ℝ) * Real.log ((aStar0 n : ℝ) / (cutoff0 : ℝ)) +
          (249 / 250 : ℝ) * Real.log ((n : ℝ) / (aStar0 n : ℝ))) +
          ((1 + eta0 / 100) ^ 3 - 1) * ((249 / 250 : ℝ) * Real.log ((aStar0 n : ℝ) / (cutoff0 : ℝ))) +
          ((1 + eta0 / 100) * (eta0 / 25) + eta0 / 100) * Real.log (n : ℝ) +
          ((1 + eta0 / 100) ^ 3 * radonConstError + (1 + eta0 / 100) ^ 2 * C_floor + C_floor + radonConstError) := by
      dsimp only [rawSum]; ring
    rw [hrew]
    dsimp only [kMain, C_const]
    norm_num [eta0] at hmed_extra ⊢
    linarith only [hsum_logs, hmed_extra, hlog_2]
  have hraw_le_C : rawSum ≤ kMain * Real.log (n : ℝ) + C_const := by
    linarith only [hmain_raw, hc_log_nn]
  have hlog_ge : (1 + eta0 / 100) * C_const ≤ (eta0 / 50) * Real.log (n : ℝ) := by
    simpa only [mul_comm (Real.log (n : ℝ))] using
      (div_le_iff₀ (show (0 : ℝ) < eta0 / 50 by norm_num [eta0])).mp hlog
  have htot1 : (1 + 2 * (n : ℝ) ^ (-(11 * eta0 / 10))) * rawSum + Real.log (1 / c_short) ≤
      (1 + eta0 / 100) * (kMain * Real.log (n : ℝ) + C_const) + Real.log (1 / c_short) := by
    have hmul : (1 + 2 * (n : ℝ) ^ (-(11 * eta0 / 10))) * rawSum ≤
        (1 + eta0 / 100) * (kMain * Real.log (n : ℝ) + C_const) :=
       mul_le_mul (add_le_add_right hpMax 1) hraw_le_C hraw_nn hK0
    exact add_le_add_left hmul _
  have hc_le_small : Real.log (1 / c_short) ≤ C_const := by
    dsimp only [C_const]
    have he1 : 0 ≤ (1 + eta0 / 100) ^ 3 * ((249 / 250 : ℝ) * Real.log 2 + radonConstError) +
        (1 + eta0 / 100) ^ 2 * C_floor + C_floor + radonConstError := by
      positivity
    exact le_add_of_nonneg_left he1
  have hc_le_log : Real.log (1 / c_short) ≤ (eta0 / 50) * Real.log (n : ℝ) := by
    exact hc_le_small.trans ((le_mul_of_one_le_left hC_nn hK1).trans hlog_ge)
  have hk_bound : (1 + eta0 / 100) * kMain + eta0 / 50 + eta0 / 50 ≤ (249 : ℝ) / 250 + eta0 / 10 := by
    dsimp only [kMain]
    unfold eta0
    norm_num
  have hfinal_mul : (1 + eta0 / 100) * (kMain * Real.log (n : ℝ) + C_const) + Real.log (1 / c_short) ≤
      ((1 + eta0 / 100) * kMain + eta0 / 50 + eta0 / 50) * Real.log (n : ℝ) := by
    have he : ((1 + eta0 / 100) * kMain + eta0 / 50 + eta0 / 50) * Real.log (n : ℝ) =
        (1 + eta0 / 100) * (kMain * Real.log (n : ℝ)) +
          (eta0 / 50) * Real.log (n : ℝ) + (eta0 / 50) * Real.log (n : ℝ) := by ring
    rw [he, mul_add]
    exact add_le_add (add_le_add_right hlog_ge _) hc_le_log
  exact htot1.trans (hfinal_mul.trans (mul_le_mul_of_nonneg_right hk_bound hlog_nn))

theorem compensator_lower_of_med_and_long_bounds
    (sc : Schedule) {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (bits : ℕ → Point → Bool) {v : Point}
    {c_short MT LT : ℝ}
    (hinc : ∀ j < q, 0 ≤ sc.increment j) (hshort : ∀ j < q, ∀ w, 0 ≤ sc.shortSurvival j w)
    (hc_short : 0 < c_short) (hc_short_le : c_short ≤ sc.shortSurvival q v)
    (hcap : ∀ j < q, ∀ w ∈ longBlockers sc j
        (run sc bits j) v,
      sampling sc j
        (run sc bits j) w ≤ (n : ℝ) ^ (-(11 * eta0 / 10)))
    (hpMax_half : (n : ℝ) ^ (-(11 * eta0 / 10)) ≤ 1 / 2)
    (hmed : (∑ j ∈ Finset.range q,
        ∑ w ∈ medBlockers sc j
          (run sc bits j) (aStar0 n) v,
        sampling sc j
          (run sc bits j) w) ≤ MT)
    (hlong : (∑ j ∈ Finset.range q,
        ∑ w ∈ longLongBlockers sc j
          (run sc bits j) (aStar0 n) v,
        sampling sc j
          (run sc bits j) w) ≤ LT)
    (hbudget :
      (1 + 2 * (n : ℝ) ^ (-(11 * eta0 / 10))) * (MT + LT) +
        Real.log (1 / c_short) ≤ ((249 : ℝ) / 250 + eta0 / 10) * Real.log (n : ℝ)) :
    (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤
      compensator sc q
        (run sc bits q) v := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hp0 : 0 ≤ (n : ℝ) ^ (-(11 * eta0 / 10)) := Real.rpow_nonneg hn_pos.le _
  have hsc_short_q : 0 ≤ sc.shortSurvival q v := hc_short.le.trans hc_short_le
  have hlog := long_survival_neg_log_le_of_med_long sc q (aStar0 n) bits v
    ((n : ℝ) ^ (-(11 * eta0 / 10))) hp0 hpMax_half hinc hshort hcap
  have hneg_log_le :
      -Real.log ((run sc bits q).longSurvival v) ≤
        ((249 : ℝ) / 250 + eta0 / 10) * Real.log (n : ℝ) - Real.log (1 / c_short) := by
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hmed hlong)
      (by positivity : 0 ≤ 1 + 2 * (n : ℝ) ^ (-(11 * eta0 / 10)))
    have h := hlog.2.trans hsum
    linarith only [h, hbudget]
  have hexp_long : Real.exp (-(((249 : ℝ) / 250 + eta0 / 10) * Real.log (n : ℝ)) + Real.log (1 / c_short)) ≤
      (run sc bits q).longSurvival v := by
    have hlog_ge : -(((249 : ℝ) / 250 + eta0 / 10) * Real.log (n : ℝ)) + Real.log (1 / c_short) ≤
        Real.log ((run sc bits q).longSurvival v) := by linarith
    have h3 := Real.exp_le_exp.mpr hlog_ge
    rwa [Real.exp_log hlog.1] at h3
  have hexp_c : Real.exp (Real.log (1 / c_short)) = 1 / c_short := Real.exp_log (one_div_pos.mpr hc_short)
  have hcomp_eq : compensator sc q (run sc bits q) v = sc.shortSurvival q v * (run sc bits q).longSurvival v :=
    rfl
  have hrpow_eq : (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) =
      Real.exp (-(((249 : ℝ) / 250 + eta0 / 10) * Real.log (n : ℝ))) := by
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1
    ring
  rw [hcomp_eq, hrpow_eq]
  calc
    Real.exp (-(((249 : ℝ) / 250 + eta0 / 10) * Real.log (n : ℝ)))
        = c_short * (Real.exp (-(((249 : ℝ) / 250 + eta0 / 10) * Real.log (n : ℝ))) * (1 / c_short)) := by
          field_simp [hc_short.ne']
    _ = c_short * Real.exp (-(((249 : ℝ) / 250 + eta0 / 10) * Real.log (n : ℝ)) + Real.log (1 / c_short)) := by
          rw [Real.exp_add, hexp_c]
    _ ≤ sc.shortSurvival q v * (run sc bits q).longSurvival v :=
          mul_le_mul hc_short_le hexp_long (Real.exp_nonneg _) hsc_short_q

end CompensatorLowerAssembly

section LongExposureAndFreedman

theorem long_lines_log_budget_of_radon
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds)
    {n : ℕ} (hn : 1 ≤ n) (haStar : aStar0 n ≤ n)
    {q : ℕ} {s r : Fin (orderedPieces fullLeaves).length} (hsr : s ≤ r)
    (hq : q ≤ pieceEndRound n s) {v : Point} (hv : v ∈ RawNibbleTarget.grid n)
    (hvr : ((v.1 : ℝ) / n, (v.2 : ℝ) / n) ∈
      NibbleRectanglePlan.region (rectangle ((orderedPieces fullLeaves).get r)))
    (Zprod : ℕ → ℝ) (pMax err : ℝ)
    (hp0 : 0 ≤ pMax) (hpMax : pMax ≤ 1 / 2) (herr : 0 ≤ err)
    (hZ : ∀ j < q, -Real.log (Zprod j) ≤ (1 + 2 * pMax) *
      ((∑ d ∈ (shortDirections n).filter (fun d => aStar0 n < directionSize d),
          lineLoadStep (certifiedPlan cutoff0 eta0 n) j v d *
            ∑ i ∈ Finset.range j, lineLoadStep (certifiedPlan cutoff0 eta0 n) i v d) +
        (certifiedPlan cutoff0 eta0 n).increment j * err))
    (hmass : ∑ j ∈ Finset.range q, (certifiedPlan cutoff0 eta0 n).increment j ≤ B0) :
    ∑ j ∈ Finset.range q, -Real.log (Zprod j) ≤
      (1 + 2 * pMax) * ((249 / 250 : ℝ) * Real.log ((n : ℝ) / (aStar0 n : ℝ)) + radonConstError + B0 * err) := by
  let plan := certifiedPlan cutoff0 eta0 n
  let lines := (shortDirections n).filter (fun d => aStar0 n < directionSize d)
  have hacc := long_lines_neg_log_le lines q plan.increment (fun j d => lineLoadStep plan j v d)
    Zprod pMax err hp0 hpMax
    (fun j _ => certifiedPlan_increment_nonneg n j)
    (fun j _ d _ => lineLoadStep_nonneg plan j v d (certifiedPlan_increment_nonneg n j))
    herr hZ
  have hrad := certifiedPlan_long_square_load_le hBounds hn haStar hsr hq hv hvr
  have hsq_eq : (1 / 2 : ℝ) * ∑ d ∈ lines, (∑ j ∈ Finset.range q, lineLoadStep plan j v d) ^ 2 =
      (1 / 2 : ℝ) * ∑ d ∈ lines, load plan v d q ^ 2 := by
    simp only [lineLoadStep_sum]
  refine hacc.trans ?_
  rw [hsq_eq]
  refine mul_le_mul_of_nonneg_left (add_le_add hrad (mul_le_mul_of_nonneg_right hmass herr)) (by positivity)

theorem eventually_freedman_g4_tail_le (M V threshold' : ℕ → ℝ)
    (hcond : ∀ᶠ n : ℕ in atTop,
      4 * Real.log (n : ℝ) ^ 3 ≤ min (threshold' n ^ 2 / V n) (threshold' n / M n)) :
    ∀ᶠ n : ℕ in atTop,
      2 * Real.exp (-min (threshold' n ^ 2 / V n) (threshold' n / M n) / 4) ≤ 2 * (n : ℝ) ^ (-25 : ℝ) := by
  have h := eventually_freedman_log_cube_tail_le (κ := 1) (A := 25) one_pos (by norm_num) M V threshold'
  exact h (by simpa only [mul_one] using hcond)

end LongExposureAndFreedman

end NibbleCertifiedG4Closure

