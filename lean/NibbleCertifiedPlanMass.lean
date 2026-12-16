import NibbleCertifiedLineLoad
import StaticDensityGridMass
import NibbleConcreteG1G2G3G4Defs

/-! Deterministic mass of the exact subdivided schedule. Every grid vertex
receives exactly the original density of its 96×96 cell over all rounds. -/

open GridLineSupports RawNibbleProcess NibbleClockWeights
open NibblePlanSubdivision NibblePlanBounds NibbleRectanglePlan NibbleCertifiedLineLoad
open CertificateLeafCover CertificateLeafPartition CertificateRectangleSchedule CertificateScheduleSetup
open NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open StaticDensityGridMass
open scoped BigOperators Classical

namespace NibbleCertifiedPlanMass

attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix

private theorem sum_eq_of_unique {α : Type*} {l : List α} (hn : l.Nodup)
    {p : α} (hp : p ∈ l) (good : α → Prop) [DecidablePred good]
    (hgood : good p) (huniq : ∀ q ∈ l, good q → q = p) (f : α → ℝ) :
    (l.map (fun q => if good q then f q else 0)).sum = f p := by
  induction l with
  | nil => simp at hp
  | cons r tail ih =>
    rw [List.nodup_cons] at hn
    rcases List.mem_cons.mp hp with he | hm
    · subst r
      have hz : (tail.map (fun q => if good q then f q else 0)) = tail.map (fun _ => (0 : ℝ)) :=
        List.map_congr_left fun q hq => ite_eq_right (fun hq' =>
          hn.1 ((huniq q (List.mem_cons_of_mem _ hq) hq') ▸ hq))
      simp [hgood, hz]
    · have hno : ¬ good r := fun h => hn.1 ((huniq r List.mem_cons_self h).symm ▸ hm)
      simpa only [List.map_cons, List.sum_cons, ite_eq_right hno, zero_add] using
        ih hn.2 hm (fun q hq => huniq q (List.mem_cons_of_mem _ hq))

private theorem index_eq_of_cell {n k : ℕ} {x : ℤ} (hn : 0 < n) (hx : 0 ≤ x)
    (hl : (k : ℝ) / 96 ≤ (x : ℝ) / n)
    (hu : (x : ℝ) / n < ((k : ℝ) + 1) / 96) :
    axisIndex n x = k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcast : (x.toNat : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx
  rw [← hcast] at hl hu
  have h1 := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 96) hnR).mp hl
  have h2 := (div_lt_div_iff₀ hnR (by norm_num : (0 : ℝ) < 96)).mp hu
  have hlR : (k : ℝ) * n ≤ 96 * (x.toNat : ℝ) := by linarith only [h1]
  have huR : 96 * (x.toNat : ℝ) < ((k : ℝ) + 1) * n := by linarith only [h2]
  have hlN : k * n ≤ 96 * x.toNat := by exact_mod_cast hlR
  have huN : 96 * x.toNat < (k + 1) * n := by exact_mod_cast huR
  have hlo : k ≤ (96 * x.toNat) / n :=
    (Nat.le_div_iff_mul_le hn).mpr (by simpa only [Nat.mul_comm] using hlN)
  have hhi : (96 * x.toNat) / n < k + 1 :=
    (Nat.div_lt_iff_lt_mul hn).mpr (by simpa only [Nat.mul_comm] using huN)
  unfold axisIndex
  omega

private noncomputable def pointLoad (v : Point) (rect : Finset Point) (density : ℝ) : ℝ :=
  if v ∈ rect then density else 0

private noncomputable def stageAt (rs : List Stage) (t : ℕ) : Stage :=
  rs[t]?.getD ⟨∅, 0⟩

private theorem subdividedSchedule_load_sum_eq (stages₀ : List Stage) (cutoff : ℕ) (η : ℝ)
    (n : ℕ) (v : Point) :
    let sc := subdividedSchedule stages₀ cutoff η n
    let rs := subdividedStages stages₀ η n
    (∑ t ∈ Finset.range rs.length, pointLoad v (sc.rectangle t) (sc.increment t)) =
      ∑ t ∈ Finset.range rs.length, pointLoad v (stageAt rs t).rectangle (stageAt rs t).density := by
  intro sc rs
  refine Finset.sum_congr rfl fun t _ => ?_
  rfl

private theorem full_refined_point_load_eq (stages₀ : List Stage) (η : ℝ) (n : ℕ) (v : Point)
    (hn : 0 < n) (hnn : ∀ s ∈ stages₀, 0 ≤ s.density) :
    let rs := subdividedStages stages₀ η n
    (∑ t ∈ Finset.range rs.length, pointLoad v (stageAt rs t).rectangle (stageAt rs t).density) =
      (stages₀.map (fun s => pointLoad v s.rectangle s.density)).sum := by
  let rs := subdividedStages stages₀ η n
  let weight (rect : Finset Point) : ℝ := if v ∈ rect then 1 else 0
  have hscale : 0 < (n : ℝ) ^ (η / 5) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have he (s : Stage) : s.density * weight s.rectangle = pointLoad v s.rectangle s.density := by
    unfold weight pointLoad
    split <;> simp
  calc
    _ = ∑ t ∈ Finset.range rs.length, (stageAt rs t).density * weight (stageAt rs t).rectangle :=
      Finset.sum_congr rfl fun t _ => (he (stageAt rs t)).symm
    _ = (rs.map (fun s => s.density * weight s.rectangle)).sum :=
      sum_getD_eq_sum_map rs ⟨∅, 0⟩ (fun s => s.density * weight s.rectangle)
    _ = (stages₀.map (fun s => s.density * weight s.rectangle)).sum :=
      refinement_preserves_sum _ hscale stages₀ hnn weight
    _ = _ := by simp only [he]

private theorem refined_point_load_of_partition (leaves : List Leaf) (cutoff : ℕ) (η : ℝ)
    {n : ℕ} (hn : 0 < n) {v : Point} (hv : v ∈ RawNibbleTarget.grid n)
    (hnodup : (orderedPieces leaves).Nodup)
    (hpart : ∃! p, p ∈ orderedPieces leaves ∧ ((v.1 : ℝ) / n, (v.2 : ℝ) / n) ∈ region (rectangle p)) :
    let sc := subdividedSchedule ((stages leaves).map (latticeStage n)) cutoff η n
    let rs := subdividedStages ((stages leaves).map (latticeStage n)) η n
    (∑ t ∈ Finset.range rs.length, pointLoad v (sc.rectangle t) (sc.increment t)) =
      (StaticDensityCertificate.entry (axisIndex n v.1) (axisIndex n v.2) : ℝ) / 1000 := by
  let stages₀ := (stages leaves).map (latticeStage n)
  let rs := subdividedStages stages₀ η n
  dsimp only
  rw [subdividedSchedule_load_sum_eq stages₀ cutoff η n v]
  have hnn : ∀ s ∈ stages₀, 0 ≤ s.density :=
    latticeStages_density_nonneg _ n (stages_density_nonneg leaves)
  obtain ⟨hx0, _, hy0, _⟩ := (RawNibbleTarget.mem_grid_iff n v).mp hv
  obtain ⟨p, ⟨hm, hbox⟩, huniq⟩ := hpart
  have hpgrid := (mem_latticeStage n (rectangle p) v).mpr ⟨hv, hbox⟩
  have hcolrow : (p.col : ℝ) / 96 ≤ (v.1 : ℝ) / n ∧
      (v.1 : ℝ) / n < ((p.col : ℝ) + 1) / 96 ∧
      (p.row : ℝ) / 96 ≤ (v.2 : ℝ) / n ∧ (v.2 : ℝ) / n < ((p.row : ℝ) + 1) / 96 := by
    simp only [region, rectangle, Set.mem_prod, Set.mem_Ico, clippedLeft, clippedRight, Rat.cast_max,
      Rat.cast_min, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_ofNat, Rat.cast_one,
      max_le_iff, lt_min_iff] at hbox
    exact ⟨hbox.1.1.2, hbox.1.2.2, hbox.2.1.2, hbox.2.2.2⟩
  have hload := full_refined_point_load_eq stages₀ η n v hn hnn
  rw [hload]
  calc
    _ = (rectangle p).density := by
      simp only [stages₀, stages, List.map_map, Function.comp_def, pointLoad]
      exact sum_eq_of_unique hnodup hm (fun p => v ∈ (latticeStage n (rectangle p)).rectangle)
        hpgrid (fun q hq hg => huniq q ⟨hq, ((mem_latticeStage n (rectangle q) v).mp hg).2⟩) _
    _ = _ := by
      rw [index_eq_of_cell hn hx0 hcolrow.1 hcolrow.2.1, index_eq_of_cell hn hy0 hcolrow.2.2.1 hcolrow.2.2.2]
      unfold rectangle StaticDensityCertificate.density
      push_cast
      rfl

private theorem subdividedSchedule_rectangle_subset_of (leaves : List Leaf) (cutoff : ℕ) (η : ℝ)
    (n t : ℕ) :
    (subdividedSchedule ((stages leaves).map (latticeStage n)) cutoff η n).rectangle t ⊆
      RawNibbleTarget.grid n := by
  let rs := subdividedStages ((stages leaves).map (latticeStage n)) η n
  change (rs[t]?.getD ⟨∅, 0⟩).rectangle ⊆ RawNibbleTarget.grid n
  cases hget : rs[t]? with
  | none => simp
  | some r =>
    obtain ⟨s, hs, _, hrec, _⟩ := mem_rounds _ _ (List.mem_of_getElem? hget)
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs
    intro v hv
    have h : v ∈ (latticeStage n p).rectangle := by simpa only [Option.getD_some, hrec] using hv
    exact ((mem_latticeStage n p v).mp h).1

attribute [local irreducible] stages subdividedStages

theorem full_round_point_load_eq {n : ℕ} (hn : 0 < n) {v : Point} (hv : v ∈ RawNibbleTarget.grid n) :
    let sc := certifiedSchedule cutoff0 eta0 n
    (∑ t ∈ Finset.range (certifiedRounds eta0 n), pointLoad v (sc.rectangle t) (sc.increment t)) =
      (StaticDensityCertificate.entry (axisIndex n v.1) (axisIndex n v.2) : ℝ) / 1000 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hx0, hx1, hy0, hy1⟩ := (RawNibbleTarget.mem_grid_iff n v).mp hv
  have hpart : ∃! p, p ∈ orderedPieces fullLeaves ∧ ((v.1 : ℝ) / n, (v.2 : ℝ) / n) ∈ region (rectangle p) :=
    actual_piece_partition (x := (v.1 : ℝ) / n) (y := (v.2 : ℝ) / n)
      (div_nonneg (show (0 : ℝ) ≤ (v.1 : ℝ) by exact_mod_cast hx0) hnR.le)
      ((div_lt_one hnR).mpr (by exact_mod_cast hx1))
      (div_nonneg (show (0 : ℝ) ≤ (v.2 : ℝ) by exact_mod_cast hy0) hnR.le)
      ((div_lt_one hnR).mpr (by exact_mod_cast hy1))
  exact @refined_point_load_of_partition fullLeaves cutoff0 eta0 n hn v hv orderedPieces_full_nodup hpart

noncomputable def plannedDraws (n : ℕ) : ℝ :=
  let sc := certifiedSchedule cutoff0 eta0 n
  ∑ t ∈ Finset.range (certifiedRounds eta0 n), sc.increment t * (sc.rectangle t).card / n

theorem certified_rectangle_subset (n t : ℕ) :
    (certifiedSchedule cutoff0 eta0 n).rectangle t ⊆ RawNibbleTarget.grid n :=
  subdividedSchedule_rectangle_subset_of fullLeaves cutoff0 eta0 n t

theorem plannedDraws_eq_grid_sum {n : ℕ} (hn : 0 < n) :
    plannedDraws n =
      (∑ v ∈ RawNibbleTarget.grid n,
        (StaticDensityCertificate.entry (axisIndex n v.1) (axisIndex n v.2) : ℝ) / 1000) / n := by
  let sc := certifiedSchedule cutoff0 eta0 n
  unfold plannedDraws
  dsimp only
  rw [← Finset.sum_div]
  congr 1
  calc
    _ = ∑ t ∈ Finset.range (certifiedRounds eta0 n),
        ∑ v ∈ RawNibbleTarget.grid n, pointLoad v (sc.rectangle t) (sc.increment t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      change sc.increment t * (sc.rectangle t).card = _
      simp only [pointLoad, ← Finset.sum_filter]
      rw [show (RawNibbleTarget.grid n).filter (fun v => v ∈ sc.rectangle t) =
        sc.rectangle t by
          ext v
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun h => ⟨certified_rectangle_subset n t h, h⟩⟩]
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v hv => full_round_point_load_eq hn hv

theorem plannedDraws_lower {n : ℕ} (hn : 96 ≤ n) :
    (144193 / 96000 : ℝ) * ((n : ℝ) - 192) ≤ plannedDraws n := by
  rw [plannedDraws_eq_grid_sum (by omega : 0 < n)]
  exact normalized_grid_entry_mass_lower hn

end NibbleCertifiedPlanMass
