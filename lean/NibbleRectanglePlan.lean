import NibblePlanBounds

/-! The same finite rectangular partition supplies a grid-specific stage list
for every side length. The stage order and real densities are independent of the grid. -/

open GridLineSupports RawNibbleProcess NibblePlanSubdivision NibblePlanBounds
open Filter
open scoped Topology

namespace NibbleRectanglePlan

structure RectangleStage where
  left : ℚ
  right : ℚ
  bottom : ℚ
  top : ℚ
  density : ℝ

def region (r : RectangleStage) : Set (ℝ × ℝ) :=
  Set.Ico (r.left : ℝ) (r.right : ℝ) ×ˢ Set.Ico (r.bottom : ℝ) (r.top : ℝ)

noncomputable def latticeStage (n : ℕ) (r : RectangleStage) : Stage := by
  classical
  exact ⟨(RawNibbleTarget.grid n).filter (fun v => ((v.1 : ℝ) / n, (v.2 : ℝ) / n) ∈ region r),
    r.density⟩

theorem mem_latticeStage (n : ℕ) (r : RectangleStage) (v : Point) :
    v ∈ (latticeStage n r).rectangle ↔
      v ∈ RawNibbleTarget.grid n ∧ ((v.1 : ℝ) / n, (v.2 : ℝ) / n) ∈ region r := by
  classical
  simp [latticeStage]

theorem latticeStage_disjoint (n : ℕ) {r s : RectangleStage} (h : Disjoint (region r) (region s)) :
    Disjoint (latticeStage n r).rectangle (latticeStage n s).rectangle := by
  classical
  rw [Finset.disjoint_left]
  intro v hvr hvs
  exact Set.disjoint_left.mp h ((mem_latticeStage n r v).mp hvr).2
    ((mem_latticeStage n s v).mp hvs).2

noncomputable def rectangleSchedule (stages : List RectangleStage) (cutoff : ℕ)
    (η : ℝ) (n : ℕ) : Schedule :=
  subdividedSchedule (stages.map (latticeStage n)) cutoff η n

theorem latticeStages_density_nonneg (stages : List RectangleStage) (n : ℕ)
    (h : ∀ r ∈ stages, 0 ≤ r.density) :
    ∀ s ∈ stages.map (latticeStage n), 0 ≤ s.density := by
  intro s hs
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  exact h r hr

theorem rectangleSchedule_setup (stages : List RectangleStage) (cutoff : ℕ) (η : ℝ)
    (h : ∀ r ∈ stages, 0 ≤ r.density) :
    ∀ᶠ n in atTop,
      (rectangleSchedule stages cutoff η n).side = n ∧
      (rectangleSchedule stages cutoff η n).grid = RawNibbleTarget.grid n ∧
      (∀ t, 0 ≤ (rectangleSchedule stages cutoff η n).increment t) ∧
      (∀ t v, 0 ≤ (rectangleSchedule stages cutoff η n).shortSurvival t v) := by
  refine Eventually.of_forall fun n => ⟨rfl, rfl, ?_, ?_⟩
  · exact subdividedSchedule_increment_nonneg _ cutoff η (latticeStages_density_nonneg stages n h) n
  · exact subdividedSchedule_shortSurvival_nonneg _ cutoff η n

theorem rectangleSchedule_increment_le (stages : List RectangleStage) (cutoff : ℕ)
    (η : ℝ) (n t : ℕ) (hn : 0 < n) :
    (rectangleSchedule stages cutoff η n).increment t ≤ (n : ℝ) ^ (-η / 5) :=
  subdividedSchedule_increment_le _ cutoff η n t hn

theorem rectangleSchedule_eventually_increment_lower (stages : List RectangleStage)
    (cutoff : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ t < (subdividedStages (stages.map (latticeStage n)) η n).length,
      1 / (2 * (n : ℝ) ^ (η / 5)) ≤ (rectangleSchedule stages cutoff η n).increment t := by
  have hprod := eventually_all_stage_products (stages.map (latticeStage 0))
    (show 0 < η / 5 by positivity)
  filter_upwards [hprod, eventually_gt_atTop (0 : ℕ)] with n hnprod hn t ht
  let rs := subdividedStages (stages.map (latticeStage n)) η n
  change t < rs.length at ht
  have hscale : 0 < (n : ℝ) ^ (η / 5) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  obtain ⟨s, hs, hpieces, _, hd⟩ :=
    mem_rounds ((n : ℝ) ^ (η / 5)) (stages.map (latticeStage n)) (List.getElem_mem ht)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  have hpos : 0 < r.density := by
    by_contra! hnonpos
    have hz : pieces ((n : ℝ) ^ (η / 5)) r.density = 0 :=
      Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hnonpos hscale.le)
    exact hpieces.ne' hz
  have hdprod : 1 ≤ r.density * (n : ℝ) ^ (η / 5) :=
    hnprod (latticeStage 0 r) (List.mem_map.mpr ⟨r, hr, rfl⟩) hpos
  change _ ≤ (rs[t]?.getD ⟨∅, 0⟩).density
  rw [List.getElem?_eq_getElem ht]
  change _ ≤ rs[t].density
  rw [hd]
  exact (density_bounds hscale hdprod).1

theorem rectangleSchedule_round_count_le (stages : List RectangleStage) (η : ℝ) (n : ℕ)
    (h : ∀ r ∈ stages, 0 ≤ r.density) :
    ((subdividedStages (stages.map (latticeStage n)) η n).length : ℝ) ≤
      (n : ℝ) ^ (η / 5) * (stages.map RectangleStage.density).sum + stages.length := by
  simpa [List.map_map, Function.comp_def, latticeStage] using
    subdividedSchedule_round_count_le (stages.map (latticeStage n)) (η := η) n
      (latticeStages_density_nonneg stages n h)

end NibbleRectanglePlan
