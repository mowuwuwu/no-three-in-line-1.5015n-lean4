import CertificateBoundedAlpha
import CertificateHybridVerifier
import CertificateRectangleSchedule

/-! The wavefront certificate bounds every earlier rectangle prefix at
every point of a future parent leaf. Monotonicity is on bounded measurable
densities, including nonsymmetric intermediate prefixes. -/

open Set MeasureTheory
open CertificateWavefront CertificateGridMask CertificateChordTube CertificateSlopeQuadrature
open CertificateActualChord CertificateHybridVerifier CertificateRectangleSchedule CertificateBoundedAlpha
open CertificateLeafPartition CertificateLeafCover

namespace CertificatePrefixAlpha

attribute [local irreducible] orderedPieces tableEntry

noncomputable def prefixRegion (leaves : List Leaf) (s : Fin (orderedPieces leaves).length) : Set (ℝ × ℝ) :=
  WavefrontSchedule.through (fun i => NibbleRectanglePlan.region (rectangle ((orderedPieces leaves).get i))) s

theorem prefixRegion_measurable (leaves : List Leaf) (s : Fin (orderedPieces leaves).length) :
    MeasurableSet (prefixRegion leaves s) := by
  let cells (i : Fin (orderedPieces leaves).length) :=
    NibbleRectanglePlan.region (rectangle ((orderedPieces leaves).get i))
  have he : prefixRegion leaves s = ⋃ i, ⋃ (_ : i ≤ s), cells i := by
    ext z
    simp only [prefixRegion, WavefrontSchedule.through, Set.mem_ofPred_eq, Set.mem_iUnion, cells]
    exact ⟨fun ⟨i, hi, hz⟩ => ⟨i, hi, hz⟩, fun ⟨i, hi, hz⟩ => ⟨i, hi, hz⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun (_ : i ≤ s) =>
    measurableSet_Ico.prod measurableSet_Ico

noncomputable def prefixDensity (leaves : List Leaf) (s : Fin (orderedPieces leaves).length)
    (z : ℝ × ℝ) : ℝ :=
  ((fun p : ℝ × ℝ => (p.1 / 96, p.2 / 96)) ⁻¹' prefixRegion leaves s).indicator gridDensity z

theorem prefixDensity_measurable (leaves : List Leaf) (s : Fin (orderedPieces leaves).length) :
    Measurable (prefixDensity leaves s) := by
  have h : Measurable (fun p : ℝ × ℝ => (p.1 / 96, p.2 / 96)) := by fun_prop
  exact gridDensity_measurable.indicator (h (prefixRegion_measurable leaves s))

theorem prefixDensity_bounds (leaves : List Leaf) (s : Fin (orderedPieces leaves).length) (z : ℝ × ℝ) :
    0 ≤ prefixDensity leaves s z ∧ prefixDensity leaves s z ≤ 2918 := by
  classical
  unfold prefixDensity
  rw [Set.indicator_apply]
  split
  · exact gridDensity_bounds z
  · norm_num

theorem prefixDensity_le_future_wavefront (leaves : List Leaf)
    (hvalid : ∀ l ∈ leaves, l.Valid l.depth) {s r : Fin (orderedPieces leaves).length} (hsr : s ≤ r) :
    prefixDensity leaves s ≤ waveDensity (arrivalUpper ((orderedPieces leaves).get r) : ℝ) := by
  classical
  intro z
  unfold prefixDensity
  rw [Set.indicator_apply]
  split
  · rename_i hz
    change ∃ i ≤ s, (z.1 / 96, z.2 / 96) ∈
      NibbleRectanglePlan.region (rectangle ((orderedPieces leaves).get i)) at hz
    obtain ⟨i, his, hi⟩ := hz
    have hmem : ((orderedPieces leaves).get i).leaf ∈ leaves :=
      (mem_orderedPieces.mp (List.get_mem _ _)).1
    have ha := piece_arrival_le (hvalid _ hmem) hi
    have hb : (arrivalUpper ((orderedPieces leaves).get i) : ℝ) ≤
        (arrivalUpper ((orderedPieces leaves).get r) : ℝ) :=
      Rat.cast_le.mpr (orderedBound_mono leaves (his.trans hsr))
    rw [waveDensity_of_arrival_le (ha.trans hb)]
  · exact waveDensity_nonneg _ _

theorem prefix_alpha_le_future_wavefront (leaves : List Leaf)
    (hvalid : ∀ l ∈ leaves, l.Valid l.depth) {s r : Fin (orderedPieces leaves).length}
    (hsr : s ≤ r) (x y : ℝ) :
    chartAlpha (prefixDensity leaves s) (96 * x) (96 * y) ≤
      alpha (chord (arrivalUpper ((orderedPieces leaves).get r)) (96 * x) (96 * y))
        (chord (arrivalUpper ((orderedPieces leaves).get r)) (96 * y) (96 * x)) := by
  let p := (orderedPieces leaves).get r
  have hmono := chartAlpha_mono (prefixDensity_measurable leaves s) (measurable_waveDensity (arrivalUpper p))
    (prefixDensity_bounds leaves s) (fun z => ⟨waveDensity_nonneg _ z, waveDensity_le _ z⟩)
    (prefixDensity_le_future_wavefront leaves hvalid hsr) (96 * x) (96 * y)
  rw [chartAlpha_waveDensity] at hmono
  exact hmono

private theorem waveQ_neg (a b : ℚ) : waveQ a (-b) = waveQ a b := by
  unfold waveQ
  apply Finset.sum_congr rfl
  intro i _
  have he : Even (q i) := by fin_cases i <;> decide
  rw [he.neg_pow]

private theorem DSQ_neg (a b : ℚ) : DSQ a (-b) = DSQ a b := by
  unfold DSQ
  apply Finset.sum_congr rfl
  intro i _
  have he : Even (q i) := by fin_cases i <;> decide
  rw [he.neg_pow]

private theorem DDQ_neg (a b : ℚ) : DDQ a (-b) = -DDQ a b := by
  unfold DDQ
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : q i = 0
  · simp [hz]
  · have hodd : q i ≠ 0 → Odd (q i - 1) := by fin_cases i <;> decide
    rw [(hodd hz).neg_pow]
    ring

theorem swapped_box_upper (x y h k : ℚ) :
    (RationalBox.mk y x k h).upper = (RationalBox.mk x y h k).upper := by
  unfold RationalBox.upper RationalBox.arrivalCenter RationalBox.radius
  dsimp only
  rw [add_comm y x, show y - x = -(x - y) by ring, waveQ_neg, DSQ_neg, DDQ_neg]
  rw [sub_neg_eq_add, ← sub_eq_add_neg, max_comm k h]
  ring

def leafBox (leaf : Leaf) : RationalBox :=
  gridBox (2 ^ leaf.depth) (leaf.x : ℤ) (leaf.y : ℤ)

theorem reflected_leaf_upper (leaf : Leaf) : (leafBox leaf.reflect).upper = (leafBox leaf).upper := by
  exact swapped_box_upper _ _ _ _

/-- Geometric certificate for a parent leaf at the time used by the schedule. -/
def LeafWavefrontBound (leaf : Leaf) : Prop :=
  ∀ x y : ℝ, leaf.Covers x y →
    alpha (chord (leafBox leaf).upper (96 * x) (96 * y))
      (chord (leafBox leaf).upper (96 * y) (96 * x)) ≤ 249 / 250

theorem leafWavefrontBound_of_score {leaf : Leaf} (hvalid : leaf.Valid leaf.depth)
    {K : ℕ} (hK : 0 < K) (hscore : leafScore (leafBox leaf) K ≤ 249 / 250) :
    LeafWavefrontBound leaf := by
  intro x y hxy
  exact alpha_le_of_leafScore hK (dyadic_leaf_box_covers hvalid hxy) rfl hscore

theorem reflected_wavefront_bound (source : List Leaf)
    (hbound : ∀ l ∈ source, LeafWavefrontBound l)
    {leaf : Leaf} (hm : leaf ∈ reflectedLeaves source) {x y : ℝ} (hxy : leaf.Covers x y) :
    alpha (chord (leafBox leaf).upper (96 * x) (96 * y))
      (chord (leafBox leaf).upper (96 * y) (96 * x)) ≤ 249 / 250 := by
  unfold reflectedLeaves at hm
  rcases List.mem_append.mp hm with horigmem | hrefl
  · exact hbound leaf horigmem x y hxy
  · obtain ⟨l, hl, he⟩ := List.mem_map.mp hrefl
    have hmem := (List.mem_filter.mp hl).1
    have hc : l.Covers y x := by
      rw [← he] at hxy
      exact ⟨hxy.2.2.1, hxy.2.2.2, hxy.1, hxy.2.1⟩
    rw [← he, reflected_leaf_upper]
    simpa only [alpha, add_comm] using hbound l hmem y x hc

theorem future_prefix_alpha_of_leaf_bounds (source : List Leaf)
    (hvalid : ∀ l ∈ reflectedLeaves source, l.Valid l.depth)
    (hbound : ∀ l ∈ source, LeafWavefrontBound l)
    {s r : Fin (orderedPieces (reflectedLeaves source)).length} (hsr : s ≤ r) {x y : ℝ}
    (hxy : ((orderedPieces (reflectedLeaves source)).get r).leaf.Covers x y) :
    chartAlpha (prefixDensity (reflectedLeaves source) s) (96 * x) (96 * y) ≤ 249 / 250 := by
  have hm : ((orderedPieces (reflectedLeaves source)).get r).leaf ∈ reflectedLeaves source :=
    (mem_orderedPieces.mp (List.get_mem _ r)).1
  exact (prefix_alpha_le_future_wavefront _ hvalid hsr x y).trans
    (reflected_wavefront_bound source hbound hm hxy)

end CertificatePrefixAlpha


