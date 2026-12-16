import NibbleG4PredictableStep

/-! Geometry of coordinates read by both one-vertex factors in Proposition 4.4. -/

open GridLineSupports RawNibbleProcess NibbleClockWeights NibbleDirectionIndependence
open NibbleG4RoundDrift NibbleG4PredictableStep NibbleGammaEventOne NibbleGammaSystem
open NibbleGammaPairBounds SubPoissonDominance
open scoped BigOperators

namespace NibbleG4OverlapDrift

theorem proxySupport_mem_candidates (plan : Plan) (t : ℕ) (st : State) (x : Point)
    (z : (schedule plan).grid) (hz : z ∈ proxySupport plan t st x) :
    z.val ∈ candidates (schedule plan) t st := by
  classical
  rcases Finset.mem_union.mp hz with hL | hS
  · exact (Finset.mem_filter.mp ((mem_liftGrid _ _ _).mp hL)).1
  · obtain ⟨d, _, hzD⟩ := Finset.mem_biUnion.mp hS
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hzD).2).1).2

private theorem sampling_sum_liftGrid (sc : Schedule) (t : ℕ) (st : State) (S : Finset Point)
    (hS : S ⊆ sc.grid) :
    (∑ z ∈ liftGrid sc.grid S, sampling sc t st z.val) = ∑ z ∈ S, sampling sc t st z := by
  refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
  · intro z hz
    exact (mem_liftGrid _ _ _).mp hz
  · intro a _ b _ h
    exact Subtype.ext h
  · intro z hz
    exact ⟨⟨z, hS hz⟩, (mem_liftGrid _ _ _).mpr hz, rfl⟩
  · intro z _
    rfl

noncomputable def offLineOverlap (plan : Plan) (t : ℕ) (st : State) (x y : Point) : Finset (schedule plan).grid :=
  (proxySupport plan t st x ∩ proxySupport plan t st y).filter (fun z => det x y z.val ≠ 0)

/-- The raw-witness set whose cardinality is the pairwise overlap cap of G1. -/
noncomputable def rawOverlap (sc : Schedule) (st : State) (x y : Point) : Finset sc.grid := by
  classical
  exact Finset.univ.filter fun z => det x y z.val ≠ 0 ∧
    ∃ a ∈ witnesses st x z.val, ∃ b ∈ witnesses st y z.val, a ≠ b

/-- Away from the endpoint line, any shared long blocker has two distinct
old witnesses. Hence the G1 overlap count bounds this part of the support. -/
theorem offLine_longBlockers_subset_rawOverlap (sc : Schedule) (t : ℕ) (st : State) (x y : Point) :
    ((liftGrid sc.grid (longBlockers sc t st x) ∩ liftGrid sc.grid (longBlockers sc t st y)).filter
      (fun z => det x y z.val ≠ 0)) ⊆ rawOverlap sc st x y := by
  classical
  intro z hz
  obtain ⟨hzS, hOutside⟩ := Finset.mem_filter.mp hz
  obtain ⟨hzx, hzy⟩ := Finset.mem_inter.mp hzS
  obtain ⟨hC, _, _, hwitX⟩ := Finset.mem_filter.mp ((mem_liftGrid _ _ _).mp hzx)
  have hwitY := (Finset.mem_filter.mp ((mem_liftGrid _ _ _).mp hzy)).2.2.2
  obtain ⟨a, ha⟩ : (witnesses st x z.val).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb⟩ : (witnesses st y z.val).Nonempty := Finset.card_pos.mp (by omega)
  have hab : a ≠ b := by
    intro heq
    subst b
    have hA := (Finset.mem_filter.mp ha).2.2
    have hB := (Finset.mem_filter.mp hb).2.2
    have h₁ : det z.val x a = 0 := by unfold det at hA ⊢; linear_combination -hA
    have h₂ : det z.val y a = 0 := by unfold det at hB ⊢; linear_combination -hB
    have hne : det z.val x y ≠ 0 := by
      intro h
      apply hOutside
      unfold det at h ⊢
      linear_combination h
    have haz := eq_center_of_det_eq_zero hne h₁ h₂
    have hzRaw : z.val ∈ st.raw := haz ▸ (Finset.mem_filter.mp ha).1
    exact ((mem_candidates_iff sc t st z.val).mp hC).2.2.1 hzRaw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOutside, a, ha, b, hb, hab⟩

/-- The common line is charged at its total inverse-weight mass. This
preserves G2's sampling-mean bound even if its number of candidates is large. -/
theorem proxyOverlapMass_le (plan : Plan) (t : ℕ) (st : State) (x y : Point)
    {pmax Q : ℝ} {m : ℕ} (hpmax : 0 ≤ pmax)
    (hinc : 0 ≤ plan.increment t) (hlong : ∀ z, 0 ≤ st.longSurvival z)
    (hCap : ∀ z : (schedule plan).grid, roundProbs (schedule plan) t st z ≤ pmax)
    (hLine : hittingWeight (schedule plan) t st
      ((schedule plan).grid.filter fun z => det x y z = 0) ≤ Q)
    (hOff : (offLineOverlap plan t st x y).card ≤ m) :
    proxyOverlapMass plan t st x y ≤ plan.increment t * Q + (m : ℝ) * pmax := by
  classical
  let sc := schedule plan
  let L := sc.grid.filter fun z => det x y z = 0
  let S := proxySupport plan t st x ∩ proxySupport plan t st y
  let E := eligible sc t st L
  let p := roundProbs sc t st
  have hE : E ⊆ sc.grid := fun z hz => ((mem_candidates_iff sc t st z).mp (Finset.mem_inter.mp hz).1).1
  have hsub : S.filter (fun z => det x y z.val = 0) ⊆ liftGrid sc.grid E := by
    intro z hz
    obtain ⟨hzS, hzdet⟩ := Finset.mem_filter.mp hz
    exact (mem_liftGrid _ _ _).mpr (Finset.mem_inter.mpr
      ⟨proxySupport_mem_candidates plan t st x z (Finset.mem_inter.mp hzS).1,
      Finset.mem_filter.mpr ⟨z.property, hzdet⟩⟩)
  have hsumE : (∑ z ∈ liftGrid sc.grid E, p z) ≤ plan.increment t * Q := by
    change (∑ z ∈ liftGrid sc.grid E, sampling sc t st z.val) ≤ _
    rw [sampling_sum_liftGrid sc t st E hE]
    calc
      _ ≤ plan.increment t * hittingWeight sc t st L := by
        unfold hittingWeight
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun z _ =>
          sampling_le_increment_mul_inverse sc t st z hinc (shortWeight_pos plan t z).le (hlong z)
      _ ≤ _ := mul_le_mul_of_nonneg_left hLine hinc
  have hsumS : (∑ z ∈ S.filter (fun z => det x y z.val = 0), p z) ≤ plan.increment t * Q := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ =>
      roundProbs_nonneg sc t st hinc (fun w => (shortWeight_pos plan t w).le) hlong z)).trans hsumE
  have hsumOff : (∑ z ∈ offLineOverlap plan t st x y, p z) ≤ (m : ℝ) * pmax := by
    calc
      _ ≤ ∑ _z ∈ offLineOverlap plan t st x y, pmax := Finset.sum_le_sum fun z _ => hCap z
      _ = ((offLineOverlap plan t st x y).card : ℝ) * pmax := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hOff) hpmax
  change (∑ z ∈ S, p z) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z => det x y z.val = 0) p]
  exact add_le_add hsumS hsumOff

theorem pairDriftCost_le_of_geometric_caps (plan : Plan) (t : ℕ) (st : State) (x y : Point)
    {B E₁ E₂ E pmax Q T : ℝ} {m : ℕ}
    (hB : 0 ≤ B) (hpmax : 0 ≤ pmax) (hinc : 0 ≤ plan.increment t)
    (hlong : ∀ z, 0 ≤ st.longSurvival z)
    (hp : ∀ z : (schedule plan).grid, sampling (schedule plan) t st z.val ≤ pmax)
    (hQx : offDiagPairMass (schedule plan) t st x (plan.rectangle t) ≤ Q)
    (hQy : offDiagPairMass (schedule plan) t st y (plan.rectangle t) ≤ Q)
    (hT : hittingWeight (schedule plan) t st
      ((schedule plan).grid.filter fun z => det x y z = 0) ≤ T)
    (hm : (offLineOverlap plan t st x y).card ≤ m)
    (hE₁ : E₁ ≤ E) (hE₂ : E₂ ≤ E) :
    pairDriftCost plan t st x y B E₁ E₂ ≤
      B ^ 2 * (2 * (pmax + plan.increment t ^ 2 * Q) +
        2 * (plan.increment t * T + (m : ℝ) * pmax)) + 2 * B * E := by
  have hOx := (exceptionalDrawMean_le plan t st x hpmax hp hinc hlong).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hQx (sq_nonneg _)))
  have hOy := (exceptionalDrawMean_le plan t st y hpmax hp hinc hlong).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hQy (sq_nonneg _)))
  have hOverlap := proxyOverlapMass_le plan t st x y hpmax hinc hlong hp hT hm
  unfold pairDriftCost
  calc
    _ ≤ B ^ 2 * ((pmax + plan.increment t ^ 2 * Q) + (pmax + plan.increment t ^ 2 * Q) +
      2 * (plan.increment t * T + (m : ℝ) * pmax)) + B * E + B * E := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hOx hOy) (mul_le_mul_of_nonneg_left hOverlap (by norm_num)))
          (sq_nonneg _)) (mul_le_mul_of_nonneg_left hE₂ hB)) (mul_le_mul_of_nonneg_left hE₁ hB)
    _ = _ := by ring

end NibbleG4OverlapDrift
