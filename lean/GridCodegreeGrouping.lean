import PrimitiveLineHitting

namespace GridCodegreeGrouping

open GridLineSupports PrimitiveLineDivisors PrimitiveLineHarmonic
open scoped BigOperators

def offAxis (grid : Finset Point) (x y : Point) : Finset Point :=
  grid.filter fun z => det x y z ≠ 0

/-- The side on which the primitive step from `x` is no larger than
the primitive step from `y`. Off-axis points have positive steps. -/
noncomputable def smallerStepSide (grid : Finset Point) (x y : Point) : Finset Point :=
  (offAxis grid x y).filter fun z => reciprocalStep y z ≤ reciprocalStep x z

private theorem det_flip_base (x y z : Point) : det y x z = -det x y z := by
  unfold det
  ring

theorem split_codegree_by_smaller_step (grid : Finset Point) (x y : Point) :
    (∑ z ∈ offAxis grid x y, reciprocalStep x z * reciprocalStep y z) ≤
      (∑ z ∈ smallerStepSide grid x y, reciprocalStep x z * reciprocalStep y z) +
      ∑ z ∈ smallerStepSide grid y x, reciprocalStep y z * reciprocalStep x z := by
  let remaining := (offAxis grid x y).filter fun z => ¬reciprocalStep y z ≤ reciprocalStep x z
  have hPartition :
      (∑ z ∈ smallerStepSide grid x y, reciprocalStep x z * reciprocalStep y z) +
        (∑ z ∈ remaining, reciprocalStep x z * reciprocalStep y z) =
        ∑ z ∈ offAxis grid x y, reciprocalStep x z * reciprocalStep y z :=
    Finset.sum_filter_add_sum_filter_not _ (fun z => reciprocalStep y z ≤ reciprocalStep x z)
      (fun z => reciprocalStep x z * reciprocalStep y z)
  have hSubset : remaining ⊆ smallerStepSide grid y x := by
    intro z hz
    obtain ⟨hOff, hOrder⟩ := Finset.mem_filter.mp hz
    obtain ⟨hGrid, hDet⟩ := Finset.mem_filter.mp hOff
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hGrid, ?_⟩, (lt_of_not_ge hOrder).le⟩
    rwa [det_flip_base, neg_ne_zero]
  rw [← hPartition]
  gcongr
  calc
    _ = ∑ z ∈ remaining, reciprocalStep y z * reciprocalStep x z := by
      apply Finset.sum_congr rfl
      exact fun z _ => mul_comm _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSubset (by
      intro z _ _
      unfold reciprocalStep distance
      have hx : 0 ≤ max |z.1 - x.1| |z.2 - x.2| :=
        (abs_nonneg _).trans (le_max_left _ _)
      have hy : 0 ≤ max |z.1 - y.1| |z.2 - y.2| :=
        (abs_nonneg _).trans (le_max_left _ _)
      positivity)

/-- Group the side of the codegree sum by a chosen signed primitive line
direction through the first point. Each fiber remains restricted to actual
off-axis points, so the base point is never counted in the grouping equality. -/
theorem group_codegree_by_direction (grid : Finset Point) (x y : Point)
    (direction : Point → Point)
    (hWeight : ∀ z ∈ smallerStepSide grid x y,
      reciprocalStep x z = 1 / (step (direction z) : ℝ)) :
    (∑ z ∈ smallerStepSide grid x y, reciprocalStep x z * reciprocalStep y z) =
      ∑ d ∈ (smallerStepSide grid x y).image direction,
        (1 / (step d : ℝ)) *
          ∑ z ∈ (smallerStepSide grid x y).filter (fun z => direction z = d),
            reciprocalStep y z := by
  let side := smallerStepSide grid x y
  have hMaps : ∀ z ∈ side, direction z ∈ side.image direction :=
    fun z hz => Finset.mem_image_of_mem _ hz
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hzSide, hd⟩ := Finset.mem_filter.mp hz
  rw [hWeight z hzSide, hd]

/-- Keeping the sign of the displacement makes the line parameter positive. -/
def normalizedDirection (x z : Point) : Point :=
  ((z.1 - x.1) / (displacementGCD x z : ℤ), (z.2 - x.2) / (displacementGCD x z : ℤ))

theorem normalized_direction_data {x z : Point} (hDifferent : x ≠ z) :
    let d := normalizedDirection x z
    Int.gcd d.1 d.2 = 1 ∧ 0 < step d ∧
      pointAt x d (displacementGCD x z : ℤ) = z ∧
      reciprocalStep x z = 1 / (step d : ℝ) := by
  let dx := z.1 - x.1
  let dy := z.2 - x.2
  let g := displacementGCD x z
  let d := normalizedDirection x z
  change Int.gcd d.1 d.2 = 1 ∧ 0 < step d ∧ pointAt x d (g : ℤ) = z ∧
    reciprocalStep x z = 1 / (step d : ℝ)
  have hg : 0 < g := by
    by_cases hx : dx = 0
    · have hy : dy ≠ 0 := by
        intro hy
        exact hDifferent (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
      exact Int.gcd_pos_of_ne_zero_right dx hy
    · exact Int.gcd_pos_of_ne_zero_left dy hx
  have hPrim : d.1.gcd d.2 = 1 := Int.gcd_ediv_gcd_ediv_gcd hg
  have hStep : 0 < step d := by
    rcases Int.ne_zero_of_gcd (show d.1.gcd d.2 ≠ 0 by simp [hPrim]) with h₁ | h₂
    · exact (abs_pos.mpr h₁).trans_le (le_max_left _ _)
    · exact (abs_pos.mpr h₂).trans_le (le_max_right _ _)
  have hZero : pointAt x d 0 = x := by ext <;> simp [pointAt]
  have hxDvd : (g : ℤ) ∣ dx := Int.gcd_dvd_left dx dy
  have hyDvd : (g : ℤ) ∣ dy := Int.gcd_dvd_right dx dy
  have hParam : pointAt x d (g : ℤ) = z := by
    apply Prod.ext
    · change x.1 + (g : ℤ) * (dx / (g : ℤ)) = z.1
      rw [mul_comm (g : ℤ), Int.ediv_mul_cancel hxDvd]
      simp [dx]
    · change x.2 + (g : ℤ) * (dy / (g : ℤ)) = z.2
      rw [mul_comm (g : ℤ), Int.ediv_mul_cancel hyDvd]
      simp [dy]
  have hD : distance x z = (g : ℤ) * step d := by
    rw [← hZero, ← hParam, distance_pointAt, sub_zero, abs_of_nonneg (Int.natCast_nonneg _)]
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have ha' : (0 : ℝ) < step d := by exact_mod_cast hStep
  refine ⟨hPrim, hStep, hParam, ?_⟩
  unfold reciprocalStep
  rw [hD, Int.cast_mul, Int.cast_natCast]
  change (g : ℝ) / ((g : ℝ) * (step d : ℝ)) = _
  field_simp [hg'.ne', ha'.ne']

theorem group_codegree_by_normalized_direction (grid : Finset Point) (x y : Point) :
    (∑ z ∈ smallerStepSide grid x y, reciprocalStep x z * reciprocalStep y z) =
      ∑ d ∈ (smallerStepSide grid x y).image (normalizedDirection x),
        (1 / (step d : ℝ)) *
          ∑ z ∈ (smallerStepSide grid x y).filter (fun z => normalizedDirection x z = d),
            reciprocalStep y z := by
  apply group_codegree_by_direction
  intro z hz
  have hDet := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
  have hDifferent : x ≠ z := by
    rintro rfl
    exact hDet (by simp [det])
  exact (normalized_direction_data hDifferent).2.2.2

/-- Each actual direction fiber is a parameter finset on the line through
the first point. Its weight relative to the second point obeys the large-step
part of the hitting-set lemma. -/
theorem normalized_direction_fiber_sum_le (grid : Finset Point) (x y d : Point) (n : ℕ)
    (hn : 1 ≤ n) (hGrid : ∀ z ∈ grid, PrimitiveLineHitting.inGrid n z)
    (hd : d ∈ (smallerStepSide grid x y).image (normalizedDirection x)) :
    (∑ z ∈ (smallerStepSide grid x y).filter (fun z => normalizedDirection x z = d),
       reciprocalStep y z) ≤
      ((detFromLine x d y).natAbs.divisors.card : ℝ) * ((5 + 4 * Real.log n) / (step d : ℝ)) := by
  let side := smallerStepSide grid x y
  let fiber := side.filter fun z => normalizedDirection x z = d
  let key (z : Point) : ℤ := displacementGCD x z
  let params := fiber.image key
  have hData {z : Point} (hz : z ∈ fiber) :
      Int.gcd d.1 d.2 = 1 ∧ 0 < step d ∧ pointAt x d (key z) = z ∧
        reciprocalStep x z = 1 / (step d : ℝ) := by
    obtain ⟨hSide, hDir⟩ := Finset.mem_filter.mp hz
    have hDet := (Finset.mem_filter.mp (Finset.mem_filter.mp hSide).1).2
    have hDifferent : x ≠ z := by
      rintro rfl
      exact hDet (by simp [det])
    simpa only [hDir, key] using normalized_direction_data hDifferent
  obtain ⟨z₀, hz₀Side, hz₀Dir⟩ := Finset.mem_image.mp hd
  have hz₀ : z₀ ∈ fiber := Finset.mem_filter.mpr ⟨hz₀Side, hz₀Dir⟩
  obtain ⟨hPrim, ha, hPoint₀, _⟩ := hData hz₀
  have hOff : detFromLine x d y ≠ 0 := by
    intro h
    have hDet := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₀Side).1).2
    apply hDet
    rw [← hPoint₀]
    have hEq : det x y (pointAt x d (key z₀)) = -(key z₀) * detFromLine x d y := by
      unfold det detFromLine pointAt
      dsimp
      ring
    rw [hEq, h, mul_zero]
  have hKey : Set.InjOn key fiber := by
    intro z hz z' hz' h
    rw [← (hData hz).2.2.1, ← (hData hz').2.2.1, h]
  have hParamsGrid : ∀ k ∈ params, PrimitiveLineHitting.inGrid n (pointAt x d k) := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    rw [(hData hz).2.2.1]
    exact hGrid z (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1
  have hParamsCap : ∀ k ∈ params, reciprocalStep y (pointAt x d k) ≤ 1 / (step d : ℝ) := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    rw [(hData hz).2.2.1, ← (hData hz).2.2.2]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
  have ha' : (0 : ℝ) < step d := by exact_mod_cast ha
  have hSum := divisor_weighted_sum_le x d y params n hn
    (grid_parameters_card_le x d params n ha hParamsGrid) hPrim hOff ha
    (C := 1 / (step d : ℝ)) (div_nonneg zero_le_one ha'.le) hParamsCap
  have hConst : 1 / (step d : ℝ) + 4 / (step d : ℝ) * (1 + Real.log n) =
      (5 + 4 * Real.log n) / (step d : ℝ) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hConst] at hSum
  calc
    _ = ∑ z ∈ fiber, reciprocalStep y (pointAt x d (key z)) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [(hData hz).2.2.1]
    _ = ∑ k ∈ params, reciprocalStep y (pointAt x d k) := by
      dsimp only [params]
      rw [Finset.sum_image (fun z hz z' hz' h => hKey hz hz' h)]
    _ ≤ _ := hSum

/-- A linear bound on the number of signed direction vectors per step shell
suffices: applying a bound proportional to `a⁻²` per line then leaves the
harmonic sum of `a⁻¹`. Exact counts by Euler's totient are unnecessary. -/
theorem shell_weight_le (a : ℕ) (directions : Finset Point) (C K : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hCard : (directions.card : ℝ) ≤ K * a)
    (hStep : ∀ d ∈ directions, step d = a) :
    (∑ d ∈ directions, C / (step d : ℝ)^2) ≤ K * C / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  calc
    _ = ∑ _ ∈ directions, C / (a : ℝ)^2 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [hStep d hd, Int.cast_natCast]
    _ = (directions.card : ℝ) * (C / (a : ℝ)^2) := by
      simp [nsmul_eq_mul]
    _ ≤ (K * a) * (C / (a : ℝ)^2) :=
      mul_le_mul_of_nonneg_right hCard (div_nonneg hC (sq_nonneg _))
    _ = _ := by field_simp

/-- The four sides of the coordinate square give a linear shell bound even
if primitive and sign restrictions are omitted. Counting corners twice is
harmless and keeps the four sides in two simple products. -/
theorem signed_direction_shell_card_le (a : ℕ) (directions : Finset Point)
    (ha : 0 < a) (hStep : ∀ d ∈ directions, step d = a) :
    directions.card ≤ 12 * a := by
  let width := Finset.Icc (-(a : ℤ)) (a : ℤ)
  let ends : Finset ℤ := {-(a : ℤ), (a : ℤ)}
  have hEnd (x : ℤ) (hx : |x| = (a : ℤ)) : x ∈ ends := by
    rcases le_total 0 x with hxPos | hxNeg
    · rw [abs_of_nonneg hxPos] at hx
      simp [ends, hx]
    · rw [abs_of_nonpos hxNeg] at hx
      have h : x = -(a : ℤ) := by omega
      simp [ends, h]
  have hSubset : directions ⊆ (ends ×ˢ width) ∪ (width ×ˢ ends) := by
    intro p hp
    have h := hStep p hp
    unfold step at h
    have hx : p.1 ∈ width :=
      Finset.mem_Icc.mpr (abs_le.mp ((le_max_left _ _).trans_eq h))
    have hy : p.2 ∈ width :=
      Finset.mem_Icc.mpr (abs_le.mp ((le_max_right _ _).trans_eq h))
    rcases le_total |p.1| |p.2| with hXY | hYX
    · rw [max_eq_right hXY] at h
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hx, hEnd p.2 h⟩)
    · rw [max_eq_left hYX] at h
      exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hEnd p.1 h, hy⟩)
  have hEnds : ends.card ≤ 2 := Finset.card_le_two
  have hWidth : width.card = 2 * a + 1 := by
    unfold width
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ ((ends ×ˢ width) ∪ (width ×ˢ ends)).card := Finset.card_le_card hSubset
    _ ≤ (ends ×ˢ width).card + (width ×ˢ ends).card := Finset.card_union_le _ _
    _ ≤ 2 * width.card + width.card * 2 := by
      simp only [Finset.card_product]
      exact add_le_add (Nat.mul_le_mul_right _ hEnds) (Nat.mul_le_mul_left _ hEnds)
    _ ≤ _ := by rw [hWidth]; omega

end GridCodegreeGrouping
