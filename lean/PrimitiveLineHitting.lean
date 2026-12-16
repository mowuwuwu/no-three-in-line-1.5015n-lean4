import PrimitiveLineHarmonic

namespace PrimitiveLineHitting

open GridLineSupports PrimitiveLineDivisors PrimitiveLineHarmonic
open scoped BigOperators

def inGrid (n : ℕ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 < (n : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (n : ℤ)

theorem grid_distance_lt {n : ℕ} {p q : Point} (hp : inGrid n p) (hq : inGrid n q) :
    distance p q < (n : ℤ) := by
  unfold distance
  exact max_lt (abs_lt.mpr ⟨by linarith [hp.2.1, hq.1], by linarith [hq.2.1, hp.1]⟩)
    (abs_lt.mpr ⟨by linarith [hp.2.2.2, hq.2.2.1], by linarith [hq.2.2.2, hp.2.2.1]⟩)

theorem determinant_natAbs_le (base direction w : Point) (n : ℕ)
    (hBase : inGrid n base) (hW : inGrid n w) (hStep : step direction ≤ n) :
    (detFromLine base direction w).natAbs ≤ 2 * n * n := by
  have hDistance := (grid_distance_lt hBase hW).le
  have hx : |w.1 - base.1| ≤ (n : ℤ) := (le_max_left _ _).trans hDistance
  have hy : |w.2 - base.2| ≤ (n : ℤ) := (le_max_right _ _).trans hDistance
  have hu : |direction.1| ≤ (n : ℤ) := (le_max_left _ _).trans hStep
  have hv : |direction.2| ≤ (n : ℤ) := (le_max_right _ _).trans hStep
  have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg _
  have hDet : |detFromLine base direction w| ≤ ((2 * n * n : ℕ) : ℤ) := by
    calc
      _ ≤ |direction.1 * (w.2 - base.2)| + |direction.2 * (w.1 - base.1)| := abs_sub _ _
      _ = |direction.1| * |w.2 - base.2| + |direction.2| * |w.1 - base.1| := by
        rw [abs_mul, abs_mul]
      _ ≤ (n : ℤ) * n + (n : ℤ) * n :=
        add_le_add
          ((mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hy hn))
          ((mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hx hn))
      _ = _ := by push_cast; ring
  have hCast : ((detFromLine base direction w).natAbs : ℤ) ≤ ((2 * n * n : ℕ) : ℤ) := by
    simpa only [Int.natCast_natAbs] using hDet
  exact_mod_cast hCast

/-- An integer point on a line with primitive direction has an integer parameter.
The Bézout coefficients recover it directly from the two coordinates. -/
theorem exists_pointAt_of_det_zero {base direction p : Point}
    (hPrimitive : Int.gcd direction.1 direction.2 = 1)
    (hOnLine : detFromLine base direction p = 0) :
    ∃ k : ℤ, pointAt base direction k = p := by
  let A := Int.gcdA direction.1 direction.2
  let B := Int.gcdB direction.1 direction.2
  let dx := p.1 - base.1
  let dy := p.2 - base.2
  have hB : direction.1 * A + direction.2 * B = 1 := by
    have h := Int.gcd_eq_gcd_ab direction.1 direction.2
    rw [hPrimitive] at h
    exact h.symm
  have hDir : direction.1 * dy = direction.2 * dx := sub_eq_zero.mp hOnLine
  let k := dx * A + dy * B
  have h₁ : k * direction.1 = dx := by
    calc
      _ = dx * (direction.1 * A) + (direction.1 * dy) * B := by unfold k; ring
      _ = dx * (direction.1 * A + direction.2 * B) := by rw [hDir]; ring
      _ = _ := by rw [hB, mul_one]
  have h₂ : k * direction.2 = dy := by
    calc
      _ = (direction.2 * dx) * A + dy * (direction.2 * B) := by unfold k; ring
      _ = dy * (direction.1 * A + direction.2 * B) := by rw [← hDir]; ring
      _ = _ := by rw [hB, mul_one]
  refine ⟨k, Prod.ext ?_ ?_⟩
  · change base.1 + k * direction.1 = p.1
    simp [h₁, dx]
  · change base.2 + k * direction.2 = p.2
    simp [h₂, dy]

theorem line_grid_card_mul_step_lt (base direction : Point) (n : ℕ) (s : Finset Point)
    (hPrimitive : Int.gcd direction.1 direction.2 = 1)
    (ha : 0 < step direction)
    (hGrid : ∀ p ∈ s, inGrid n p)
    (hLine : ∀ p ∈ s, detFromLine base direction p = 0) :
    (s.card : ℤ) * step direction < n + step direction := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hNonempty
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact lt_of_lt_of_le ha (le_add_of_nonneg_left (Nat.cast_nonneg n))
  let param (p : s) := Classical.choose (exists_pointAt_of_det_zero hPrimitive (hLine p p.property))
  have hParam (p : s) : pointAt base direction (param p) = p :=
    Classical.choose_spec (exists_pointAt_of_det_zero hPrimitive (hLine p p.property))
  let params := s.attach.image param
  have hPNonempty : params.Nonempty := by
    obtain ⟨p, hp⟩ := hNonempty
    exact ⟨param ⟨p, hp⟩, Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hCard : params.card = s.card := by
    have hInj : Set.InjOn param s.attach := by
      intro p _ q _ hEq
      apply Subtype.ext
      exact (hParam p).symm.trans ((congrArg (pointAt base direction) hEq).trans (hParam q))
    rw [show params = s.attach.image param from rfl, Finset.card_image_of_injOn hInj,
      Finset.card_attach]
  let lo := params.min' hPNonempty
  let hi := params.max' hPNonempty
  have hLo : lo ∈ params := Finset.min'_mem _ _
  have hHi : hi ∈ params := Finset.max'_mem _ _
  have hLoHi : lo ≤ hi := Finset.min'_le _ _ hHi
  have hWithin : params ⊆ Finset.Icc lo hi :=
    fun k hk => Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hk, Finset.le_max' _ _ hk⟩
  have hCount : (s.card : ℤ) ≤ hi + 1 - lo := by
    rw [← hCard, ← Int.card_Icc_of_le lo hi (by omega)]
    exact_mod_cast Finset.card_le_card hWithin
  obtain ⟨p, _, hP⟩ := Finset.mem_image.mp hLo
  obtain ⟨q, _, hQ⟩ := Finset.mem_image.mp hHi
  have hDistance := grid_distance_lt (hGrid p p.property) (hGrid q q.property)
  rw [← hParam p, ← hParam q, hP, hQ, distance_pointAt,
    abs_of_nonneg (sub_nonneg.mpr hLoHi)] at hDistance
  calc
    _ ≤ (hi + 1 - lo) * step direction := mul_le_mul_of_nonneg_right hCount ha.le
    _ = (hi - lo) * step direction + step direction := by ring
    _ < _ := by linarith

theorem grid_secant_card_le (w z : Point) (s : Finset Point) (n : ℕ)
    (hw : inGrid n w) (hz : inGrid n z)
    (hGcd : 0 < displacementGCD w z)
    (hGrid : ∀ p ∈ s, inGrid n p)
    (hLine : ∀ p ∈ s, det w z p = 0) :
    (s.card : ℝ) ≤ 2 * n * reciprocalStep w z := by
  let g := displacementGCD w z
  obtain ⟨u, v, hPrimitive, hx, hy⟩ := Int.exists_gcd_one hGcd
  change z.1 - w.1 = u * (g : ℤ) at hx
  change z.2 - w.2 = v * (g : ℤ) at hy
  let direction : Point := (u, v)
  have ha : 0 < step direction := by
    change direction.1.gcd direction.2 = 1 at hPrimitive
    rcases Int.ne_zero_of_gcd (show direction.1.gcd direction.2 ≠ 0 by simp [hPrimitive]) with
      hu | hv
    · exact (abs_pos.mpr hu).trans_le (le_max_left _ _)
    · exact (abs_pos.mpr hv).trans_le (le_max_right _ _)
  have hg : (0 : ℤ) < g := by exact_mod_cast hGcd
  have hG1 : (1 : ℤ) ≤ g := by omega
  have hParamZero : pointAt w direction 0 = w := by ext <;> simp [pointAt]
  have hParamG : pointAt w direction g = z := by
    apply Prod.ext
    · change w.1 + (g : ℤ) * u = z.1
      linarith [hx]
    · change w.2 + (g : ℤ) * v = z.2
      linarith [hy]
  have hD : distance w z = (g : ℤ) * step direction := by
    calc
      _ = distance (pointAt w direction 0) (pointAt w direction g) := by
        rw [hParamZero, hParamG]
      _ = _ := by rw [distance_pointAt, sub_zero, abs_of_nonneg hg.le]
  have hStep : step direction ≤ (n : ℤ) := by
    have hPos := mul_le_mul_of_nonneg_right hG1 ha.le
    rw [one_mul, ← hD] at hPos
    exact hPos.trans (grid_distance_lt hw hz).le
  have hLine' : ∀ p ∈ s, detFromLine w direction p = 0 := by
    intro p hp
    have hDet : det w z p = (g : ℤ) * detFromLine w direction p := by
      unfold det detFromLine
      rw [hx, hy]
      dsimp [direction]
      ring
    exact (mul_eq_zero.mp (hDet.symm.trans (hLine p hp))).resolve_left hg.ne'
  have hCard := line_grid_card_mul_step_lt w direction n s hPrimitive ha hGrid hLine'
  have hMul : (s.card : ℤ) * step direction ≤ 2 * n := by linarith
  have hMul' : (s.card : ℝ) * (step direction : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast hMul
  have ha' : (0 : ℝ) < step direction := by exact_mod_cast ha
  have hg' : (0 : ℝ) < g := by exact_mod_cast hGcd
  have hRecip : reciprocalStep w z = 1 / (step direction : ℝ) := by
    unfold reciprocalStep
    rw [hD, Int.cast_mul, Int.cast_natCast]
    change (g : ℝ) / ((g : ℝ) * (step direction : ℝ)) = _
    field_simp [hg'.ne', ha'.ne']
  rw [hRecip, mul_one_div]
  exact (le_div_iff₀ ha').mpr hMul'

theorem hitting_set_bound (grid : Finset Point) (base direction w : Point)
    (s : Finset ℤ) (n : ℕ) (hn : 1 ≤ n)
    (hw : inGrid n w) (hGrid : ∀ x ∈ grid, inGrid n x)
    (hPoints : ∀ k ∈ s, inGrid n (pointAt base direction k))
    (hPrimitive : Int.gcd direction.1 direction.2 = 1)
    (hOffLine : detFromLine base direction w ≠ 0)
    (ha : 0 < step direction) :
    ((s.biUnion fun k =>
        grid.filter fun x => x ≠ w ∧ det w (pointAt base direction k) x = 0).card : ℝ) ≤
      2 * n * (((detFromLine base direction w).natAbs.divisors.card : ℝ) *
        (1 + (4 / (step direction : ℝ)) * (1 + Real.log n))) := by
  have hLine (k : ℤ) (hk : k ∈ s) :
      ((grid.filter fun x => x ≠ w ∧ det w (pointAt base direction k) x = 0).card : ℝ) ≤
        2 * n * reciprocalStep w (pointAt base direction k) := by
    have hg : 0 < displacementGCD w (pointAt base direction k) := by
      have hdvd := displacementGCD_dvd_det base direction w k
      by_contra! h
      have hZero : displacementGCD w (pointAt base direction k) = 0 := by omega
      simp [hZero, hOffLine] at hdvd
    exact grid_secant_card_le w (pointAt base direction k) _ n hw (hPoints k hk) hg
      (fun p hp => hGrid p (Finset.mem_filter.mp hp).1)
      (fun p hp => (Finset.mem_filter.mp hp).2.2)
  exact (hitting_set_card_le grid base direction w s n hLine).trans
    (mul_le_mul_of_nonneg_left
      (divisor_full_sum_le base direction w s n hn
        (grid_parameters_card_le base direction s n ha hPoints) hPrimitive hOffLine ha)
      (by positivity))

end PrimitiveLineHitting
