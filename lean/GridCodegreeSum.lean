import GridCodegreeGrouping

/-! Lemma 2.4 (Universal Pairwise Codegree Sum Lemma): combining the
smaller-step symmetry split, normalized-direction grouping, divisor harmonic
fiber bound, and linear shell count over `1 <= a <= n`. -/

namespace GridCodegreeSum

open GridLineSupports PrimitiveLineDivisors PrimitiveLineHarmonic PrimitiveLineHitting GridCodegreeGrouping
open scoped BigOperators

def tauMax (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).sup fun m => m.divisors.card

theorem normalizedDirection_mem_data {grid : Finset Point} {x y d : Point} {n : ℕ}
    (hx : inGrid n x) (hy : inGrid n y) (hGrid : ∀ z ∈ grid, inGrid n z)
    (hd : d ∈ (smallerStepSide grid x y).image (normalizedDirection x)) :
    1 ≤ step d ∧ step d ≤ (n : ℤ) ∧ detFromLine x d y ≠ 0 ∧
      (detFromLine x d y).natAbs ≤ 2 * n * n ∧
      (detFromLine x d y).natAbs.divisors.card ≤ tauMax (2 * n * n) := by
  obtain ⟨z, hzSide, hzDir⟩ := Finset.mem_image.mp hd
  have hzGrid : z ∈ grid := (Finset.mem_filter.mp (Finset.mem_filter.mp hzSide).1).1
  have hzIn : inGrid n z := hGrid z hzGrid
  have hDet := (Finset.mem_filter.mp (Finset.mem_filter.mp hzSide).1).2
  have hDifferent : x ≠ z := by
    rintro rfl
    exact hDet (by simp [det])
  obtain ⟨hPrim, hStep, hPoint, hRecip⟩ := normalized_direction_data hDifferent
  have hStepLe : step d ≤ (n : ℤ) := by
    have hDist := (grid_distance_lt hx hzIn).le
    have hZero : pointAt x (normalizedDirection x z) 0 = x := by ext <;> simp [pointAt]
    have hD : distance x z = (displacementGCD x z : ℤ) * step (normalizedDirection x z) := by
      calc
        distance x z = distance (pointAt x (normalizedDirection x z) 0)
            (pointAt x (normalizedDirection x z) (displacementGCD x z : ℤ)) := by
          rw [hZero, hPoint]
        _ = (displacementGCD x z : ℤ) * step (normalizedDirection x z) := by
          rw [distance_pointAt, sub_zero,
            abs_of_nonneg (by exact_mod_cast (show 0 ≤ displacementGCD x z from Nat.zero_le _))]
    have hg : (1 : ℤ) ≤ (displacementGCD x z : ℤ) := by
      exact_mod_cast (show 1 ≤ displacementGCD x z from Nat.one_le_iff_ne_zero.mpr (by
        intro h
        exact hDifferent (by
          have hx0 : z.1 - x.1 = 0 := Int.gcd_eq_zero_iff.mp h |>.1
          have hy0 : z.2 - x.2 = 0 := Int.gcd_eq_zero_iff.mp h |>.2
          exact Prod.ext (by linarith [sub_eq_zero.mp hx0]) (by linarith [sub_eq_zero.mp hy0]))))
    rw [hD] at hDist
    rw [hzDir] at hDist
    nlinarith
  have hOff : detFromLine x d y ≠ 0 := by
    intro hEq
    apply hDet
    rw [← hPoint, hzDir]
    have hLine : det x y (pointAt x d (displacementGCD x z : ℤ)) =
        -(displacementGCD x z : ℤ) * detFromLine x d y := by
      unfold det detFromLine pointAt
      dsimp
      ring
    rw [hLine, hEq, mul_zero]
  have hDetLe : (detFromLine x d y).natAbs ≤ 2 * n * n :=
    determinant_natAbs_le x d y n hx hy hStepLe
  have hTau : (detFromLine x d y).natAbs.divisors.card ≤ tauMax (2 * n * n) := by
    unfold tauMax
    apply Finset.le_sup (f := fun m : ℕ => m.divisors.card)
    exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hOff, hDetLe⟩
  exact ⟨by rw [← hzDir]; omega, hStepLe, hOff, hDetLe, hTau⟩

theorem codegree_side_sum_le (grid : Finset Point) (x y : Point) (n : ℕ) (hn : 1 ≤ n)
    (hx : inGrid n x) (hy : inGrid n y) (hGrid : ∀ z ∈ grid, inGrid n z) :
    (∑ z ∈ smallerStepSide grid x y, reciprocalStep x z * reciprocalStep y z) ≤
      12 * (tauMax (2 * n * n) : ℝ) * (5 + 4 * Real.log n) * (1 + Real.log n) := by
  let side := smallerStepSide grid x y
  let f : Point → ℝ := fun z => reciprocalStep x z * reciprocalStep y z
  let direction := normalizedDirection x
  let weight : Point → ℝ := fun d => 1 / (step d : ℝ)
  let fiberSum : Point → ℝ := fun d =>
    ∑ z ∈ side.filter (fun z => direction z = d), reciprocalStep y z
  have hGroup := group_codegree_by_normalized_direction grid x y
  have hTauNonneg : (0 : ℝ) ≤ (tauMax (2 * n * n) : ℝ) := by positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hLogNonneg : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hPlus : 0 ≤ 1 + Real.log n := by linarith
  let key := tauMax (2 * n * n)
  have hTermBound (d : Point) (hd : d ∈ side.image direction) :
      weight d * fiberSum d ≤
        (key : ℝ) * ((5 + 4 * Real.log n) / (step d : ℝ)^2) := by
    have hData := normalizedDirection_mem_data hx hy hGrid hd
    obtain ⟨hStep1, hStepLe, hOff, hDetLe, hTauBound⟩ := hData
    have hStepPos : (0 : ℝ) < (step d : ℝ) := by exact_mod_cast hStep1
    have hFiber := normalized_direction_fiber_sum_le grid x y d n hn hGrid hd
    have hTauReal : ((detFromLine x d y).natAbs.divisors.card : ℝ) ≤ (key : ℝ) := by
      exact_mod_cast hTauBound
    have hFracNonneg : 0 ≤ (5 + 4 * Real.log n) / (step d : ℝ) := by positivity
    have hFiberKey : fiberSum d ≤ (key : ℝ) * ((5 + 4 * Real.log n) / (step d : ℝ)) :=
      hFiber.trans (mul_le_mul_of_nonneg_right hTauReal hFracNonneg)
    have hW : weight d = 1 / (step d : ℝ) := rfl
    have h1 : weight d * fiberSum d ≤
        (1 / (step d : ℝ)) * ((key : ℝ) * ((5 + 4 * Real.log n) / (step d : ℝ))) := by
      rw [hW]
      exact mul_le_mul_of_nonneg_left hFiberKey (div_nonneg zero_le_one hStepPos.le)
    have h2 : (1 / (step d : ℝ)) * ((key : ℝ) * ((5 + 4 * Real.log n) / (step d : ℝ))) =
        (key : ℝ) * ((5 + 4 * Real.log n) / (step d : ℝ)^2) := by
      field_simp
    linarith [h1, h2]
  let aOf : Point → ℕ := fun d => (step d).toNat
  let shells := (side.image direction).image aOf
  have hShellBound (a : ℕ) (ha : a ∈ shells) :
      ∑ d ∈ (side.image direction).filter (fun d => aOf d = a),
        (key : ℝ) * ((5 + 4 * Real.log n) / (step d : ℝ)^2) ≤
        (12 : ℝ) * (key : ℝ) * (5 + 4 * Real.log n) / (a : ℝ) := by
    have haPos : 0 < a := by
      obtain ⟨d, hd, hda⟩ := Finset.mem_image.mp ha
      have h1 := (normalizedDirection_mem_data hx hy hGrid hd).1
      rw [← hda]
      dsimp [aOf]
      omega
    have hShellStep : ∀ e ∈ (side.image direction).filter (fun d => aOf d = a), step e = (a : ℤ) := by
      intro e he
      obtain ⟨heSide, heA⟩ := Finset.mem_filter.mp he
      have h1 := (normalizedDirection_mem_data hx hy hGrid heSide).1
      have heA' : (step e).toNat = a := heA
      omega
    have hShellCard : (((side.image direction).filter (fun d => aOf d = a)).card : ℝ) ≤ 12 * a := by
      have hNat := signed_direction_shell_card_le a ((side.image direction).filter (fun d => aOf d = a)) haPos hShellStep
      exact_mod_cast hNat
    calc
      _ = ∑ _ ∈ (side.image direction).filter (fun d => aOf d = a),
            (key : ℝ) * ((5 + 4 * Real.log n) / (a : ℝ)^2) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [hShellStep e he, Int.cast_natCast]
      _ = (((side.image direction).filter (fun d => aOf d = a)).card : ℝ) *
            ((key : ℝ) * ((5 + 4 * Real.log n) / (a : ℝ)^2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * a) * ((key : ℝ) * ((5 + 4 * Real.log n) / (a : ℝ)^2)) := by
        apply mul_le_mul_of_nonneg_right hShellCard
        positivity
      _ = (12 : ℝ) * (key : ℝ) * (5 + 4 * Real.log n) / (a : ℝ) := by
        have ha' : (0 : ℝ) < a := by exact_mod_cast haPos
        field_simp
  calc
    ∑ z ∈ side, f z =
        ∑ d ∈ side.image direction, weight d * fiberSum d := by
      simpa [side, f, direction, weight, fiberSum] using hGroup
    _ ≤ ∑ d ∈ side.image direction, (key : ℝ) * ((5 + 4 * Real.log n) / (step d : ℝ)^2) :=
      Finset.sum_le_sum hTermBound
    _ = ∑ a ∈ shells, ∑ d ∈ (side.image direction).filter (fun d => aOf d = a),
          (key : ℝ) * ((5 + 4 * Real.log n) / (step d : ℝ)^2) := by
      exact (Finset.sum_fiberwise_of_maps_to (fun d hd => Finset.mem_image_of_mem _ hd) _).symm
    _ ≤ ∑ a ∈ shells, (12 : ℝ) * (key : ℝ) * (5 + 4 * Real.log n) / (a : ℝ) := by
      apply Finset.sum_le_sum
      exact hShellBound
    _ ≤ 12 * (tauMax (2 * n * n) : ℝ) * (5 + 4 * Real.log n) * (1 + Real.log n) := by
      have hConstNonneg : 0 ≤ (12 : ℝ) * (key : ℝ) * (5 + 4 * Real.log n) := by positivity
      have hSubset : shells ⊆ Finset.Icc 1 n := by
        intro a ha
        obtain ⟨d, hd, hda⟩ := Finset.mem_image.mp ha
        have hData := normalizedDirection_mem_data hx hy hGrid hd
        have h1 := hData.1
        have hSz := hData.2.1
        rw [← hda]
        dsimp [aOf]
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hHarm : ∑ a ∈ shells, (1 / (a : ℝ)) ≤ 1 + Real.log n := by
        have hSumLe : ∑ a ∈ shells, (1 / (a : ℝ)) ≤ ∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hSubset
          intro a _ _
          positivity
        have hIcc : ∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ)) = (harmonic n : ℝ) := by
          rw [harmonic, Rat.cast_sum]
          refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
          · intro a ha
            rw [Finset.mem_Icc] at ha
            rw [Finset.mem_range]
            omega
          · intro a₁ ha₁ a₂ ha₂ h
            rw [Finset.mem_Icc] at ha₁ ha₂
            omega
          · intro k hk
            rw [Finset.mem_range] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro a ha
            rw [Finset.mem_Icc] at ha
            have hsub : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast (Nat.sub_add_cancel ha.1)
            simp [hsub]
        rw [hIcc] at hSumLe
        exact hSumLe.trans (harmonic_le_one_add_log n)
      have hRewrite : ∑ a ∈ shells, (12 : ℝ) * (key : ℝ) * (5 + 4 * Real.log n) / (a : ℝ) =
          ((12 : ℝ) * (key : ℝ) * (5 + 4 * Real.log n)) * ∑ a ∈ shells, (1 / (a : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      rw [hRewrite]
      calc
        _ ≤ ((12 : ℝ) * (key : ℝ) * (5 + 4 * Real.log n)) * (1 + Real.log n) :=
          mul_le_mul_of_nonneg_left hHarm hConstNonneg
        _ = 12 * (tauMax (2 * n * n) : ℝ) * (5 + 4 * Real.log n) * (1 + Real.log n) := by
          rfl

theorem codegree_sum_le (grid : Finset Point) (x y : Point) (n : ℕ) (hn : 1 ≤ n)
    (hx : inGrid n x) (hy : inGrid n y) (hGrid : ∀ z ∈ grid, inGrid n z) :
    (∑ z ∈ offAxis grid x y, reciprocalStep x z * reciprocalStep y z) ≤
      24 * (tauMax (2 * n * n) : ℝ) * (5 + 4 * Real.log n) * (1 + Real.log n) := by
  have hsplit := split_codegree_by_smaller_step grid x y
  have h1 := codegree_side_sum_le grid x y n hn hx hy hGrid
  have h2 := codegree_side_sum_le grid y x n hn hy hx hGrid
  linarith

theorem codegree_sum_sq_log_le (grid : Finset Point) (x y : Point) (n : ℕ) (hn : 1 ≤ n)
    (hx : inGrid n x) (hy : inGrid n y) (hGrid : ∀ z ∈ grid, inGrid n z) :
    (∑ z ∈ offAxis grid x y, reciprocalStep x z * reciprocalStep y z) ≤
      120 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log n) ^ 2 := by
  have hbase := codegree_sum_le grid x y n hn hx hy hGrid
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h5 : 5 + 4 * Real.log n ≤ 5 * (1 + Real.log n) := by linarith
  have hcoef : 0 ≤ 24 * (tauMax (2 * n * n) : ℝ) := by positivity
  have hlog1 : 0 ≤ 1 + Real.log n := by linarith
  calc
    _ ≤ 24 * (tauMax (2 * n * n) : ℝ) * (5 + 4 * Real.log n) * (1 + Real.log n) := hbase
    _ ≤ 24 * (tauMax (2 * n * n) : ℝ) * (5 * (1 + Real.log n)) * (1 + Real.log n) := by
      gcongr
    _ = 120 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log n) ^ 2 := by ring

end GridCodegreeSum
