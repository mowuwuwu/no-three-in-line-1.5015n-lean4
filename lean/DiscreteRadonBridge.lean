import RadonTotalVariation
import CoprimeSlopeEquidistribution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Lemma 3.1(3): Discrete-to-continuous Radon bridge.
Relates integer lattice point counts along primitive lines in axis-aligned
rectangles to continuous chord lengths, and applies Lemma 2.2 + Corollary 2.2a
to obtain the quantitative O_{K,B}(1) error bound for summed squared discrete weights. -/

open CoprimeSlopeEquidistribution RadonTotalVariation MeasureTheory Set
open scoped BigOperators

namespace DiscreteRadonBridge

section IntervalCounting

theorem chordLength_eq_max_sub {x1 x2 y1 y2 x y s : ℝ} (hx : x1 ≤ x2) (hy : y1 ≤ y2) :
    chordLength x1 x2 y1 y2 x y s =
      max 0 (
        (if 0 < s then min (x2 - x) ((y2 - y) / s)
         else if s < 0 then min (x2 - x) ((y1 - y) / s)
         else if y ≤ y2 then x2 - x else x1 - x - 1) -
        (if 0 < s then max (x1 - x) ((y1 - y) / s)
         else if s < 0 then max (x1 - x) ((y2 - y) / s)
         else if y1 ≤ y then x1 - x else x2 - x + 1)) := by
  unfold chordLength upperCut lowerCut clamp
  set A := x1 - x
  set B := x2 - x
  have hAB : A ≤ B := sub_le_sub_right hx x
  by_cases hspos : 0 < s
  · simp only [hspos, ↓reduceIte]
    set l := (y1 - y) / s
    set u := (y2 - y) / s
    have hlu : l ≤ u := div_le_div_of_nonneg_right (sub_le_sub_right hy y) hspos.le
    rcases lt_or_ge u A with huA | huA
    · have hlA : l < A := hlu.trans_lt huA
      rw [min_eq_right (huA.le.trans hAB), min_eq_right (hlA.le.trans hAB),
        max_eq_left huA.le, max_eq_left hlA.le]
      simp [sub_nonpos.mpr huA.le]
    · rcases lt_or_ge B l with hBl | hBl
      · have hBu : B < u := hBl.trans_le hlu
        rw [min_eq_left hBu.le, min_eq_left hBl.le, max_eq_right hAB, max_eq_right (hAB.trans hBl.le)]
        simp [sub_nonpos.mpr hBl.le]
      · rw [max_eq_right (le_min hAB huA), min_eq_right hBl]
  · by_cases hsneg : s < 0
    · simp only [hspos, hsneg, ↓reduceIte]
      set l := (y2 - y) / s
      set u := (y1 - y) / s
      have hlu : l ≤ u := by
        have h1 : 0 < -s := neg_pos.mpr hsneg
        have h2 := div_le_div_of_nonneg_right (sub_le_sub_right hy y) h1.le
        rw [div_neg, div_neg] at h2
        linarith
      rcases lt_or_ge u A with huA | huA
      · have hlA : l < A := hlu.trans_lt huA
        rw [min_eq_right (huA.le.trans hAB), min_eq_right (hlA.le.trans hAB),
          max_eq_left huA.le, max_eq_left hlA.le]
        simp [sub_nonpos.mpr huA.le]
      · rcases lt_or_ge B l with hBl | hBl
        · have hBu : B < u := hBl.trans_le hlu
          rw [min_eq_left hBu.le, min_eq_left hBl.le, max_eq_right hAB, max_eq_right (hAB.trans hBl.le)]
          simp [sub_nonpos.mpr hBl.le]
        · rw [max_eq_right (le_min hAB huA), min_eq_right hBl]
    · simp only [hspos, hsneg, ↓reduceIte]
      by_cases hy2 : y ≤ y2 <;> by_cases hy1 : y1 ≤ y
      · simp only [hy2, hy1, ↓reduceIte]
      · simp only [hy2, hy1, ↓reduceIte, sub_self, max_self]
        rw [max_eq_left (by linarith)]
      · simp only [hy2, hy1, ↓reduceIte, sub_self, max_self]
        rw [max_eq_left (by linarith)]
      · linarith

/-- Equivalence between integer parameter bounds along a primitive line (a, b) and
the normalized real t-interval [L, U] with length = chordLength. -/
theorem mem_rect_param_iff {n a : ℕ} {b : ℤ} (hn : 0 < n) (ha : 0 < a)
    {x1 x2 y1 y2 : ℝ} (_hx : x1 ≤ x2) (hy : y1 ≤ y2) (vx vy : ℤ) (t : ℤ) :
    (x1 * n ≤ (vx + t * a : ℤ) ∧ (vx + t * a : ℤ) ≤ x2 * n ∧
     y1 * n ≤ (vy + t * b : ℤ) ∧ (vy + t * b : ℤ) ≤ y2 * n) ↔
      let x := (vx : ℝ) / n
      let y := (vy : ℝ) / n
      let s := (b : ℝ) / a
      let h := (a : ℝ) / n
      (if 0 < s then max (x1 - x) ((y1 - y) / s)
       else if s < 0 then max (x1 - x) ((y2 - y) / s)
       else if y1 ≤ y then x1 - x else x2 - x + 1) ≤ (t : ℝ) * h ∧
      (t : ℝ) * h ≤
      (if 0 < s then min (x2 - x) ((y2 - y) / s)
       else if s < 0 then min (x2 - x) ((y1 - y) / s)
       else if y ≤ y2 then x2 - x else x1 - x - 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  set x := (vx : ℝ) / n
  set y := (vy : ℝ) / n
  set s := (b : ℝ) / a
  set h := (a : ℝ) / n
  have hx_iff :
      (x1 * n ≤ (vx + t * a : ℤ) ∧ (vx + t * a : ℤ) ≤ x2 * n) ↔
        x1 - x ≤ (t : ℝ) * h ∧ (t : ℝ) * h ≤ x2 - x := by
    have hcast : ((vx + t * a : ℤ) : ℝ) = (vx : ℝ) + ((t : ℝ) * h) * n := by
      push_cast
      dsimp [h]
      field_simp [hn_pos.ne']
    rw [hcast]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith [show x * n = vx by dsimp [x]; field_simp [hn_pos.ne']]
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith [show x * n = vx by dsimp [x]; field_simp [hn_pos.ne']]
  have hy_val : ((vy + t * b : ℤ) : ℝ) = (y + s * ((t : ℝ) * h)) * n := by
    push_cast
    dsimp [y, s, h]
    field_simp [hn_pos.ne', ha_pos.ne']
  have hy_iff :
      (y1 * n ≤ (vy + t * b : ℤ) ∧ (vy + t * b : ℤ) ≤ y2 * n) ↔
        y1 - y ≤ s * ((t : ℝ) * h) ∧ s * ((t : ℝ) * h) ≤ y2 - y := by
    rw [hy_val]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : y1 ≤ y + s * ((t : ℝ) * h) := by nlinarith
      have h2' : y + s * ((t : ℝ) * h) ≤ y2 := by nlinarith
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith
  have hand :
      (x1 * n ≤ (vx + t * a : ℤ) ∧ (vx + t * a : ℤ) ≤ x2 * n ∧
       y1 * n ≤ (vy + t * b : ℤ) ∧ (vy + t * b : ℤ) ≤ y2 * n) ↔
      (x1 * n ≤ (vx + t * a : ℤ) ∧ (vx + t * a : ℤ) ≤ x2 * n) ∧
        (y1 * n ≤ (vy + t * b : ℤ) ∧ (vy + t * b : ℤ) ≤ y2 * n) :=
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
     fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1, h2, h3, h4⟩⟩
  rw [hand, hx_iff, hy_iff]
  dsimp only
  by_cases hspos : 0 < s
  · simp only [hspos, ↓reduceIte, le_min_iff, max_le_iff]
    have hlo : (y1 - y) / s ≤ (t : ℝ) * h ↔ y1 - y ≤ s * ((t : ℝ) * h) := by
      rw [div_le_iff₀ hspos, mul_comm]
    have hhi : (t : ℝ) * h ≤ (y2 - y) / s ↔ s * ((t : ℝ) * h) ≤ y2 - y := by
      rw [le_div_iff₀ hspos, mul_comm]
    rw [hlo, hhi]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
      fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
  · by_cases hsneg : s < 0
    · simp only [hspos, hsneg, ↓reduceIte, le_min_iff, max_le_iff]
      have hlo : (y2 - y) / s ≤ (t : ℝ) * h ↔ s * ((t : ℝ) * h) ≤ y2 - y := by
        rw [div_le_iff_of_neg hsneg, mul_comm]
      have hhi : (t : ℝ) * h ≤ (y1 - y) / s ↔ y1 - y ≤ s * ((t : ℝ) * h) := by
        rw [le_div_iff_of_neg hsneg, mul_comm]
      rw [hlo, hhi]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨h1, h4⟩, ⟨h2, h3⟩⟩,
        fun ⟨⟨h1, h4⟩, ⟨h2, h3⟩⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
    · have hs0 : s = 0 := le_antisymm (not_lt.mp hspos) (not_lt.mp hsneg)
      by_cases hy1 : y1 ≤ y <;> by_cases hy2 : y ≤ y2 <;> simp [hs0, hy1, hy2] <;>
        intro hbad <;> linarith

/-- Counting integers t in an interval [L / h, U / h] matches max 0 (U - L) / h within 1. -/
theorem card_Icc_real_interval_error {L U h : ℝ} (hh : 0 < h) :
    |(((Finset.Icc ⌈L / h⌉ ⌊U / h⌋).card : ℝ) - max 0 (U - L) / h)| ≤ 1 := by
  by_cases hLU : U < L
  · have hmax : max 0 (U - L) = 0 := max_eq_left (sub_nonpos.mpr hLU.le)
    have hdiv : U / h < L / h := div_lt_div_of_pos_right hLU hh
    have hempty : ⌊U / h⌋ < ⌈L / h⌉ := by
      have h1 : (⌊U / h⌋ : ℝ) ≤ U / h := Int.floor_le _
      have h2 : L / h ≤ (⌈L / h⌉ : ℝ) := Int.le_ceil _
      exact_mod_cast (h1.trans_lt (hdiv.trans_le h2))
    rw [Finset.Icc_eq_empty (not_le.mpr hempty), Finset.card_empty, Nat.cast_zero,
      hmax, zero_div, sub_zero, abs_zero]
    exact zero_le_one
  · have hLU' : L ≤ U := not_lt.mp hLU
    have hmax : max 0 (U - L) = U - L := max_eq_right (sub_nonneg.mpr hLU')
    rw [hmax, sub_div]
    by_cases hcard : ⌈L / h⌉ ≤ ⌊U / h⌋
    · have hcc : ((Finset.Icc ⌈L / h⌉ ⌊U / h⌋).card : ℝ) =
          (⌊U / h⌋ : ℝ) - (⌈L / h⌉ : ℝ) + 1 := by
        have hnn : 0 ≤ ⌊U / h⌋ + 1 - ⌈L / h⌉ := by omega
        have hto : ((⌊U / h⌋ + 1 - ⌈L / h⌉).toNat : ℤ) = ⌊U / h⌋ + 1 - ⌈L / h⌉ :=
          Int.toNat_of_nonneg hnn
        rw [Int.card_Icc]
        exact_mod_cast (by rw [hto]; ring : ((⌊U / h⌋ + 1 - ⌈L / h⌉).toNat : ℤ) = ⌊U / h⌋ - ⌈L / h⌉ + 1)
      have hf1 : U / h - 1 < (⌊U / h⌋ : ℝ) := Int.sub_one_lt_floor _
      have hf2 : (⌊U / h⌋ : ℝ) ≤ U / h := Int.floor_le _
      have hc1 : L / h ≤ (⌈L / h⌉ : ℝ) := Int.le_ceil _
      have hc2 : (⌈L / h⌉ : ℝ) < L / h + 1 := Int.ceil_lt_add_one _
      rw [hcc, abs_le]
      constructor <;> linarith
    · have hlt : ⌊U / h⌋ < ⌈L / h⌉ := not_le.mp hcard
      have hempty : (Finset.Icc ⌈L / h⌉ ⌊U / h⌋).card = 0 := by
        rw [Finset.Icc_eq_empty (not_le.mpr hlt), Finset.card_empty]
      rw [hempty, Nat.cast_zero, zero_sub, abs_neg]
      have hf1 : U / h - 1 < (⌊U / h⌋ : ℝ) := Int.sub_one_lt_floor _
      have hc2 : (⌈L / h⌉ : ℝ) < L / h + 1 := Int.ceil_lt_add_one _
      have hint : ⌊U / h⌋ + 1 ≤ ⌈L / h⌉ := hlt
      have hcast : (⌊U / h⌋ : ℝ) + 1 ≤ (⌈L / h⌉ : ℝ) := by exact_mod_cast hint
      have hdiff : U / h - L / h ≤ 1 := by linarith
      rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right hLU' hh.le))]
      exact hdiff

theorem discrete_chord_card_error {n a : ℕ} {b : ℤ} (hn : 0 < n) (ha : 0 < a)
    {x1 x2 y1 y2 : ℝ} (hx : x1 ≤ x2) (hy : y1 ≤ y2) (vx vy : ℤ)
    (lo hi : ℤ)
    (hcov : ∀ t : ℤ,
      (x1 * n ≤ (vx + t * a : ℤ) ∧ (vx + t * a : ℤ) ≤ x2 * n ∧
       y1 * n ≤ (vy + t * b : ℤ) ∧ (vy + t * b : ℤ) ≤ y2 * n) → t ∈ Finset.Icc lo hi) :
    let S := (Finset.Icc lo hi).filter fun t =>
      x1 * n ≤ (vx + t * a : ℤ) ∧ (vx + t * a : ℤ) ≤ x2 * n ∧
      y1 * n ≤ (vy + t * b : ℤ) ∧ (vy + t * b : ℤ) ≤ y2 * n
    |((S.card : ℝ) / n) -
        chordLength x1 x2 y1 y2 ((vx : ℝ) / n) ((vy : ℝ) / n) ((b : ℝ) / a) / a| ≤
      1 / n := by
  intro S
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  let x := (vx : ℝ) / n
  let y := (vy : ℝ) / n
  let s := (b : ℝ) / a
  let h := (a : ℝ) / n
  let L := if 0 < s then max (x1 - x) ((y1 - y) / s)
           else if s < 0 then max (x1 - x) ((y2 - y) / s)
           else if y1 ≤ y then x1 - x else x2 - x + 1
  let U := if 0 < s then min (x2 - x) ((y2 - y) / s)
           else if s < 0 then min (x2 - x) ((y1 - y) / s)
           else if y ≤ y2 then x2 - x else x1 - x - 1
  have hh_pos : 0 < h := div_pos ha_pos hn_pos
  have hS_eq : S = Finset.Icc ⌈L / h⌉ ⌊U / h⌋ := by
    ext t
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hrect⟩
      have hLU := (mem_rect_param_iff hn ha hx hy vx vy t).mp hrect
      exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hh_pos).mpr hLU.1),
             Int.le_floor.mpr ((le_div_iff₀ hh_pos).mpr hLU.2)⟩
    · intro hcc
      have hLU : L ≤ (t : ℝ) * h ∧ (t : ℝ) * h ≤ U :=
        ⟨(div_le_iff₀ hh_pos).mp (Int.ceil_le.mp hcc.1),
         (le_div_iff₀ hh_pos).mp (Int.le_floor.mp hcc.2)⟩
      have hrect := (mem_rect_param_iff hn ha hx hy vx vy t).mpr hLU
      exact ⟨Finset.mem_Icc.mp (hcov t hrect), hrect⟩
  have hlen : chordLength x1 x2 y1 y2 x y s = max 0 (U - L) :=
    chordLength_eq_max_sub hx hy
  have herr := card_Icc_real_interval_error hh_pos (L := L) (U := U)
  have hdiv : ((S.card : ℝ) / n) - chordLength x1 x2 y1 y2 x y s / a =
      (((Finset.Icc ⌈L / h⌉ ⌊U / h⌋).card : ℝ) - max 0 (U - L) / h) / n := by
    rw [hS_eq, hlen]
    dsimp [h]
    field_simp [hn_pos.ne', ha_pos.ne']
  rw [hdiv, abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right herr hn_pos.le

end IntervalCounting

section EquidistributionBridge

private theorem measurable_clamp (lo hi : ℝ) : Measurable (clamp lo hi) :=
  (measurable_const.max (measurable_const.min measurable_id))

private theorem measurable_upperCut (x1 x2 y1 y2 x y : ℝ) :
    Measurable (upperCut x1 x2 y1 y2 x y) := by
  unfold upperCut
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_clamp _ _).comp (measurable_const.div measurable_id)) ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const)
    ((measurable_clamp _ _).comp (measurable_const.div measurable_id)) measurable_const

private theorem measurable_lowerCut (x1 x2 y1 y2 x y : ℝ) :
    Measurable (lowerCut x1 x2 y1 y2 x y) := by
  unfold lowerCut
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_clamp _ _).comp (measurable_const.div measurable_id)) ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const)
    ((measurable_clamp _ _).comp (measurable_const.div measurable_id)) measurable_const

theorem measurable_chordLength (x1 x2 y1 y2 x y : ℝ) :
    Measurable (chordLength x1 x2 y1 y2 x y) := by
  unfold chordLength
  exact measurable_const.max ((measurable_upperCut x1 x2 y1 y2 x y).sub
    (measurable_lowerCut x1 x2 y1 y2 x y))

theorem intervalIntegrable_piecewise_chord_sq {ι : Type*} (S : Finset ι)
    (x1 x2 y1 y2 : ι → ℝ) (w : ι → ℝ) (x y B : ℝ)
    (hB : 0 ≤ B)
    (hx : ∀ j ∈ S, x1 j ≤ x2 j)
    (hweight : ∀ j ∈ S, |w j| ≤ B)
    (hdisj : ∀ s ∈ Icc (-1 : ℝ) 1,
      (∑ j ∈ S, chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s) ≤ 1) :
    IntervalIntegrable
      (fun s => (∑ j ∈ S, w j * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s) ^ 2)
      volume (-1) 1 := by
  let F : ℝ → ℝ := fun s =>
    (∑ j ∈ S, w j * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s) ^ 2
  have hmeas : Measurable F := by
    refine Measurable.pow_const ?_ 2
    exact Finset.measurable_sum S fun j _ =>
      measurable_const.mul (measurable_chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y)
  have hbound : ∀ s ∈ Ioc (-1 : ℝ) 1, ‖F s‖ ≤ B ^ 2 := by
    intro s hs
    have hs' : s ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self hs
    have hinner : |∑ j ∈ S, w j * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s| ≤ B := by
      calc
        _ ≤ ∑ j ∈ S, |w j * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ S, |w j| * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [abs_mul, abs_of_nonneg (chordLength_bounds (hx j hj)).1]
        _ ≤ ∑ j ∈ S, B * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_right (hweight j hj) (chordLength_bounds (hx j hj)).1
        _ = B * ∑ j ∈ S, chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s := by
          rw [← Finset.mul_sum]
        _ ≤ B * 1 := mul_le_mul_of_nonneg_left (hdisj s hs') hB
        _ = B := mul_one B
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq : (∑ j ∈ S, w j * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s) ^ 2 =
        |∑ j ∈ S, w j * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s| ^ 2 := (sq_abs _).symm
    dsimp only [F]
    rw [hsq]
    exact pow_le_pow_left₀ (abs_nonneg _) hinner 2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hconst : IntegrableOn (fun _ : ℝ => B ^ 2) (Ioc (-1) 1) volume := by
    have hc := (intervalIntegrable_const (c := B ^ 2) (μ := volume) (a := -1) (b := 1)).def'
    simp at hc ⊢
  exact hconst.mono' hmeas.aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioc hbound)

/-- Lemma 3.1(3): Quantitative bridge from the discrete squared chord sum over
primitive directions with A1 < a <= A2 <= n to the continuous Radon integral. -/
theorem radon_discrete_to_continuous_sum {ι : Type*} (S : Finset ι)
    (x1 x2 y1 y2 : ι → ℝ) (w : ι → ℝ) (vx vy : ℤ)
    (n A1 A2 : ℕ) (B : ℝ) (lo hi : ℤ)
    (hn : 0 < n) (hA1 : 1 ≤ A1) (hA12 : A1 ≤ A2) (hA2n : A2 ≤ n) (hB : 0 ≤ B)
    (hx : ∀ j ∈ S, x1 j ≤ x2 j)
    (hy : ∀ j ∈ S, y1 j ≤ y2 j)
    (hw1 : ∀ j ∈ S, x2 j - x1 j ≤ 1)
    (hweight : ∀ j ∈ S, |w j| ≤ B)
    (hdisj : ∀ s ∈ Icc (-1 : ℝ) 1,
      (∑ j ∈ S, chordLength (x1 j) (x2 j) (y1 j) (y2 j) ((vx : ℝ) / n) ((vy : ℝ) / n) s) ≤ 1)
    (hcov : ∀ j ∈ S, ∀ a : ℕ, a ∈ Finset.Ioc A1 A2 → ∀ b : ℤ,
      ∀ t : ℤ,
        (x1 j * n ≤ (vx + t * a : ℤ) ∧ (vx + t * a : ℤ) ≤ x2 j * n ∧
         y1 j * n ≤ (vy + t * b : ℤ) ∧ (vy + t * b : ℤ) ≤ y2 j * n) →
        t ∈ Finset.Icc lo hi) :
    let count := fun j (a : ℕ) (b : ℤ) =>
      ((Finset.Icc lo hi).filter fun t =>
        x1 j * n ≤ (vx + t * a : ℤ) ∧ (vx + t * a : ℤ) ≤ x2 j * n ∧
        y1 j * n ≤ (vy + t * b : ℤ) ∧ (vy + t * b : ℤ) ≤ y2 j * n).card
    let muDisc := fun (a : ℕ) (b : ℤ) => ∑ j ∈ S, w j * ((count j a b : ℝ) / n)
    let F := fun s : ℝ =>
      (∑ j ∈ S, w j * chordLength (x1 j) (x2 j) (y1 j) (y2 j) ((vx : ℝ) / n) ((vy : ℝ) / n) s) ^ 2
    |((1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc A1 A2,
        ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
          (muDisc a b) ^ 2) -
      (3 / Real.pi ^ 2) * Real.log ((A2 : ℝ) / A1) * ∫ s in (-1 : ℝ)..1, F s| ≤
      (18 + 82 * (S.card : ℝ) + (S.card : ℝ) ^ 2) * B ^ 2 := by
  intro count muDisc F
  let x := (vx : ℝ) / n
  let y := (vy : ℝ) / n
  let g : ℝ → ℝ := fun s =>
    ∑ j ∈ S, w j * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s
  have hF_def : F = fun s => (g s) ^ 2 := rfl
  have hg_bound : ∀ s ∈ Icc (-1 : ℝ) 1, |g s| ≤ B := by
    intro s hs
    calc
      |∑ j ∈ S, w j * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s|
          ≤ ∑ j ∈ S, |w j * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ S, |w j| * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [abs_mul, abs_of_nonneg (chordLength_bounds (hx j hj)).1]
      _ ≤ ∑ j ∈ S, B * chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (hweight j hj) (chordLength_bounds (hx j hj)).1
      _ = B * ∑ j ∈ S, chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y s := by
        rw [← Finset.mul_sum]
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (hdisj s hs) hB
      _ = B := mul_one B
  have hF_bound : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ F s ∧ F s ≤ B ^ 2 := by
    intro s hs
    refine ⟨sq_nonneg _, ?_⟩
    rw [hF_def]
    dsimp only
    rw [← sq_abs (g s)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg_bound s hs) 2
  have hF_tv := piecewise_chord_sq_hasTVBound S x1 x2 y1 y2 w x y B hB hx hw1 hweight hdisj
  have hF_int := intervalIntegrable_piecewise_chord_sq S x1 x2 y1 y2 w x y B hB hx hweight hdisj
  have heq_cont := coprime_slope_equidistribution F (B ^ 2) (40 * (S.card : ℝ) * B ^ 2)
    (sq_nonneg B) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg B))
    hF_bound hF_tv hF_int hA1 hA12
  let err : ℝ := (S.card : ℝ) * B / n
  have herr_nn : 0 ≤ err := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (Nat.cast_nonneg _)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpointwise : ∀ a ∈ Finset.Ioc A1 A2, ∀ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter
      (fun b => Nat.Coprime a b.natAbs),
      |(muDisc a b) ^ 2 - (1 / (a : ℝ) ^ 2) * F ((b : ℝ) / a)| ≤
        2 * B / a * err + err ^ 2 := by
    intro a ha b hb
    have ha_pos_nat : 0 < a := lt_of_lt_of_le (Nat.succ_le_iff.mp hA1) (Finset.mem_Ioc.mp ha).1.le
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha_pos_nat
    have hb_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1
    have hs_mem : (b : ℝ) / a ∈ Icc (-1 : ℝ) 1 := by
      have hb1 : (-(a : ℝ)) ≤ b := by exact_mod_cast hb_mem.1.le
      have hb2 : (b : ℝ) ≤ a := by exact_mod_cast hb_mem.2
      exact ⟨(le_div_iff₀ ha_pos).mpr (by linarith), (div_le_iff₀ ha_pos).mpr (by linarith)⟩
    have hdiff : |muDisc a b - g ((b : ℝ) / a) / a| ≤ err := by
      have hterm : muDisc a b - g ((b : ℝ) / a) / a =
          ∑ j ∈ S, w j * (((count j a b : ℝ) / n) -
            chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y ((b : ℝ) / a) / a) := by
        dsimp [muDisc, g]
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hterm]
      calc
        _ ≤ ∑ j ∈ S, |w j * (((count j a b : ℝ) / n) -
              chordLength (x1 j) (x2 j) (y1 j) (y2 j) x y ((b : ℝ) / a) / a)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ S, B * (1 / n) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul]
          exact mul_le_mul (hweight j hj)
            (discrete_chord_card_error hn ha_pos_nat (hx j hj) (hy j hj) vx vy lo hi
              (hcov j hj a ha b))
            (abs_nonneg _) hB
        _ = (S.card : ℝ) * (B * (1 / n)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = err := by dsimp [err]; ring
    have hg_abs := hg_bound ((b : ℝ) / a) hs_mem
    have hsum_abs : |muDisc a b + g ((b : ℝ) / a) / a| ≤ 2 * B / a + err := by
      have h1 : muDisc a b + g ((b : ℝ) / a) / a =
          (muDisc a b - g ((b : ℝ) / a) / a) + 2 * (g ((b : ℝ) / a) / a) := by ring
      rw [h1]
      calc
        _ ≤ |muDisc a b - g ((b : ℝ) / a) / a| + |2 * (g ((b : ℝ) / a) / a)| := abs_add_le _ _
        _ ≤ err + 2 * (B / a) := by
          refine add_le_add hdiff ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_of_pos ha_pos]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg_abs ha_pos.le) (by norm_num)
        _ = 2 * B / a + err := by ring
    have hsq_eq : (muDisc a b) ^ 2 - (1 / (a : ℝ) ^ 2) * F ((b : ℝ) / a) =
        (muDisc a b + g ((b : ℝ) / a) / a) * (muDisc a b - g ((b : ℝ) / a) / a) := by
      dsimp [F]
      ring
    rw [hsq_eq, abs_mul]
    calc
      _ ≤ (2 * B / a + err) * err := mul_le_mul hsum_abs hdiff (abs_nonneg _)
        (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hB) ha_pos.le) herr_nn)
      _ = 2 * B / a * err + err ^ 2 := by ring
  have hdisc_err :
      |((1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc A1 A2,
          ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
            (muDisc a b) ^ 2) -
        ∑ a ∈ Finset.Ioc A1 A2, (1 / (2 * (a : ℝ) ^ 2)) *
          ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
            F ((b : ℝ) / a)| ≤
      (2 * (S.card : ℝ) + (S.card : ℝ) ^ 2) * B ^ 2 := by
    let cop := fun a : ℕ =>
      (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs)
    have hrw :
        ((1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc A1 A2, ∑ b ∈ cop a, (muDisc a b) ^ 2) -
          ∑ a ∈ Finset.Ioc A1 A2, (1 / (2 * (a : ℝ) ^ 2)) * ∑ b ∈ cop a, F ((b : ℝ) / a) =
          (1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc A1 A2, ∑ b ∈ cop a,
            ((muDisc a b) ^ 2 - (1 / (a : ℝ) ^ 2) * F ((b : ℝ) / a)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hrw, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum_le :
        |∑ a ∈ Finset.Ioc A1 A2, ∑ b ∈ cop a,
            ((muDisc a b) ^ 2 - (1 / (a : ℝ) ^ 2) * F ((b : ℝ) / a))| ≤
          ∑ a ∈ Finset.Ioc A1 A2, (2 * (a : ℝ)) * (2 * B / a * err + err ^ 2) := by
      calc
        _ ≤ ∑ a ∈ Finset.Ioc A1 A2, |∑ b ∈ cop a,
              ((muDisc a b) ^ 2 - (1 / (a : ℝ) ^ 2) * F ((b : ℝ) / a))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.Ioc A1 A2, ∑ b ∈ cop a,
              |(muDisc a b) ^ 2 - (1 / (a : ℝ) ^ 2) * F ((b : ℝ) / a)| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.Ioc A1 A2, ∑ _ ∈ cop a, (2 * B / a * err + err ^ 2) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpointwise a ha b hb
        _ = ∑ a ∈ Finset.Ioc A1 A2, ((cop a).card : ℝ) * (2 * B / a * err + err ^ 2) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Finset.Ioc A1 A2, (2 * (a : ℝ)) * (2 * B / a * err + err ^ 2) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha_pos : (0 : ℝ) < a := by exact_mod_cast (hA1.trans (Finset.mem_Ioc.mp ha).1.le)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          · have ha_pos_nat : 1 ≤ a := hA1.trans (Finset.mem_Ioc.mp ha).1.le
            have hcard_le : (cop a).card ≤ 2 * a := by
              have hsub := Finset.card_le_card (Finset.filter_subset
                (fun b => Nat.Coprime a b.natAbs) (Finset.Ioc (-(a : ℤ)) (a : ℤ)))
              have hIoc : (Finset.Ioc (-(a : ℤ)) (a : ℤ)).card = 2 * a := by
                rw [Int.card_Ioc]
                omega
              exact hsub.trans_eq hIoc
            exact_mod_cast hcard_le
    have hinner_le :
        (1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc A1 A2, (2 * (a : ℝ)) * (2 * B / a * err + err ^ 2) ≤
          (2 * (S.card : ℝ) + (S.card : ℝ) ^ 2) * B ^ 2 := by
      have hterm_le : ∀ a ∈ Finset.Ioc A1 A2,
          (1 / 2 : ℝ) * ((2 * (a : ℝ)) * (2 * B / a * err + err ^ 2)) ≤
            2 * B * err + n * err ^ 2 := by
        intro a ha
        have ha_mem := Finset.mem_Ioc.mp ha
        have ha_pos : (0 : ℝ) < a := by exact_mod_cast (hA1.trans ha_mem.1.le)
        have ha_le_n : (a : ℝ) ≤ n := by exact_mod_cast (ha_mem.2.trans hA2n)
        have h1 : (1 / 2 : ℝ) * ((2 * (a : ℝ)) * (2 * B / a * err + err ^ 2)) =
            2 * B * err + (a : ℝ) * err ^ 2 := by
          field_simp [ha_pos.ne']
        rw [h1]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ha_le_n (sq_nonneg err))
      have hcard_ioc : (Finset.Ioc A1 A2).card ≤ n := by
        rw [Nat.card_Ioc]
        omega
      calc
        _ = ∑ a ∈ Finset.Ioc A1 A2, (1 / 2 : ℝ) * ((2 * (a : ℝ)) * (2 * B / a * err + err ^ 2)) := by
          rw [Finset.mul_sum]
        _ ≤ ∑ _ ∈ Finset.Ioc A1 A2, (2 * B * err + n * err ^ 2) :=
          Finset.sum_le_sum hterm_le
        _ = ((Finset.Ioc A1 A2).card : ℝ) * (2 * B * err + n * err ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (2 * B * err + n * err ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ioc)
            (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) herr_nn)
              (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        _ = (2 * (S.card : ℝ) + (S.card : ℝ) ^ 2) * B ^ 2 := by
          dsimp [err]
          field_simp [hn_pos.ne']
    exact (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans hinner_le
  have htri := abs_sub_le
    ((1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc A1 A2,
      ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
        (muDisc a b) ^ 2)
    (∑ a ∈ Finset.Ioc A1 A2, (1 / (2 * (a : ℝ) ^ 2)) *
      ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
        F ((b : ℝ) / a))
    ((3 / Real.pi ^ 2) * Real.log ((A2 : ℝ) / A1) * ∫ s in (-1 : ℝ)..1, F s)
  have heq_cont' :
      18 * B ^ 2 + 2 * (40 * (S.card : ℝ) * B ^ 2) +
        (2 * (S.card : ℝ) + (S.card : ℝ) ^ 2) * B ^ 2 =
      (18 + 82 * (S.card : ℝ) + (S.card : ℝ) ^ 2) * B ^ 2 := by ring
  linarith [htri, hdisc_err, heq_cont, heq_cont']

end EquidistributionBridge

end DiscreteRadonBridge
