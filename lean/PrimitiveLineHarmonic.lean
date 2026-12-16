import PrimitiveLineDivisors
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds

namespace PrimitiveLineHarmonic

open GridLineSupports PrimitiveLineDivisors
open scoped BigOperators

def step (direction : Point) : ℤ := max |direction.1| |direction.2|

def distance (p q : Point) : ℤ := max |q.1 - p.1| |q.2 - p.2|

/-- For either nonconstant coordinate, its values embed the allowed parameters
in the corresponding grid interval. -/
theorem grid_parameters_card_le (base direction : Point) (s : Finset ℤ) (n : ℕ)
    (ha : 0 < step direction)
    (hGrid : ∀ k ∈ s, let p := pointAt base direction k
      0 ≤ p.1 ∧ p.1 < (n : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (n : ℤ)) :
    s.card ≤ n := by
  have hBound (b a : ℤ) (hNonzero : a ≠ 0)
      (hCoord : ∀ k ∈ s, 0 ≤ b + k * a ∧ b + k * a < (n : ℤ)) : s.card ≤ n := by
    let coord (k : ℤ) := b + k * a
    have hInj : Set.InjOn coord s := by
      intro k _ j _ hEq
      have hMul : (k - j) * a = 0 := by
        unfold coord at hEq
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_right hNonzero)
    have hImage : s.image coord ⊆ Finset.Ico (0 : ℤ) n := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Ico.mpr (hCoord k hk)
    calc
      s.card = (s.image coord).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ (Finset.Ico (0 : ℤ) n).card := Finset.card_le_card hImage
      _ = n := by rw [Int.card_Ico, sub_zero, Int.toNat_natCast]
  by_cases hx : direction.1 = 0
  · have hy : direction.2 ≠ 0 := by
      intro h
      simp [step, hx, h] at ha
    exact hBound base.2 direction.2 hy (fun k hk => (hGrid k hk).2.2)
  · exact hBound base.1 direction.1 hx (fun k hk => ⟨(hGrid k hk).1, (hGrid k hk).2.1⟩)

theorem distance_pointAt (base direction : Point) (k j : ℤ) :
    distance (pointAt base direction k) (pointAt base direction j) =
      |j - k| * step direction := by
  unfold distance step pointAt
  dsimp
  have h₁ : base.1 + j * direction.1 - (base.1 + k * direction.1) =
      (j - k) * direction.1 := by ring
  have h₂ : base.2 + j * direction.2 - (base.2 + k * direction.2) =
      (j - k) * direction.2 := by ring
  rw [h₁, h₂, abs_mul, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg _)]

theorem distance_le_via (w p q : Point) :
    distance p q ≤ distance w p + distance w q := by
  unfold distance
  apply max_le
  · calc
      |q.1 - p.1| = |(q.1 - w.1) - (p.1 - w.1)| := by congr 1; ring
      _ ≤ |q.1 - w.1| + |p.1 - w.1| := abs_sub _ _
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _) |>.trans_eq (add_comm _ _)
  · calc
      |q.2 - p.2| = |(q.2 - w.2) - (p.2 - w.2)| := by congr 1; ring
      _ ≤ |q.2 - w.2| + |p.2 - w.2| := abs_sub _ _
      _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _) |>.trans_eq (add_comm _ _)

theorem parameter_gap_of_gcd_eq (base direction w : Point) {k j : ℤ} {g : ℕ}
    (hPrimitive : Int.gcd direction.1 direction.2 = 1)
    (hk : displacementGCD w (pointAt base direction k) = g)
    (hj : displacementGCD w (pointAt base direction j) = g)
    (hkj : k < j) :
    (g : ℤ) ≤ j - k := by
  have hkx := Int.gcd_dvd_left ((pointAt base direction k).1 - w.1)
    ((pointAt base direction k).2 - w.2)
  have hky := Int.gcd_dvd_right ((pointAt base direction k).1 - w.1)
    ((pointAt base direction k).2 - w.2)
  have hjx := Int.gcd_dvd_left ((pointAt base direction j).1 - w.1)
    ((pointAt base direction j).2 - w.2)
  have hjy := Int.gcd_dvd_right ((pointAt base direction j).1 - w.1)
    ((pointAt base direction j).2 - w.2)
  change (displacementGCD w (pointAt base direction k) : ℤ) ∣ _ at hkx hky
  change (displacementGCD w (pointAt base direction j) : ℤ) ∣ _ at hjx hjy
  rw [hk] at hkx hky
  rw [hj] at hjx hjy
  exact Int.le_of_dvd (sub_pos.mpr hkj)
    (dvd_parameter_difference base direction w hPrimitive hjx hjy hkx hky)

/-- Each step in the sorted gcd class advances by at least `g`.
The bound also holds when the class has gaps or arbitrary endpoints. -/
theorem ranked_parameter_gap (base direction w : Point) (s : Finset ℤ) (g : ℕ)
    (hPrimitive : Int.gcd direction.1 direction.2 = 1)
    (hClass : ∀ k ∈ s, displacementGCD w (pointAt base direction k) = g)
    (i j : Fin s.card) (hij : i ≤ j) :
    (g : ℤ) * ((j.val : ℤ) - i.val) ≤
      s.orderEmbOfFin rfl j - s.orderEmbOfFin rfl i := by
  let e := s.orderEmbOfFin rfl
  have go (d : ℕ) (hd : i.val + d < s.card) :
      (g : ℤ) * d ≤ e ⟨i.val + d, hd⟩ - e i := by
    induction d with
    | zero =>
      simp
    | succ d ih =>
      have hd' : i.val + d < s.card := by omega
      have hRank : (⟨i.val + d, hd'⟩ : Fin s.card) < ⟨i.val + (d + 1), hd⟩ := by
        change i.val + d < i.val + (d + 1)
        omega
      have hGap := parameter_gap_of_gcd_eq base direction w hPrimitive
        (hClass _ (s.orderEmbOfFin_mem rfl ⟨i.val + d, hd'⟩))
        (hClass _ (s.orderEmbOfFin_mem rfl ⟨i.val + (d + 1), hd⟩))
        (e.strictMono hRank)
      push_cast
      linarith [ih hd']
  have hIndex : i.val + (j.val - i.val) = j.val :=
    Nat.add_sub_of_le hij
  have hp : i.val + (j.val - i.val) < s.card := by rw [hIndex]; exact j.isLt
  have hs := go (j.val - i.val) hp
  rw [show (⟨i.val + (j.val - i.val), hp⟩ : Fin s.card) = j from Fin.ext hIndex,
    Nat.cast_sub hij] at hs
  exact hs

/-- At distance `|j-i|` in the sorted class from a closest point, the
sup distance is at least half the distance forced by the rank gap. -/
theorem distance_bound_at_rank (base direction w : Point) (s : Finset ℤ) (g : ℕ)
    (hPrimitive : Int.gcd direction.1 direction.2 = 1)
    (hClass : ∀ k ∈ s, displacementGCD w (pointAt base direction k) = g)
    (i j : Fin s.card)
    (hNearest : distance w (pointAt base direction (s.orderEmbOfFin rfl i)) ≤
      distance w (pointAt base direction (s.orderEmbOfFin rfl j))) :
    (g : ℤ) * |(j.val : ℤ) - i.val| * step direction ≤
      2 * distance w (pointAt base direction (s.orderEmbOfFin rfl j)) := by
  let e := s.orderEmbOfFin rfl
  have hStep : 0 ≤ step direction :=
    (abs_nonneg _).trans (le_max_left _ _)
  have hGap : (g : ℤ) * |(j.val : ℤ) - i.val| ≤ |e j - e i| := by
    rcases le_total i j with hij | hji
    · have hv : (i.val : ℤ) ≤ j.val := by exact_mod_cast hij
      rw [abs_of_nonneg (sub_nonneg.mpr hv),
        abs_of_nonneg (sub_nonneg.mpr (e.monotone hij))]
      exact ranked_parameter_gap base direction w s g hPrimitive hClass i j hij
    · have hv : (j.val : ℤ) ≤ i.val := by exact_mod_cast hji
      rw [abs_sub_comm (j.val : ℤ) i.val, abs_sub_comm (e j) (e i),
        abs_of_nonneg (sub_nonneg.mpr hv),
        abs_of_nonneg (sub_nonneg.mpr (e.monotone hji))]
      exact ranked_parameter_gap base direction w s g hPrimitive hClass j i hji
  calc
    _ ≤ |e j - e i| * step direction := mul_le_mul_of_nonneg_right hGap hStep
    _ = distance (pointAt base direction (e i)) (pointAt base direction (e j)) :=
      (distance_pointAt base direction (e i) (e j)).symm
    _ ≤ distance w (pointAt base direction (e i)) +
        distance w (pointAt base direction (e j)) :=
      distance_le_via w _ _
    _ ≤ _ := by linarith

/-- A finite sum with one exceptional term has two harmonic tails,
one for each side of the distinguished rank. -/
theorem sum_rank_harmonic {m n : ℕ} (hmn : m ≤ n) (center : Fin m)
    (weight : Fin m → ℝ) {a C : ℝ} (ha : 0 < a)
    (hCenter : weight center ≤ C)
    (hL : ∀ j : Fin m, j < center → weight j ≤ 2 / (a * (center.val - j.val : ℕ)))
    (hR : ∀ j : Fin m, center < j → weight j ≤ 2 / (a * (j.val - center.val : ℕ))) :
    ∑ j, weight j ≤ C + (4 / a) * (harmonic n : ℝ) := by
  classical
  let other := (Finset.univ : Finset (Fin m)).erase center
  let L := other.filter (· < center)
  let R := other.filter (fun j => ¬j < center)
  let bound : ℕ → ℝ := fun r => 2 / (a * (r + 1 : ℕ))
  have hPos (r : ℕ) : 0 ≤ bound r := by dsimp [bound]; positivity
  have hLJ (j : Fin m) (hj : j ∈ L) : j.val < center.val :=
    (Finset.mem_filter.mp hj).2
  have hRJ (j : Fin m) (hj' : j ∈ R) : center.val < j.val := by
    obtain ⟨hj, hjRank⟩ := Finset.mem_filter.mp hj'
    exact lt_of_le_of_ne (le_of_not_gt hjRank)
      (fun heq => (Finset.mem_erase.mp hj).1 (Fin.ext heq.symm))
  have hLeft : ∑ j ∈ L, weight j ≤ ∑ r ∈ Finset.range n, bound r := by
    apply Finset.sum_le_sum_of_injOn (fun j => center.val - j.val - 1)
    · intro j hj k hk hjk
      apply Fin.ext
      have hj' := hLJ j hj
      have hk' := hLJ k hk
      change center.val - j.val - 1 = center.val - k.val - 1 at hjk
      omega
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      have hj' := hLJ j hj
      have hc := center.isLt
      exact Finset.mem_range.mpr (by omega)
    · intro j hj
      have hj' := hLJ j hj
      have heq : center.val - j.val - 1 + 1 = center.val - j.val := by omega
      simpa only [bound, heq] using hL j hj'
    · exact fun _ _ _ => hPos _
  have hRight : ∑ j ∈ R, weight j ≤ ∑ r ∈ Finset.range n, bound r := by
    apply Finset.sum_le_sum_of_injOn (fun j => j.val - center.val - 1)
    · intro j hj k hk hjk
      apply Fin.ext
      have hj' := hRJ j hj
      have hk' := hRJ k hk
      change j.val - center.val - 1 = k.val - center.val - 1 at hjk
      omega
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      have hj' := hRJ j hj
      have hc := j.isLt
      exact Finset.mem_range.mpr (by omega)
    · intro j hj
      have hj' := hRJ j hj
      have heq : j.val - center.val - 1 + 1 = j.val - center.val := by omega
      simpa only [bound, heq] using hR j hj'
    · exact fun _ _ _ => hPos _
  have hSplit : ∑ j, weight j = (∑ j ∈ L, weight j) + (∑ j ∈ R, weight j) +
      weight center := by
    rw [Finset.sum_filter_add_sum_filter_not other (· < center)]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ center)).symm
  have hHarm : ∑ r ∈ Finset.range n, bound r = (2 / a) * (harmonic n : ℝ) := by
    rw [harmonic, Rat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    simp [bound, div_eq_mul_inv, mul_left_comm]
    exact mul_comm _ _
  rw [hSplit]
  rw [hHarm] at hLeft hRight
  simp only [div_eq_mul_inv] at hLeft hRight ⊢
  linarith

/-- The reciprocal primitive step is the displacement gcd divided by
the sup distance. -/
noncomputable def reciprocalStep (w p : Point) : ℝ :=
  (displacementGCD w p : ℝ) / (distance w p : ℝ)

theorem distance_ge_displacementGCD {w p : Point} (hwp : w ≠ p) :
    (displacementGCD w p : ℤ) ≤ distance w p := by
  by_cases hx : p.1 = w.1
  · have hy : p.2 ≠ w.2 := fun hy => hwp (Prod.ext hx.symm hy.symm)
    have hPos : 0 < |p.2 - w.2| := abs_pos.mpr (sub_ne_zero.mpr hy)
    have hDvd := Int.gcd_dvd_right (p.1 - w.1) (p.2 - w.2)
    have hAbs := (dvd_abs _ _).mpr hDvd
    exact (Int.le_of_dvd hPos hAbs).trans (le_max_right _ _)
  · have hPos : 0 < |p.1 - w.1| := abs_pos.mpr (sub_ne_zero.mpr hx)
    have hDvd := Int.gcd_dvd_left (p.1 - w.1) (p.2 - w.2)
    have hAbs := (dvd_abs _ _).mpr hDvd
    exact (Int.le_of_dvd hPos hAbs).trans (le_max_left _ _)

/-- A nonempty gcd class has the asserted harmonic bound, with any valid
bound on the weight at its closest point. This covers the full sum and the
large-step sub-sum by taking the parameter finset of each sum. -/
theorem gcd_class_sum_le (base direction w : Point) (s : Finset ℤ) (g n : ℕ)
    (hmn : s.card ≤ n) (hPrimitive : Int.gcd direction.1 direction.2 = 1)
    (hClass : ∀ k ∈ s, displacementGCD w (pointAt base direction k) = g)
    (hg : 0 < g) (ha : 0 < step direction)
    (center : Fin s.card)
    (hNearest : ∀ j : Fin s.card,
      distance w (pointAt base direction (s.orderEmbOfFin rfl center)) ≤
      distance w (pointAt base direction (s.orderEmbOfFin rfl j)))
    {C : ℝ}
    (hCenter : reciprocalStep w (pointAt base direction (s.orderEmbOfFin rfl center)) ≤ C) :
    (∑ k ∈ s, reciprocalStep w (pointAt base direction k)) ≤
      C + (4 / (step direction : ℝ)) * (1 + Real.log n) := by
  classical
  let e := s.orderEmbOfFin rfl
  let p (j : Fin s.card) := pointAt base direction (e j)
  let weight (j : Fin s.card) := reciprocalStep w (p j)
  have hWeight (j : Fin s.card) :
      weight j = (g : ℝ) / (distance w (p j) : ℝ) := by
    unfold weight reciprocalStep
    rw [show displacementGCD w (p j) = g from
      hClass _ (s.orderEmbOfFin_mem rfl j)]
  have hDistance (j : Fin s.card) :
      (g : ℝ) * |(j.val : ℝ) - center.val| * (step direction : ℝ) ≤
        2 * (distance w (p j) : ℝ) := by
    exact_mod_cast distance_bound_at_rank base direction w s g hPrimitive hClass center j (hNearest j)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have ha' : (0 : ℝ) < step direction := by exact_mod_cast ha
  have hTail (j : Fin s.card) (r : ℕ) (hr : 0 < r)
      (hrEq : |(j.val : ℝ) - center.val| = r) :
      weight j ≤ 2 / ((step direction : ℝ) * r) := by
    have hRank := hDistance j
    rw [hrEq] at hRank
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hProd : 0 < (g : ℝ) * r * (step direction : ℝ) := by positivity
    have hD : (0 : ℝ) < distance w (p j) := by linarith
    rw [hWeight, div_le_div_iff₀ hD (mul_pos ha' hr')]
    convert hRank using 1 <;> ring
  have hSum := sum_rank_harmonic hmn center weight ha' hCenter
    (fun j hj => hTail j (center.val - j.val) (Nat.sub_pos_of_lt hj) (by
      rw [Nat.cast_sub hj.le, abs_sub_comm, abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast hj.le)))
    (fun j hj => hTail j (j.val - center.val) (Nat.sub_pos_of_lt hj) (by
      rw [Nat.cast_sub hj.le, abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast hj.le)))
  have hReindex : (∑ j, weight j) = ∑ k ∈ s, reciprocalStep w (pointAt base direction k) := by
    unfold weight p
    calc
      _ = ∑ k ∈ Finset.univ.image e, reciprocalStep w (pointAt base direction k) :=
        (Finset.sum_image e.injective.injOn).symm
      _ = _ := by rw [show Finset.univ.image e = s from Finset.image_orderEmbOfFin_univ s rfl]
  rw [← hReindex]
  have hScale : 0 ≤ (4 : ℝ) / (step direction : ℝ) := div_nonneg (by norm_num) ha'.le
  exact hSum.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (harmonic_le_one_add_log n) hScale) C)

theorem gcd_class_sum_le_of_weight_le (base direction w : Point) (s : Finset ℤ) (g n : ℕ)
    (hn : 1 ≤ n) (hmn : s.card ≤ n)
    (hPrimitive : Int.gcd direction.1 direction.2 = 1)
    (hClass : ∀ k ∈ s, displacementGCD w (pointAt base direction k) = g)
    (hOffLine : detFromLine base direction w ≠ 0)
    (ha : 0 < step direction) {C : ℝ} (hC : 0 ≤ C)
    (hCaps : ∀ k ∈ s, reciprocalStep w (pointAt base direction k) ≤ C) :
    (∑ k ∈ s, reciprocalStep w (pointAt base direction k)) ≤
      C + (4 / (step direction : ℝ)) * (1 + Real.log n) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.sum_empty]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ha' : (0 : ℝ) < step direction := by exact_mod_cast ha
    have hLog := Real.log_nonneg hn'
    positivity
  have hg : 0 < g := by
    obtain ⟨k, hk⟩ := hs
    have hDvd := displacementGCD_dvd_det base direction w k
    rw [hClass k hk] at hDvd
    by_contra! h
    have : g = 0 := by omega
    simp [this, hOffLine] at hDvd
  let e := s.orderEmbOfFin rfl
  let dist (j : Fin s.card) := distance w (pointAt base direction (e j))
  let image := (Finset.univ : Finset (Fin s.card)).image dist
  have hImage : image.Nonempty := by
    let j : Fin s.card := ⟨0, Finset.card_pos.mpr hs⟩
    exact ⟨dist j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨center, _, hCenter⟩ := Finset.mem_image.mp (Finset.min'_mem image hImage)
  have hNearest (j : Fin s.card) : dist center ≤ dist j := by
    rw [hCenter]
    exact Finset.min'_le image _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  exact gcd_class_sum_le base direction w s g n hmn hPrimitive hClass hg ha center
    hNearest (hCaps _ (s.orderEmbOfFin_mem rfl center))

theorem reciprocalStep_le_one_of_offline (base direction w : Point) (k : ℤ)
    (hOffLine : detFromLine base direction w ≠ 0) :
    reciprocalStep w (pointAt base direction k) ≤ 1 := by
  have hDifferent : w ≠ pointAt base direction k := by
    intro heq
    apply hOffLine
    rw [← detFromLine_pointAt base direction w k, ← heq]
    simp [detFromLine]
  have hDist : 0 < distance w (pointAt base direction k) := by
    unfold distance
    by_cases hx : (pointAt base direction k).1 = w.1
    · have hy : (pointAt base direction k).2 ≠ w.2 :=
        fun h => hDifferent (Prod.ext hx.symm h.symm)
      exact (abs_pos.mpr (sub_ne_zero.mpr hy)).trans_le (le_max_right _ _)
    · exact (abs_pos.mpr (sub_ne_zero.mpr hx)).trans_le (le_max_left _ _)
  have hDist' : (0 : ℝ) < distance w (pointAt base direction k) := by
    exact_mod_cast hDist
  rw [reciprocalStep, div_le_iff₀ hDist', one_mul]
  exact_mod_cast distance_ge_displacementGCD hDifferent

theorem gcd_class_full_sum_le (base direction w : Point) (s : Finset ℤ) (g n : ℕ)
    (hn : 1 ≤ n) (hmn : s.card ≤ n)
    (hPrimitive : Int.gcd direction.1 direction.2 = 1)
    (hClass : ∀ k ∈ s, displacementGCD w (pointAt base direction k) = g)
    (hOffLine : detFromLine base direction w ≠ 0)
    (ha : 0 < step direction) :
    (∑ k ∈ s, reciprocalStep w (pointAt base direction k)) ≤
      1 + (4 / (step direction : ℝ)) * (1 + Real.log n) :=
  gcd_class_sum_le_of_weight_le base direction w s g n hn hmn hPrimitive
    hClass hOffLine ha zero_le_one
    (fun k _ => reciprocalStep_le_one_of_offline base direction w k hOffLine)

/-- Sum over all displacement gcd classes using only divisors of the line
determinant. An arbitrary cap on the individual weights accommodates the
large-step sub-sum as well as the full sum. -/
theorem divisor_weighted_sum_le (base direction w : Point) (s : Finset ℤ) (n : ℕ)
    (hn : 1 ≤ n) (hmn : s.card ≤ n)
    (hPrimitive : Int.gcd direction.1 direction.2 = 1)
    (hOffLine : detFromLine base direction w ≠ 0)
    (ha : 0 < step direction) {C : ℝ} (hC : 0 ≤ C)
    (hCaps : ∀ k ∈ s, reciprocalStep w (pointAt base direction k) ≤ C) :
    (∑ k ∈ s, reciprocalStep w (pointAt base direction k)) ≤
      ((detFromLine base direction w).natAbs.divisors.card : ℝ) *
        (C + (4 / (step direction : ℝ)) * (1 + Real.log n)) := by
  let gcdClass (k : ℤ) := displacementGCD w (pointAt base direction k)
  let divisors := (detFromLine base direction w).natAbs.divisors
  let weight (k : ℤ) := reciprocalStep w (pointAt base direction k)
  have hMap (k : ℤ) (_ : k ∈ s) : gcdClass k ∈ divisors := by
    exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (displacementGCD_dvd_det base direction w k),
      fun h => hOffLine (Int.natAbs_eq_zero.mp h)⟩
  change (∑ k ∈ s, weight k) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hMap weight]
  calc
    _ ≤ ∑ _ ∈ divisors, (C + 4 / (step direction : ℝ) * (1 + Real.log n)) := by
      apply Finset.sum_le_sum
      intro g _
      exact gcd_class_sum_le_of_weight_le base direction w (s.filter (fun k => gcdClass k = g))
        g n hn ((Finset.card_filter_le _ _).trans hmn) hPrimitive
        (fun k hk => (Finset.mem_filter.mp hk).2) hOffLine ha hC
        (fun k hk => hCaps k (Finset.mem_filter.mp hk).1)
    _ = _ := by simp [divisors, mul_add]

theorem divisor_full_sum_le (base direction w : Point) (s : Finset ℤ) (n : ℕ)
    (hn : 1 ≤ n) (hmn : s.card ≤ n)
    (hPrimitive : Int.gcd direction.1 direction.2 = 1)
    (hOffLine : detFromLine base direction w ≠ 0)
    (ha : 0 < step direction) :
    (∑ k ∈ s, reciprocalStep w (pointAt base direction k)) ≤
      ((detFromLine base direction w).natAbs.divisors.card : ℝ) *
        (1 + (4 / (step direction : ℝ)) * (1 + Real.log n)) :=
  divisor_weighted_sum_le base direction w s n hn hmn hPrimitive hOffLine ha zero_le_one
    (fun k _ => reciprocalStep_le_one_of_offline base direction w k hOffLine)

/-- Large primitive steps have reciprocal weight at most the reciprocal
step of the original line. This is part (2)'s filtered sum with the sharper
constant 5 in place of 6. -/
theorem divisor_large_step_sum_le (base direction w : Point) (s : Finset ℤ) (n : ℕ)
    (hn : 1 ≤ n) (hmn : s.card ≤ n)
    (hPrimitive : Int.gcd direction.1 direction.2 = 1)
    (hOffLine : detFromLine base direction w ≠ 0)
    (ha : 0 < step direction) :
    (∑ k ∈ s.filter (fun k => reciprocalStep w (pointAt base direction k) ≤
      1 / (step direction : ℝ)), reciprocalStep w (pointAt base direction k)) ≤
      ((detFromLine base direction w).natAbs.divisors.card : ℝ) *
        ((5 + 4 * Real.log n) / (step direction : ℝ)) := by
  have ha' : (0 : ℝ) < step direction := by exact_mod_cast ha
  let keep (k : ℤ) := reciprocalStep w (pointAt base direction k) ≤ 1 / (step direction : ℝ)
  have hSum := divisor_weighted_sum_le base direction w (s.filter keep) n hn
    ((Finset.card_filter_le _ _).trans hmn) hPrimitive hOffLine ha
    (div_nonneg zero_le_one ha'.le) (fun k hk => (Finset.mem_filter.mp hk).2)
  have hConst : 1 / (step direction : ℝ) + 4 / (step direction : ℝ) * (1 + Real.log n) =
      (5 + 4 * Real.log n) / (step direction : ℝ) := by
    simp only [div_eq_mul_inv]
    ring
  rwa [hConst] at hSum

/-- The hitting-set cardinality is bounded by the sum of the lengths of
the lines witnessing membership, with the per-line grid bound as input. -/
theorem hitting_set_card_le (grid : Finset Point) (base direction w : Point)
    (s : Finset ℤ) (n : ℕ)
    (hLine : ∀ k ∈ s,
      ((grid.filter fun x => x ≠ w ∧ det w (pointAt base direction k) x = 0).card : ℝ) ≤
        2 * n * reciprocalStep w (pointAt base direction k)) :
    ((s.biUnion fun k =>
        grid.filter fun x => x ≠ w ∧ det w (pointAt base direction k) x = 0).card : ℝ) ≤
      2 * n * ∑ k ∈ s, reciprocalStep w (pointAt base direction k) := by
  calc
    _ ≤ ∑ k ∈ s,
        ((grid.filter fun x => x ≠ w ∧ det w (pointAt base direction k) x = 0).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ k ∈ s, 2 * n * reciprocalStep w (pointAt base direction k) := Finset.sum_le_sum hLine
    _ = _ := (Finset.mul_sum ..).symm

end PrimitiveLineHarmonic
