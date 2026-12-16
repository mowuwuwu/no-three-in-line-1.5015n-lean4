import Mathlib

namespace GridLineSupports

abbrev Point := ℤ × ℤ

/-- The signed determinant of the two displacement vectors with origin `w`. -/
def det (w v z : Point) : ℤ :=
  (v.1 - w.1) * (z.2 - w.2) - (v.2 - w.2) * (z.1 - w.1)

/-- If `z` is off the line through `w, v`, the two lines meet only at `w`. -/
theorem eq_center_of_det_eq_zero {w v z x : Point}
    (hDirections : det w v z ≠ 0)
    (hOnFirst : det w v x = 0) (hOnSecond : det w z x = 0) :
    x = w := by
  have hx : (x.1 - w.1) * det w v z = 0 := by
    calc
      _ = (z.1 - w.1) * det w v x - (v.1 - w.1) * det w z x := by
        unfold det
        ring
      _ = 0 := by simp [hOnFirst, hOnSecond]
  have hy : (x.2 - w.2) * det w v z = 0 := by
    calc
      _ = (z.2 - w.2) * det w v x - (v.2 - w.2) * det w z x := by
        unfold det
        ring
      _ = 0 := by simp [hOnFirst, hOnSecond]
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hDirections))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hDirections))

/-- The candidate supports for the two endpoint sums in the variance estimate. -/
def firstSupport (A : Finset Point) (w v : Point) : Finset Point :=
  A.filter fun x => x ≠ w ∧ det w v x = 0

def secondSupport (A : Finset Point) (w z : Point) : Finset Point :=
  A.filter fun x => x ≠ w ∧ x ≠ z ∧ det w z x = 0

theorem disjoint_supports (A : Finset Point) {w v z : Point}
    (hDirections : det w v z ≠ 0) :
    Disjoint (firstSupport A w v) (secondSupport A w z) := by
  apply Finset.disjoint_left.mpr
  intro x hxFirst hxSecond
  have hxFirst' := (Finset.mem_filter.mp hxFirst).2
  have hxSecond' := (Finset.mem_filter.mp hxSecond).2
  exact hxFirst'.1 (eq_center_of_det_eq_zero hDirections hxFirst'.2 hxSecond'.2.2)

end GridLineSupports
