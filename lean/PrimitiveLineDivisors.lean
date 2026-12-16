import GridLineSupports
import Mathlib.Data.Int.GCD

/-! Divisor and residue-class reductions in Lemma 2.3. The harmonic bound
for the weighted lattice points on each residue class is a separate step. -/

namespace PrimitiveLineDivisors

open GridLineSupports

def pointAt (base direction : Point) (k : ℤ) : Point :=
  (base.1 + k * direction.1, base.2 + k * direction.2)

def displacementGCD (x y : Point) : ℕ := Int.gcd (y.1 - x.1) (y.2 - x.2)

def detFromLine (base direction w : Point) : ℤ :=
  direction.1 * (w.2 - base.2) - direction.2 * (w.1 - base.1)

theorem detFromLine_pointAt (base direction w : Point) (k : ℤ) :
    detFromLine (pointAt base direction k) direction w = detFromLine base direction w := by
  unfold detFromLine pointAt
  dsimp
  ring

/-- The gcd of the displacement from `w` to any point of the line divides
the same signed determinant. Integer divisibility handles negative determinants. -/
theorem displacementGCD_dvd_det (base direction w : Point) (k : ℤ) :
    (displacementGCD w (pointAt base direction k) : ℤ) ∣ detFromLine base direction w := by
  rw [← detFromLine_pointAt base direction w k]
  unfold detFromLine displacementGCD
  have h₁ := Int.gcd_dvd_left ((pointAt base direction k).1 - w.1)
    ((pointAt base direction k).2 - w.2)
  have h₂ := Int.gcd_dvd_right ((pointAt base direction k).1 - w.1)
    ((pointAt base direction k).2 - w.2)
  have hneg₁ := dvd_neg.mpr h₁
  have hneg₂ := dvd_neg.mpr h₂
  rw [neg_sub] at hneg₁ hneg₂
  exact dvd_sub (dvd_mul_of_dvd_right hneg₂ _) (dvd_mul_of_dvd_right hneg₁ _)

/-- Two integer parameters admitting the same displacement divisor
belong to one residue class when the direction is primitive. -/
theorem dvd_parameter_difference (base direction w : Point) {k j g : ℤ}
    (hPrimitive : Int.gcd direction.1 direction.2 = 1)
    (hkx : g ∣ (pointAt base direction k).1 - w.1)
    (hky : g ∣ (pointAt base direction k).2 - w.2)
    (hjx : g ∣ (pointAt base direction j).1 - w.1)
    (hjy : g ∣ (pointAt base direction j).2 - w.2) :
    g ∣ k - j := by
  have hx := dvd_sub hkx hjx
  have hy := dvd_sub hky hjy
  change g ∣ (base.1 + k * direction.1 - w.1) -
    (base.1 + j * direction.1 - w.1) at hx
  change g ∣ (base.2 + k * direction.2 - w.2) -
    (base.2 + j * direction.2 - w.2) at hy
  rw [show (base.1 + k * direction.1 - w.1) -
    (base.1 + j * direction.1 - w.1) = (k - j) * direction.1 by ring] at hx
  rw [show (base.2 + k * direction.2 - w.2) -
    (base.2 + j * direction.2 - w.2) = (k - j) * direction.2 by ring] at hy
  have hBezout := Int.gcd_eq_gcd_ab direction.1 direction.2
  rw [hPrimitive] at hBezout
  conv_lhs at hBezout => norm_num
  have hsum := dvd_add
    (dvd_mul_of_dvd_left hx (Int.gcdA direction.1 direction.2))
    (dvd_mul_of_dvd_left hy (Int.gcdB direction.1 direction.2))
  rw [mul_assoc, mul_assoc, ← mul_add, ← hBezout, mul_one] at hsum
  exact hsum

end PrimitiveLineDivisors
