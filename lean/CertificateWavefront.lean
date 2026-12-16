import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Set
open scoped BigOperators

namespace CertificateWavefront

noncomputable section

def terms : Fin 14 → ℤ × ℕ × ℕ :=
  ![(9131, 0, 0), (17053, 1, 0), (-6290, 0, 2), (-757, 2, 0), (-11333, 1, 2),
    (3226, 0, 4), (646, 3, 0), (-4592, 2, 2), (-6003, 1, 4), (4163, 4, 0),
    (-321, 0, 6), (8028, 2, 4), (-7833, 3, 2), (2929, 5, 0)]

def coeff (i : Fin 14) : ℝ := (terms i).1 / 10000
def p (i : Fin 14) : ℕ := (terms i).2.1
def q (i : Fin 14) : ℕ := (terms i).2.2

def wave (s d : ℝ) : ℝ := ∑ i : Fin 14, coeff i * (s ^ p i * d ^ q i)

def DS (s d : ℝ) : ℝ := ∑ i : Fin 14, coeff i * ((p i : ℝ) * (s ^ (p i - 1) * d ^ q i))

def DD (s d : ℝ) : ℝ := ∑ i : Fin 14, coeff i * ((q i : ℝ) * (s ^ p i * d ^ (q i - 1)))

def SS (s d : ℝ) : ℝ := ∑ i : Fin 14,
  coeff i * ((p i : ℝ) * ((p i - 1 : ℕ) : ℝ) * (s ^ (p i - 2) * d ^ q i))

def SD (s d : ℝ) : ℝ := ∑ i : Fin 14,
  coeff i * ((p i : ℝ) * (q i : ℝ) * (s ^ (p i - 1) * d ^ (q i - 1)))

def D2 (s d : ℝ) : ℝ := ∑ i : Fin 14,
  coeff i * ((q i : ℝ) * ((q i - 1 : ℕ) : ℝ) * (s ^ p i * d ^ (q i - 2)))

private theorem monomial_abs_le (s d : ℝ) (hs : |s| ≤ 1) (hd : |d| ≤ 1) (m n : ℕ) :
    |s ^ m * d ^ n| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_pow]
  calc
    _ ≤ 1 * |d| ^ n :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg s) hs) (pow_nonneg (abs_nonneg d) _)
    _ ≤ 1 := by simpa using pow_le_one₀ (abs_nonneg d) hd

private theorem weighted_monomial_abs_le (s d c a : ℝ) (m n : ℕ)
    (hs : |s| ≤ 1) (hd : |d| ≤ 1) (ha : 0 ≤ a) : |c * (a * (s ^ m * d ^ n))| ≤ |c| * a := by
  rw [abs_mul, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right ha (monomial_abs_le s d hs hd m n)) (abs_nonneg c)

theorem SS_bound {s d : ℝ} (hs : |s| ≤ 1) (hd : |d| ≤ 1) :
    |SS s d| ≤ 46541 / 2500 := by
  unfold SS
  calc
    _ ≤ ∑ i : Fin 14, |coeff i| * ((p i : ℝ) * ((p i - 1 : ℕ) : ℝ)) :=
      (Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum fun i _ => weighted_monomial_abs_le _ _ _ _ _ _ hs hd (by positivity))
    _ = _ := by norm_num [Fin.sum_univ_succ, coeff, p, terms]

theorem SD_bound {s d : ℝ} (hs : |s| ≤ 1) (hd : |d| ≤ 1) :
    |SD s d| ≤ 44067 / 2500 := by
  unfold SD
  calc
    _ ≤ ∑ i : Fin 14, |coeff i| * ((p i : ℝ) * (q i : ℝ)) :=
      (Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum fun i _ => weighted_monomial_abs_le _ _ _ _ _ _ hs hd (by positivity))
    _ = _ := by norm_num [Fin.sum_univ_succ, coeff, p, q, terms]

theorem D2_bound {s d : ℝ} (hs : |s| ≤ 1) (hd : |d| ≤ 1) :
    |D2 s d| ≤ 27681 / 1000 := by
  unfold D2
  calc
    _ ≤ ∑ i : Fin 14, |coeff i| * ((q i : ℝ) * ((q i - 1 : ℕ) : ℝ)) :=
      (Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum fun i _ => weighted_monomial_abs_le _ _ _ _ _ _ hs hd (by positivity))
    _ = _ := by norm_num [Fin.sum_univ_succ, coeff, q, terms]

private theorem affine_monomial_hasDerivAt (s d u v a t : ℝ) (m n : ℕ) :
    HasDerivAt (fun z : ℝ => a * ((s + u*z)^m * (d + v*z)^n))
      (a * ((m : ℝ) * ((s + u*t)^(m-1) * (d + v*t)^n) * u +
        (n : ℝ) * ((s + u*t)^m * (d + v*t)^(n-1)) * v)) t := by
  have hs : HasDerivAt (fun z : ℝ => s + u*z) u t := by
    simpa using ((hasDerivAt_id t).const_mul u).const_add s
  have hd : HasDerivAt (fun z : ℝ => d + v*z) v t := by
    simpa using ((hasDerivAt_id t).const_mul v).const_add d
  convert ((hs.pow m).mul (hd.pow n)).const_mul a using 1
  simp only [Pi.pow_apply]
  ring

private theorem hasDerivAt_sum_univ {A : Fin 14 → ℝ → ℝ} {B : Fin 14 → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (A i) (B i) t) :
    HasDerivAt (fun z => ∑ i, A i z) (∑ i, B i) t := by
  have he : (∑ i, A i) = fun z => ∑ i, A i z := by
    funext z
    exact Finset.sum_apply z Finset.univ A
  rw [← he]
  exact HasDerivAt.sum (fun i _ => h i)

theorem wave_hasDerivAt (s d u v t : ℝ) :
    HasDerivAt (fun z : ℝ => wave (s+u*z) (d+v*z))
      (DS (s+u*t) (d+v*t) * u + DD (s+u*t) (d+v*t) * v) t := by
  unfold wave DS DD
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply hasDerivAt_sum_univ
  intro i
  convert affine_monomial_hasDerivAt s d u v (coeff i) t (p i) (q i) using 1
  ring

theorem DS_hasDerivAt (s d u v t : ℝ) :
    HasDerivAt (fun z : ℝ => DS (s+u*z) (d+v*z))
      (SS (s+u*t) (d+v*t) * u + SD (s+u*t) (d+v*t) * v) t := by
  unfold DS SS SD
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply hasDerivAt_sum_univ
  intro i
  convert affine_monomial_hasDerivAt s d u v (coeff i * p i) t (p i-1) (q i) using 1
  · funext z
    ring
  · rw [show p i - 1 - 1 = p i - 2 by omega]
    ring

theorem DD_hasDerivAt (s d u v t : ℝ) :
    HasDerivAt (fun z : ℝ => DD (s+u*z) (d+v*z))
      (SD (s+u*t) (d+v*t) * u + D2 (s+u*t) (d+v*t) * v) t := by
  unfold DD SD D2
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply hasDerivAt_sum_univ
  intro i
  convert affine_monomial_hasDerivAt s d u v (coeff i * q i) t (p i) (q i-1) using 1
  · funext z
    ring
  · rw [show q i - 1 - 1 = q i - 2 by omega]
    ring

theorem wave_second_derivative (s d u v t : ℝ) :
    iteratedDeriv 2 (fun z : ℝ => wave (s+u*z) (d+v*z)) t =
      SS (s+u*t) (d+v*t) * u^2 + 2 * SD (s+u*t) (d+v*t) * u * v +
        D2 (s+u*t) (d+v*t) * v^2 := by
  rw [show 2 = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one,
    funext fun z => (wave_hasDerivAt s d u v z).deriv]
  convert (((DS_hasDerivAt s d u v t).mul_const u).add
    ((DD_hasDerivAt s d u v t).mul_const v)).deriv using 1
  ring

private theorem quadratic_bound {a b c u v r : ℝ}
    (ha : |a| ≤ 46541/2500) (hb : |b| ≤ 44067/2500) (hc : |c| ≤ 27681/1000)
    (hu : |u| ≤ 2*r) (hv : |v| ≤ 2*r) (huv : |u| * |v| ≤ 2*r^2) (hr : 0 ≤ r) :
    |a*u^2 + 2*b*u*v + c*v^2| ≤ 256*r^2 := by
  have h2 : (0:ℝ) ≤ 2 := by norm_num
  have h2r : 0 ≤ 2*r := mul_nonneg h2 hr
  have hCoeff : (319621 : ℝ) / 1250 ≤ 256 := by norm_num
  have huu := mul_le_mul hu hu (abs_nonneg u) h2r
  have hvv := mul_le_mul hv hv (abs_nonneg v) h2r
  have hAA := mul_le_mul ha huu (mul_nonneg (abs_nonneg u) (abs_nonneg u))
    (by norm_num : (0:ℝ) ≤ 46541/2500)
  have hBB := mul_le_mul hb huv (mul_nonneg (abs_nonneg u) (abs_nonneg v))
    (by norm_num : (0:ℝ) ≤ 44067/2500)
  have hCC := mul_le_mul hc hvv (mul_nonneg (abs_nonneg v) (abs_nonneg v))
    (by norm_num : (0:ℝ) ≤ 27681/1000)
  calc
    _ ≤ |a*u^2 + 2*b*u*v| + |c*v^2| := abs_add_le _ _
    _ ≤ |a*u^2| + |2*b*u*v| + |c*v^2| :=
      add_le_add (abs_add_le (a*u^2) (2*b*u*v)) (le_refl |c*v^2|)
    _ = |a| * (|u| * |u|) + 2 * (|b| * (|u| * |v|)) + |c| * (|v| * |v|) := by
      simp only [abs_mul, abs_pow, abs_of_nonneg h2]
      ring
    _ ≤ (46541/2500) * (2*r * (2*r)) +
          2 * ((44067/2500) * (2*r^2)) + (27681/1000) * (2*r * (2*r)) :=
      add_le_add (add_le_add hAA (mul_le_mul_of_nonneg_left hBB h2)) hCC
    _ = (319621/1250) * r^2 := by ring
    _ ≤ 256 * r^2 := mul_le_mul_of_nonneg_right hCoeff (sq_nonneg r)

theorem second_derivative_bound {s d u v t r : ℝ}
    (hs : |s + u*t| ≤ 1) (hd : |d + v*t| ≤ 1)
    (hu : |u| ≤ 2*r) (hv : |v| ≤ 2*r) (huv : |u| * |v| ≤ 2*r^2) (hr : 0 ≤ r) :
    |iteratedDeriv 2 (fun z : ℝ => wave (s+u*z) (d+v*z)) t| ≤ 256*r^2 := by
  rw [wave_second_derivative]
  exact quadratic_bound (SS_bound hs hd) (SD_bound hs hd) (D2_bound hs hd) hu hv huv hr

theorem wave_taylor {s d u v r : ℝ}
    (hS : ∀ t ∈ Icc (0:ℝ) 1, |s+u*t| ≤ 1)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, |d+v*t| ≤ 1)
    (hu : |u| ≤ 2*r) (hv : |v| ≤ 2*r) (huv : |u| * |v| ≤ 2*r^2) (hr : 0 ≤ r) :
    |wave (s+u) (d+v) - (wave s d + (DS s d*u + DD s d*v))| ≤ 128*r^2 := by
  let f (z : ℝ) := wave (s+u*z) (d+v*z)
  have hf : ContDiff ℝ 2 f := by dsimp only [f, wave]; fun_prop
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hd : derivWithin f (uIcc 0 1) 0 = DS s d*u + DD s d*v := by
    rw [uIcc_of_le h01.le]
    simpa using (wave_hasDerivAt s d u v 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, h01.le⟩)
  have ht : taylorWithinEval f 1 (uIcc 0 1) 0 1 =
      wave s d + (DS s d*u + DD s d*v) := by
    change taylorWithinEval f (0+1) (uIcc 0 1) 0 1 = _
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hd]
    norm_num [f]
  obtain ⟨t, htmem, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := f) (n := 1) h01.ne hf.contDiffOn
  rw [ht] at h
  rw [uIoo_of_lt h01] at htmem
  have htcc : t ∈ Icc (0:ℝ) 1 := ⟨htmem.1.le, htmem.2.le⟩
  have hb := second_derivative_bound (hS t htcc) (hD t htcc) hu hv huv hr
  norm_num [f] at h
  rw [h, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

def arrival (x y : ℝ) : ℝ := wave (x+y-1) (x-y)

def Tx (x y : ℝ) : ℝ := DS (x+y-1) (x-y) + DD (x+y-1) (x-y)
def Ty (x y : ℝ) : ℝ := DS (x+y-1) (x-y) - DD (x+y-1) (x-y)

def boxRadius (x0 y0 rx ry : ℝ) : ℝ :=
  |Tx x0 y0| * rx + |Ty x0 y0| * ry + 128 * (max rx ry)^2

private theorem affine_mem_unit {a b t : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    a + (b-a)*t ∈ Icc (0:ℝ) 1 := by
  rcases ha with ⟨ha0, ha1⟩
  rcases hb with ⟨hb0, hb1⟩
  rcases ht with ⟨ht0, ht1⟩
  constructor
  · nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ht1), mul_nonneg hb0 ht0]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr ht1),
      mul_nonneg (sub_nonneg.mpr hb1) ht0]

/-- The centered enclosure used for the arrival-time test on verifier boxes. -/
theorem box_enclosure {x0 y0 x y rx ry : ℝ}
    (hx0 : x0 ∈ Icc (0:ℝ) 1) (hy0 : y0 ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hrx : |x-x0| ≤ rx) (hry : |y-y0| ≤ ry) :
    |arrival x y - arrival x0 y0| ≤ boxRadius x0 y0 rx ry := by
  let dx := x-x0
  let dy := y-y0
  let s := x0+y0-1
  let d := x0-y0
  let r := max rx ry
  have hdx : |dx| ≤ r := hrx.trans (le_max_left ..)
  have hdy : |dy| ≤ r := hry.trans (le_max_right ..)
  have hu : |dx+dy| ≤ 2*r := (abs_add_le ..).trans (by linarith)
  have hv : |dx-dy| ≤ 2*r := by
    rw [sub_eq_add_neg]
    exact (abs_add_le ..).trans (by rw [abs_neg]; linarith)
  have hS (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |s+(dx+dy)*t| ≤ 1 := by
    have ⟨hxL, hxU⟩ := affine_mem_unit hx0 hx ht
    have ⟨hyL, hyU⟩ := affine_mem_unit hy0 hy ht
    apply abs_le.mpr
    dsimp only [s, dx, dy]
    exact ⟨by linarith, by linarith⟩
  have hD (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |d+(dx-dy)*t| ≤ 1 := by
    have ⟨hxL, hxU⟩ := affine_mem_unit hx0 hx ht
    have ⟨hyL, hyU⟩ := affine_mem_unit hy0 hy ht
    apply abs_le.mpr
    dsimp only [d, dx, dy]
    exact ⟨by linarith, by linarith⟩
  have hr : 0 ≤ r := (abs_nonneg dx).trans hdx
  have hdx2 : dx^2 ≤ r^2 := by
    rw [← sq_abs dx, pow_two, pow_two]
    exact mul_le_mul hdx hdx (abs_nonneg _) hr
  have hdy2 : dy^2 ≤ r^2 := by
    rw [← sq_abs dy, pow_two, pow_two]
    exact mul_le_mul hdy hdy (abs_nonneg _) hr
  have huv : |dx+dy| * |dx-dy| ≤ 2*r^2 := by
    rw [← abs_mul, show (dx+dy)*(dx-dy) = dx^2-dy^2 by ring]
    apply abs_le.mpr
    exact ⟨by nlinarith only [hdx2, hdy2, sq_nonneg dx, sq_nonneg dy, sq_nonneg r],
      by nlinarith only [hdx2, hdy2, sq_nonneg dx, sq_nonneg dy, sq_nonneg r]⟩
  have h := wave_taylor hS hD hu hv huv hr
  have hs : s + (dx+dy) = x+y-1 := by dsimp [s, dx, dy]; ring
  have hd : d + (dx-dy) = x-y := by dsimp [d, dx, dy]; ring
  rw [hs, hd] at h
  have hlinear : DS s d*(dx+dy) + DD s d*(dx-dy) =
      Tx x0 y0 * dx + Ty x0 y0 * dy := by dsimp [Tx, Ty, s, d]; ring
  rw [hlinear] at h
  let rem := arrival x y - (arrival x0 y0 + (Tx x0 y0 * dx + Ty x0 y0 * dy))
  have hrem : |rem| ≤ 128*r^2 := h
  have he : arrival x y - arrival x0 y0 =
      rem + (Tx x0 y0 * dx + Ty x0 y0 * dy) := by dsimp [rem]; ring
  have hxl : |Tx x0 y0 * dx| ≤ |Tx x0 y0| * rx := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hrx (abs_nonneg _)
  have hyl : |Ty x0 y0 * dy| ≤ |Ty x0 y0| * ry := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hry (abs_nonneg _)
  have hlin := (abs_add_le (Tx x0 y0 * dx) (Ty x0 y0 * dy)).trans (add_le_add hxl hyl)
  rw [he]
  exact (abs_add_le ..).trans (by unfold boxRadius; linarith)

def coeffQ (i : Fin 14) : ℚ := (terms i).1 / 10000

def waveQ (s d : ℚ) : ℚ := ∑ i : Fin 14, coeffQ i * (s ^ p i * d ^ q i)

def DSQ (s d : ℚ) : ℚ :=
  ∑ i : Fin 14, coeffQ i * ((p i : ℚ) * (s ^ (p i - 1) * d ^ q i))

def DDQ (s d : ℚ) : ℚ :=
  ∑ i : Fin 14, coeffQ i * ((q i : ℚ) * (s ^ p i * d ^ (q i - 1)))

theorem waveQ_cast (s d : ℚ) : (waveQ s d : ℝ) = wave s d := by
  unfold waveQ wave coeffQ coeff
  push_cast
  rfl

theorem DSQ_cast (s d : ℚ) : (DSQ s d : ℝ) = DS s d := by
  unfold DSQ DS coeffQ coeff
  push_cast
  rfl

theorem DDQ_cast (s d : ℚ) : (DDQ s d : ℝ) = DD s d := by
  unfold DDQ DD coeffQ coeff
  push_cast
  rfl

structure RationalBox where
  x : ℚ
  y : ℚ
  rx : ℚ
  ry : ℚ

def RationalBox.arrivalCenter (b : RationalBox) : ℚ := waveQ (b.x+b.y-1) (b.x-b.y)

def RationalBox.radius (b : RationalBox) : ℚ :=
  let s := b.x+b.y-1
  let d := b.x-b.y
  |DSQ s d + DDQ s d| * b.rx + |DSQ s d - DDQ s d| * b.ry + 128 * (max b.rx b.ry)^2

def RationalBox.lower (b : RationalBox) : ℚ := b.arrivalCenter - b.radius

def RationalBox.upper (b : RationalBox) : ℚ := b.arrivalCenter + b.radius

def RationalBox.Covers (b : RationalBox) (x y : ℝ) : Prop :=
  (b.x : ℝ) ∈ Icc (0:ℝ) 1 ∧ (b.y : ℝ) ∈ Icc (0:ℝ) 1 ∧
    x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧
    |x-(b.x : ℝ)| ≤ (b.rx : ℝ) ∧ |y-(b.y : ℝ)| ≤ (b.ry : ℝ)

theorem arrivalCenter_cast (b : RationalBox) :
    (b.arrivalCenter : ℝ) = arrival b.x b.y := by
  unfold RationalBox.arrivalCenter arrival
  rw [waveQ_cast]
  push_cast
  rfl

theorem radius_cast (b : RationalBox) : (b.radius : ℝ) = boxRadius b.x b.y b.rx b.ry := by
  unfold RationalBox.radius boxRadius Tx Ty
  dsimp only
  push_cast
  simp only [DSQ_cast, DDQ_cast, Rat.cast_add, Rat.cast_sub, Rat.cast_one]

theorem rational_enclosure {b : RationalBox} {x y : ℝ} (h : b.Covers x y) :
    (b.lower : ℝ) ≤ arrival x y ∧ arrival x y ≤ (b.upper : ℝ) := by
  rcases h with ⟨hx0, hy0, hx, hy, hrx, hry⟩
  have hend := abs_le.mp (box_enclosure hx0 hy0 hx hy hrx hry)
  unfold RationalBox.lower RationalBox.upper
  simp only [Rat.cast_sub, Rat.cast_add, radius_cast, arrivalCenter_cast]
  constructor
  · linarith only [hend.1]
  · linarith only [hend.2]

/-- A cell containing an active point survives the exact rational arrival-time mask. -/
theorem active_implies_mask {cell leaf : RationalBox} {x y X Y : ℝ}
    (hc : cell.Covers x y) (hl : leaf.Covers X Y) (ha : arrival x y ≤ arrival X Y) :
    cell.lower ≤ leaf.upper := by
  exact_mod_cast (rational_enclosure hc).1.trans (ha.trans (rational_enclosure hl).2)

/-- The wavefront is symmetric under exchanging planar coordinates. -/
theorem arrival_symmetric (x y : ℝ) : arrival x y = arrival y x := by
  have hs : x + y - 1 = y + x - 1 := by ring
  have hd : x - y = -(y-x) := by ring
  have even_q (i : Fin 14) : Even (q i) := by
    fin_cases i <;> decide
  unfold arrival wave
  apply Finset.sum_congr rfl
  intro i _
  rw [hs, hd, (even_q i).neg_pow]

end

end CertificateWavefront





