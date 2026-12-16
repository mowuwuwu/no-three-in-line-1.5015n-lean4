import CertificateLeafAlphaBridge

/-! B01 continuous chord-strip integral bound:
Connects `CertificateChordTube.oriented_integral`, `oriented_tube_bounds`, and
`integral_le_moving_tube` with `CertificateSlopeQuadrature.midpoint_radius`
to bound the continuous masked-density integral over one unit grid strip `[a, a+1]`
across an entire slope bin `Ioo (edge K k) (edge K (k+1))`. -/

open Set Finset MeasureTheory
open CertificateWavefront CertificateChordTube CertificateGridMask CertificateSlopeQuadrature

namespace CertificateChordIntegral

/-- Over a single unit strip `u ∈ [a, a + 1]`, for any point `(x, y)` in a box
`(cx ± h, cy ± h)` and any slope `s` in bin `k` (`|s - s0| ≤ 1/K` with `s0 = midpoint K k ≠ 0`,
`|s0| ≤ 1`), the integral of `maskedDensity M keep rho (line x y s u)` is bounded
by the exact three-piece moving-tube formula of `CertificateChordTube.integral_le_moving_tube`. -/
theorem strip_integral_le_moving_tube {M K k : ℕ} {a : ℤ}
    {cx cy x y s : ℝ} {h : ℝ}
    (keep : ℤ → Bool) (rho : ℤ → ℕ)
    (hx : |x - cx| ≤ h) (hy : |y - cy| ≤ h)
    (hsBin : s ∈ Ioo (edge K k) (edge K (k + 1)))
    (hs0_pos : 0 < |midpoint K k|) (hs0_le : |midpoint K k| ≤ 1)
    (hf : IntervalIntegrable (fun u =>
      (maskedDensity M keep rho (line x y s u) : ℝ)) volume (a : ℝ) ((a : ℝ) + 1)) :
    let s0 := midpoint K k
    let ds := (1 : ℝ) / (K : ℝ)
    let Y := min (line cx cy s0 (a : ℝ)) (line cx cy s0 ((a : ℝ) + 1))
    let e := epsilon cx s0 (a : ℝ) ((a : ℝ) + 1) h ds
    let zlo := Y - e
    let zhi := Y + e
    let ca := crossing zlo |s0|
    let cb := crossing zhi |s0|
    let maxRows (lo hi : ℤ) : ℝ :=
      (↑(((Finset.Icc (max 0 lo) (min ((M : ℤ) - 1) hi)).filter
        fun i => keep i = true).sup rho) : ℝ)
    (∫ u in (a : ℝ)..(a : ℝ) + 1,
      (maskedDensity M keep rho (line x y s u) : ℝ)) ≤
      min ca cb * maxRows ⌊zlo⌋ ⌊zhi⌋ +
      (max ca cb - min ca cb) *
        (if ca ≤ cb then maxRows (⌊zlo⌋ + 1) ⌊zhi⌋ else maxRows ⌊zlo⌋ (⌊zhi⌋ + 1)) +
      (1 - max ca cb) * maxRows (⌊zlo⌋ + 1) (⌊zhi⌋ + 1) := by
  intro s0 ds Y e zlo zhi ca cb maxRows
  have hs_dev : |s - s0| ≤ ds := midpoint_radius hsBin.1.le hsBin.2.le
  rw [← oriented_integral (fun u => (maskedDensity M keep rho (line x y s u) : ℝ)) (a : ℝ) s0]
  have hf' : IntervalIntegrable
      (fun t => (maskedDensity M keep rho (line x y s (stripPoint (a : ℝ) s0 t)) : ℝ))
      volume 0 1 := by
    by_cases hsign : 0 ≤ s0
    · have h1 : (fun t => (maskedDensity M keep rho (line x y s (stripPoint (a : ℝ) s0 t)) : ℝ)) =
          fun t => (maskedDensity M keep rho (line x y s ((a : ℝ) + t)) : ℝ) := by
        funext t
        simp [stripPoint, hsign]
      rw [h1]
      simpa [add_zero] using hf.comp_add_left (a : ℝ)
    · have h1 : (fun t => (maskedDensity M keep rho (line x y s (stripPoint (a : ℝ) s0 t)) : ℝ)) =
          fun t => (maskedDensity M keep rho (line x y s (((a : ℝ) + 1) - t)) : ℝ) := by
        funext t
        simp [stripPoint, hsign]
      rw [h1]
      have h2 := (hf.comp_sub_left ((a : ℝ) + 1)).symm
      simpa [sub_zero, show (a : ℝ) + 1 - 1 = (a : ℝ) by ring] using h2
  have hv : ∀ t ∈ Ioo (0 : ℝ) 1,
      zlo + |s0| * t ≤ line x y s (stripPoint (a : ℝ) s0 t) ∧
        line x y s (stripPoint (a : ℝ) s0 t) ≤ zhi + |s0| * t := by
    intro t ht
    exact oriented_tube_bounds hx hy hs_dev ⟨ht.1.le, ht.2.le⟩
  exact integral_le_moving_tube keep rho hs0_pos hs0_le hv hf'

/-- Sum `strip_integral_le_moving_tube` over all `M` grid columns `a ∈ range M`
and divide by `M` to get the full `[0, 1]` chord integral upper bound on slope bin `k`. -/
theorem chord_bin_cap_of_strips {M K k : ℕ} (_hM : 0 < M)
    {cx cy x y s h : ℝ}
    (keep : ℕ → ℤ → Bool) (rho : ℕ → ℤ → ℕ)
    (hx : |x - cx| ≤ h) (hy : |y - cy| ≤ h)
    (hsBin : s ∈ Ioo (edge K k) (edge K (k + 1)))
    (hs0_pos : 0 < |midpoint K k|) (hs0_le : |midpoint K k| ≤ 1)
    (hf : ∀ a ∈ Finset.range M, IntervalIntegrable (fun u =>
      (maskedDensity M (keep a) (rho a) (line x y s u) : ℝ)) volume (a : ℝ) ((a : ℝ) + 1)) :
    let s0 := midpoint K k
    let ds := (1 : ℝ) / (K : ℝ)
    let stripCap (a : ℕ) : ℝ :=
      let Y := min (line cx cy s0 (a : ℝ)) (line cx cy s0 ((a : ℝ) + 1))
      let e := epsilon cx s0 (a : ℝ) ((a : ℝ) + 1) h ds
      let zlo := Y - e
      let zhi := Y + e
      let ca := crossing zlo |s0|
      let cb := crossing zhi |s0|
      let maxRows (lo hi : ℤ) : ℝ :=
        (↑(((Finset.Icc (max 0 lo) (min ((M : ℤ) - 1) hi)).filter
          fun i => keep a i = true).sup (rho a)) : ℝ)
      min ca cb * maxRows ⌊zlo⌋ ⌊zhi⌋ +
      (max ca cb - min ca cb) *
        (if ca ≤ cb then maxRows (⌊zlo⌋ + 1) ⌊zhi⌋ else maxRows ⌊zlo⌋ (⌊zhi⌋ + 1)) +
      (1 - max ca cb) * maxRows (⌊zlo⌋ + 1) (⌊zhi⌋ + 1)
    (1 / (M : ℝ)) * ∑ a ∈ Finset.range M,
        (∫ u in (a : ℝ)..(a : ℝ) + 1,
          (maskedDensity M (keep a) (rho a) (line x y s u) : ℝ)) ≤
      (1 / (M : ℝ)) * ∑ a ∈ Finset.range M, stripCap a := by
  intro s0 ds stripCap
  apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (Nat.cast_nonneg M))
  refine Finset.sum_le_sum fun a ha => ?_
  simpa only [s0, ds, stripCap, Int.cast_natCast] using
    strip_integral_le_moving_tube (M := M) (K := K) (k := k) (a := (a : ℤ))
      (keep a) (rho a) hx hy hsBin hs0_pos hs0_le (hf a ha)

end CertificateChordIntegral
