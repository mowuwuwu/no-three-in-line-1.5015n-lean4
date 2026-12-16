import CertificateChordIntegral

/-! Computable rational (`ℚ`) counterpart of `CertificateChordIntegral.chord_bin_cap_of_strips`.
Proves exact cast equality `(ratBinCap ... : ℝ) = stripCapSum ...`, reducing per-leaf
quadrature verification (`ratScore ≤ 249 / 250`) to decidable rational arithmetic. -/

open Set Finset MeasureTheory
open CertificateWavefront CertificateChordTube CertificateGridMask
open CertificateSlopeQuadrature CertificateLeafAlphaBridge CertificateChordIntegral

namespace CertificateRationalVerifier

def ratMidpoint (K k : ℕ) : ℚ :=
  -1 + (2 * (k : ℚ) + 1) / (K : ℚ)

def ratLine (cx cy slope u : ℚ) : ℚ :=
  cy + slope * (u - cx)

def ratEpsilon (cx slope L R h ds : ℚ) : ℚ :=
  h + |slope| * h + ds * (max |L - cx| |R - cx| + h)

def ratCrossing (z slope : ℚ) : ℚ :=
  min 1 (max 0 (((⌊z⌋ : ℚ) + 1 - z) / slope))

def ratMaxRows (M : ℕ) (keep : ℤ → Bool) (rho : ℤ → ℕ) (lo hi : ℤ) : ℚ :=
  ((((Finset.Icc (max 0 lo) (min ((M : ℤ) - 1) hi)).filter
    fun i => keep i = true).sup rho : ℕ) : ℚ)

def ratStripCap (M K k : ℕ) (a : ℤ) (cx cy h : ℚ) (keep : ℤ → Bool) (rho : ℤ → ℕ) : ℚ :=
  let s0 := ratMidpoint K k
  let ds : ℚ := 1 / (K : ℚ)
  let Y := min (ratLine cx cy s0 (a : ℚ)) (ratLine cx cy s0 ((a : ℚ) + 1))
  let e := ratEpsilon cx s0 (a : ℚ) ((a : ℚ) + 1) h ds
  let zlo := Y - e
  let zhi := Y + e
  let ca := ratCrossing zlo |s0|
  let cb := ratCrossing zhi |s0|
  min ca cb * ratMaxRows M keep rho ⌊zlo⌋ ⌊zhi⌋ +
  (max ca cb - min ca cb) *
    (if ca ≤ cb then ratMaxRows M keep rho (⌊zlo⌋ + 1) ⌊zhi⌋
     else ratMaxRows M keep rho ⌊zlo⌋ (⌊zhi⌋ + 1)) +
  (1 - max ca cb) * ratMaxRows M keep rho (⌊zlo⌋ + 1) (⌊zhi⌋ + 1)

def ratBinCap (M K k : ℕ) (cx cy h : ℚ) (keep : ℕ → ℤ → Bool) (rho : ℕ → ℤ → ℕ) : ℚ :=
  (1 / (M : ℚ)) * ∑ a ∈ Finset.range M, ratStripCap M K k (a : ℤ) cx cy h (keep a) (rho a)

theorem ratMidpoint_cast (K k : ℕ) :
    (ratMidpoint K k : ℝ) = CertificateSlopeQuadrature.midpoint K k := by
  unfold ratMidpoint CertificateSlopeQuadrature.midpoint
  push_cast
  rfl

theorem ratLine_cast (cx cy slope u : ℚ) :
    (ratLine cx cy slope u : ℝ) = CertificateChordTube.line (cx : ℝ) (cy : ℝ) (slope : ℝ) (u : ℝ) := by
  unfold ratLine CertificateChordTube.line
  push_cast
  rfl

theorem ratEpsilon_cast (cx slope L R h ds : ℚ) :
    (ratEpsilon cx slope L R h ds : ℝ) =
      CertificateChordTube.epsilon (cx : ℝ) (slope : ℝ) (L : ℝ) (R : ℝ) (h : ℝ) (ds : ℝ) := by
  unfold ratEpsilon CertificateChordTube.epsilon
  push_cast
  rfl

theorem ratCrossing_cast (z slope : ℚ) :
    (ratCrossing z slope : ℝ) = CertificateChordTube.crossing (z : ℝ) (slope : ℝ) := by
  unfold ratCrossing CertificateChordTube.crossing
  push_cast
  rw [Rat.floor_cast]

theorem ratMaxRows_cast (M : ℕ) (keep : ℤ → Bool) (rho : ℤ → ℕ) (lo hi : ℤ) :
    (ratMaxRows M keep rho lo hi : ℝ) =
      (↑(((Finset.Icc (max 0 lo) (min ((M : ℤ) - 1) hi)).filter
        fun i => keep i = true).sup rho) : ℝ) := by
  unfold ratMaxRows
  simp only [Rat.cast_natCast]

theorem ratStripCap_cast (M K k : ℕ) (a : ℤ) (cx cy h : ℚ) (keep : ℤ → Bool) (rho : ℤ → ℕ) :
    (ratStripCap M K k a cx cy h keep rho : ℝ) =
      let s0 := CertificateSlopeQuadrature.midpoint K k
      let ds := (1 : ℝ) / (K : ℝ)
      let Y := min (line (cx : ℝ) (cy : ℝ) s0 (a : ℝ)) (line (cx : ℝ) (cy : ℝ) s0 ((a : ℝ) + 1))
      let e := epsilon (cx : ℝ) s0 (a : ℝ) ((a : ℝ) + 1) (h : ℝ) ds
      let zlo := Y - e
      let zhi := Y + e
      let ca := crossing zlo |s0|
      let cb := crossing zhi |s0|
      let maxRows (lo hi : ℤ) : ℝ :=
        (↑(((Finset.Icc (max 0 lo) (min ((M : ℤ) - 1) hi)).filter
          fun i => keep i = true).sup rho) : ℝ)
      min ca cb * maxRows ⌊zlo⌋ ⌊zhi⌋ +
      (max ca cb - min ca cb) *
        (if ca ≤ cb then maxRows (⌊zlo⌋ + 1) ⌊zhi⌋ else maxRows ⌊zlo⌋ (⌊zhi⌋ + 1)) +
      (1 - max ca cb) * maxRows (⌊zlo⌋ + 1) (⌊zhi⌋ + 1) := by
  unfold ratStripCap
  dsimp only
  have hs0 : (ratMidpoint K k : ℝ) = CertificateSlopeQuadrature.midpoint K k := ratMidpoint_cast K k
  have hY : ((min (ratLine cx cy (ratMidpoint K k) (a : ℚ))
      (ratLine cx cy (ratMidpoint K k) ((a : ℚ) + 1)) : ℚ) : ℝ) =
      min (line (cx : ℝ) (cy : ℝ) (CertificateSlopeQuadrature.midpoint K k) (a : ℝ))
        (line (cx : ℝ) (cy : ℝ) (CertificateSlopeQuadrature.midpoint K k) ((a : ℝ) + 1)) := by
    rw [Rat.cast_min, ratLine_cast, ratLine_cast, hs0]
    push_cast
    rfl
  have he : (ratEpsilon cx (ratMidpoint K k) (a : ℚ) ((a : ℚ) + 1) h (1 / (K : ℚ)) : ℝ) =
      epsilon (cx : ℝ) (CertificateSlopeQuadrature.midpoint K k) (a : ℝ) ((a : ℝ) + 1)
        (h : ℝ) ((1 : ℝ) / (K : ℝ)) := by
    rw [ratEpsilon_cast, hs0]
    push_cast
    rfl
  have hzlo : ((min (ratLine cx cy (ratMidpoint K k) (a : ℚ))
      (ratLine cx cy (ratMidpoint K k) ((a : ℚ) + 1)) -
      ratEpsilon cx (ratMidpoint K k) (a : ℚ) ((a : ℚ) + 1) h (1 / (K : ℚ)) : ℚ) : ℝ) =
      min (line (cx : ℝ) (cy : ℝ) (CertificateSlopeQuadrature.midpoint K k) (a : ℝ))
        (line (cx : ℝ) (cy : ℝ) (CertificateSlopeQuadrature.midpoint K k) ((a : ℝ) + 1)) -
      epsilon (cx : ℝ) (CertificateSlopeQuadrature.midpoint K k) (a : ℝ) ((a : ℝ) + 1)
        (h : ℝ) ((1 : ℝ) / (K : ℝ)) := by
    rw [Rat.cast_sub, hY, he]
  have hzhi : ((min (ratLine cx cy (ratMidpoint K k) (a : ℚ))
      (ratLine cx cy (ratMidpoint K k) ((a : ℚ) + 1)) +
      ratEpsilon cx (ratMidpoint K k) (a : ℚ) ((a : ℚ) + 1) h (1 / (K : ℚ)) : ℚ) : ℝ) =
      min (line (cx : ℝ) (cy : ℝ) (CertificateSlopeQuadrature.midpoint K k) (a : ℝ))
        (line (cx : ℝ) (cy : ℝ) (CertificateSlopeQuadrature.midpoint K k) ((a : ℝ) + 1)) +
      epsilon (cx : ℝ) (CertificateSlopeQuadrature.midpoint K k) (a : ℝ) ((a : ℝ) + 1)
        (h : ℝ) ((1 : ℝ) / (K : ℝ)) := by
    rw [Rat.cast_add, hY, he]
  let YQ := min (ratLine cx cy (ratMidpoint K k) (a : ℚ))
    (ratLine cx cy (ratMidpoint K k) ((a : ℚ) + 1))
  let eQ := ratEpsilon cx (ratMidpoint K k) (a : ℚ) ((a : ℚ) + 1) h (1 / (K : ℚ))
  have hfl_lo : ⌊YQ - eQ⌋ = ⌊((YQ - eQ : ℚ) : ℝ)⌋ := (Rat.floor_cast (YQ - eQ)).symm
  have hfl_hi : ⌊YQ + eQ⌋ = ⌊((YQ + eQ : ℚ) : ℝ)⌋ := (Rat.floor_cast (YQ + eQ)).symm
  have hcmp : (ratCrossing (YQ - eQ) |ratMidpoint K k| ≤ ratCrossing (YQ + eQ) |ratMidpoint K k|) ↔
      (crossing ((YQ - eQ : ℚ) : ℝ) |CertificateSlopeQuadrature.midpoint K k| ≤
       crossing ((YQ + eQ : ℚ) : ℝ) |CertificateSlopeQuadrature.midpoint K k|) := by
    rw [← Rat.cast_le (K := ℝ), ratCrossing_cast, ratCrossing_cast, Rat.cast_abs, hs0]
  dsimp only [YQ, eQ] at hfl_lo hfl_hi hcmp
  rw [hzlo, hzhi] at hcmp
  by_cases hcond :
      ratCrossing (min (ratLine cx cy (ratMidpoint K k) (a : ℚ))
          (ratLine cx cy (ratMidpoint K k) ((a : ℚ) + 1)) -
        ratEpsilon cx (ratMidpoint K k) (a : ℚ) ((a : ℚ) + 1) h (1 / (K : ℚ))) |ratMidpoint K k| ≤
      ratCrossing (min (ratLine cx cy (ratMidpoint K k) (a : ℚ))
          (ratLine cx cy (ratMidpoint K k) ((a : ℚ) + 1)) +
        ratEpsilon cx (ratMidpoint K k) (a : ℚ) ((a : ℚ) + 1) h (1 / (K : ℚ))) |ratMidpoint K k|
  · have hcondR := hcmp.mp hcond
    simp only [hcond, ↓reduceIte, hcondR]
    push_cast
    simp only [ratCrossing_cast, Rat.cast_abs, ratMaxRows_cast, hs0, hfl_lo, hfl_hi, hzlo, hzhi]
  · have hcondR : ¬ _ := fun h => hcond (hcmp.mpr h)
    simp only [hcond, ↓reduceIte, hcondR]
    push_cast
    simp only [ratCrossing_cast, Rat.cast_abs, ratMaxRows_cast, hs0, hfl_lo, hfl_hi, hzlo, hzhi]

/-- Rational bin-cap soundness: the computable `ratBinCap` on `ℚ` dominates the
continuous `[0, 1]` strip integral sum across the entire slope bin `Ioo (edge K k) (edge K (k + 1))`. -/
theorem strip_sum_le_ratBinCap {M K k : ℕ} (hM : 0 < M)
    {cx cy h : ℚ} {x y s : ℝ}
    (keep : ℕ → ℤ → Bool) (rho : ℕ → ℤ → ℕ)
    (hx : |x - (cx : ℝ)| ≤ (h : ℝ)) (hy : |y - (cy : ℝ)| ≤ (h : ℝ))
    (hsBin : s ∈ Ioo (edge K k) (edge K (k + 1)))
    (hs0_pos : 0 < |CertificateSlopeQuadrature.midpoint K k|)
    (hs0_le : |CertificateSlopeQuadrature.midpoint K k| ≤ 1)
    (hf : ∀ a ∈ Finset.range M, IntervalIntegrable (fun u =>
      (maskedDensity M (keep a) (rho a) (line x y s u) : ℝ)) volume (a : ℝ) ((a : ℝ) + 1)) :
    (1 / (M : ℝ)) * ∑ a ∈ Finset.range M,
        (∫ u in (a : ℝ)..(a : ℝ) + 1,
          (maskedDensity M (keep a) (rho a) (line x y s u) : ℝ)) ≤
      (ratBinCap M K k cx cy h keep rho : ℝ) := by
  have hbase := chord_bin_cap_of_strips hM keep rho hx hy hsBin hs0_pos hs0_le hf
  refine hbase.trans_eq ?_
  unfold ratBinCap
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simpa [Int.cast_natCast] using (ratStripCap_cast M K k (a : ℤ) cx cy h (keep a) (rho a)).symm

end CertificateRationalVerifier
