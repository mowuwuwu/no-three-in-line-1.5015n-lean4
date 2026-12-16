import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Set MeasureTheory

namespace CertificateChordTube

def line (cx cy slope u : ℝ) : ℝ := cy + slope * (u-cx)

def epsilon (cx slope L R h ds : ℝ) : ℝ :=
  h + |slope| * h + ds * (max |L-cx| |R-cx| + h)

def lower (cx cy slope L R h ds : ℝ) : ℝ :=
  min (line cx cy slope L) (line cx cy slope R) - epsilon cx slope L R h ds

def upper (cx cy slope L R h ds : ℝ) : ℝ :=
  max (line cx cy slope L) (line cx cy slope R) + epsilon cx slope L R h ds

private theorem abs_strip_distance {u cx L R : ℝ} (hL : L ≤ u) (hR : u ≤ R) :
    |u-cx| ≤ max |L-cx| |R-cx| := by
  apply abs_le.mpr
  have hl := (abs_le.mp (le_max_left |L-cx| |R-cx|)).1
  have hr := (abs_le.mp (le_max_right |L-cx| |R-cx|)).2
  exact ⟨by linarith only [hL, hl], by linarith only [hR, hr]⟩

/-- The whole line through a point in the leaf stays in the verifier's chord tube. -/
theorem deviation_le {cx cy x y s s0 u L R h ds : ℝ}
    (hx : |x-cx| ≤ h) (hy : |y-cy| ≤ h) (hs : |s-s0| ≤ ds)
    (hL : L ≤ u) (hR : u ≤ R) :
    |line x y s u - line cx cy s0 u| ≤ epsilon cx s0 L R h ds := by
  have hds : 0 ≤ ds := (abs_nonneg _).trans hs
  have hu : |u-x| ≤ max |L-cx| |R-cx| + h := by
    rw [show u-x = (u-cx)-(x-cx) by ring, sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (abs_strip_distance hL hR) hx)
  have h1 : |-(s0*(x-cx))| ≤ |s0| * h := by
    rw [abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h2 : |(s-s0)*(u-x)| ≤ ds * (max |L-cx| |R-cx| + h) := by
    rw [abs_mul]
    exact mul_le_mul hs hu (abs_nonneg _) hds
  have he : line x y s u - line cx cy s0 u =
      ((y-cy) + (-(s0*(x-cx)))) + (s-s0)*(u-x) := by unfold line; ring
  rw [he]
  unfold epsilon
  calc
    _ ≤ |(y-cy) + (-(s0*(x-cx)))| + |(s-s0)*(u-x)| := abs_add_le _ _
    _ ≤ (|y-cy| + |-(s0*(x-cx))|) + |(s-s0)*(u-x)| :=
      add_le_add (abs_add_le (y-cy) (-(s0*(x-cx)))) (le_refl |(s-s0)*(u-x)|)
    _ ≤ _ := add_le_add (add_le_add hy h1) h2

private theorem nominal_between {cx cy s u L R : ℝ} (hL : L ≤ u) (hR : u ≤ R) :
    min (line cx cy s L) (line cx cy s R) ≤ line cx cy s u ∧
      line cx cy s u ≤ max (line cx cy s L) (line cx cy s R) := by
  rcases le_total 0 s with h | h
  · have hl := add_le_add (le_refl cy) (mul_le_mul_of_nonneg_left (sub_le_sub_right hL cx) h)
    have hr := add_le_add (le_refl cy) (mul_le_mul_of_nonneg_left (sub_le_sub_right hR cx) h)
    exact ⟨(min_le_left ..).trans hl, hr.trans (le_max_right ..)⟩
  · have hl := add_le_add (le_refl cy) (mul_le_mul_of_nonpos_left (sub_le_sub_right hR cx) h)
    have hr := add_le_add (le_refl cy) (mul_le_mul_of_nonpos_left (sub_le_sub_right hL cx) h)
    exact ⟨(min_le_right ..).trans hl, hr.trans (le_max_left ..)⟩

theorem tube_enclosure {cx cy x y s s0 u L R h ds : ℝ}
    (hx : |x-cx| ≤ h) (hy : |y-cy| ≤ h) (hs : |s-s0| ≤ ds)
    (hL : L ≤ u) (hR : u ≤ R) :
    lower cx cy s0 L R h ds ≤ line x y s u ∧ line x y s u ≤ upper cx cy s0 L R h ds := by
  have hn := nominal_between (cx := cx) (cy := cy) (s := s0) hL hR
  have he := abs_le.mp (deviation_le hx hy hs hL hR)
  unfold lower upper
  exact ⟨by linarith only [hn.1, he.1], by linarith only [hn.2, he.2]⟩

/-- Intersect the floor-enclosed tube with the indices of the finite grid. -/
noncomputable def candidateRows (M : ℕ) (lo hi : ℝ) : Finset ℤ :=
  Finset.Icc (max 0 ⌊lo⌋) (min ((M : ℤ)-1) ⌊hi⌋)

theorem row_mem_candidates {M : ℕ} {lo hi v : ℝ}
    (hlo : lo ≤ v) (hhi : v ≤ hi) (h0 : 0 ≤ v) (hM : v < M) :
    ⌊v⌋ ∈ candidateRows M lo hi := by
  have hl : (0 : ℤ) ≤ ⌊v⌋ := Int.floor_nonneg.mpr h0
  have hu : ⌊v⌋ ≤ (M : ℤ)-1 := by
    have hf : ⌊v⌋ < (M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hM)
    omega
  apply Finset.mem_Icc.mpr
  exact ⟨max_le hl (Int.floor_mono hlo), le_min hu (Int.floor_mono hhi)⟩

theorem chord_row_mem_candidates {M : ℕ} {cx cy x y s s0 u L R h ds : ℝ}
    (hx : |x-cx| ≤ h) (hy : |y-cy| ≤ h) (hs : |s-s0| ≤ ds)
    (hL : L ≤ u) (hR : u ≤ R)
    (h0 : 0 ≤ line x y s u) (hM : line x y s u < M) :
    ⌊line x y s u⌋ ∈ candidateRows M (lower cx cy s0 L R h ds) (upper cx cy s0 L R h ds) := by
  have he := tube_enclosure hx hy hs hL hR
  exact row_mem_candidates he.1 he.2 h0 hM

/-- The same enclosure on a refined strip, after changing units by SUB. -/
theorem chord_refined_row_mem_candidates {M : ℕ} {S cx cy x y s s0 u L R h ds : ℝ}
    (hS : 0 ≤ S) (hx : |x-cx| ≤ h) (hy : |y-cy| ≤ h) (hs : |s-s0| ≤ ds)
    (hL : L ≤ u) (hR : u ≤ R)
    (h0 : 0 ≤ S * line x y s u) (hM : S * line x y s u < M) :
    ⌊S * line x y s u⌋ ∈ candidateRows M
      (S * lower cx cy s0 L R h ds) (S * upper cx cy s0 L R h ds) := by
  have he := tube_enclosure hx hy hs hL hR
  exact row_mem_candidates (mul_le_mul_of_nonneg_left he.1 hS)
    (mul_le_mul_of_nonneg_left he.2 hS) h0 hM

/-- A cell row retained by the arrival-time mask is bounded by the computed candidate maximum. -/
theorem candidate_density_le {rows : Finset ℤ} {keep : ℤ → Bool} {rho : ℤ → ℕ}
    {j : ℤ} (hj : j ∈ rows) (hk : keep j = true) :
    rho j ≤ (rows.filter fun i => keep i = true).sup rho :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨hj, hk⟩)

/-- Parameterized chord density when rows outside the domain or mask have density zero. -/
noncomputable def maskedDensity (M : ℕ) (keep : ℤ → Bool) (rho : ℤ → ℕ) (v : ℝ) : ℕ :=
  if 0 ≤ v ∧ v < M ∧ keep ⌊v⌋ = true then rho ⌊v⌋ else 0

theorem masked_chord_density_le {M : ℕ} (keep : ℤ → Bool) (rho : ℤ → ℕ)
    {cx cy x y s s0 u L R h ds : ℝ}
    (hx : |x-cx| ≤ h) (hy : |y-cy| ≤ h) (hs : |s-s0| ≤ ds)
    (hL : L ≤ u) (hR : u ≤ R) :
    maskedDensity M keep rho (line x y s u) ≤
      ((candidateRows M (lower cx cy s0 L R h ds) (upper cx cy s0 L R h ds)).filter
        fun i => keep i = true).sup rho := by
  unfold maskedDensity
  split
  · rename_i hc
    exact candidate_density_le (chord_row_mem_candidates hx hy hs hL hR hc.1 hc.2.1) hc.2.2
  · exact Nat.zero_le _

/-- A pointwise bound by a candidate maximum gives the corresponding strip-integral bound. -/
theorem integral_le_strip_max {L R c : ℝ} {f : ℝ → ℝ} (hLR : L ≤ R)
    (hf : IntervalIntegrable f volume L R) (hbound : ∀ u ∈ Ioo L R, f u ≤ c) :
    (∫ u in L..R, f u) ≤ (R-L)*c := by
  calc
    _ ≤ ∫ _ in L..R, c := intervalIntegral.integral_mono_on_of_le_Ioo hLR hf
      intervalIntegrable_const hbound
    _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]

/-- Time until an endpoint of a translated unit-length tube crosses the next grid line. -/
noncomputable def crossing (z slope : ℝ) : ℝ := min 1 (max 0 (((⌊z⌋ : ℝ)+1-z)/slope))

private theorem crossing_pos_num (z : ℝ) {slope : ℝ} (hs : 0 < slope) :
    0 ≤ ((⌊z⌋ : ℝ)+1-z)/slope :=
  div_nonneg (sub_nonneg.mpr (Int.lt_floor_add_one z).le) hs.le

theorem crossing_mem_unit (z slope : ℝ) : crossing z slope ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

theorem floor_before_crossing {z slope t : ℝ} (hs : 0 < slope)
    (ht0 : 0 ≤ t) (ht : t < crossing z slope) :
    ⌊z+slope*t⌋ = ⌊z⌋ := by
  have hraw : t < ((⌊z⌋ : ℝ)+1-z)/slope := by
    unfold crossing at ht
    rw [max_eq_right (crossing_pos_num z hs)] at ht
    exact ht.trans_le (min_le_right ..)
  have htime := (lt_div_iff₀ hs).mp hraw
  apply Int.floor_eq_iff.mpr
  exact ⟨by linarith only [Int.floor_le z, mul_nonneg hs.le ht0], by linarith only [htime]⟩

theorem floor_after_crossing {z slope t : ℝ} (hs : 0 < slope) (hs1 : slope ≤ 1)
    (ht1 : t < 1) (ht : crossing z slope ≤ t) :
    ⌊z+slope*t⌋ = ⌊z⌋+1 := by
  have hraw : ((⌊z⌋ : ℝ)+1-z)/slope ≤ t := by
    unfold crossing at ht
    rw [max_eq_right (crossing_pos_num z hs)] at ht
    exact (min_le_iff.mp ht).resolve_left (not_le.mpr ht1)
  have htime := (div_le_iff₀ hs).mp hraw
  have hprod := mul_le_mul_of_nonneg_left ht1.le hs.le
  apply Int.floor_eq_iff.mpr
  push_cast
  exact ⟨by linarith only [htime], by linarith only [Int.lt_floor_add_one z, hprod, hs1]⟩

/-- Both floor endpoints of the moving tube are determined by their own crossing times. -/
theorem moving_tube_rows {zlo zhi slope t v : ℝ} (hs : 0 < slope) (hs1 : slope ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hl : zlo+slope*t ≤ v) (hh : v ≤ zhi+slope*t) :
    ⌊v⌋ ∈ Finset.Icc
      (⌊zlo⌋ + if t < crossing zlo slope then 0 else 1)
      (⌊zhi⌋ + if t < crossing zhi slope then 0 else 1) := by
  have endpoint (z : ℝ) :
      ⌊z+slope*t⌋ = ⌊z⌋ + if t < crossing z slope then 0 else 1 := by
    split
    · rename_i h
      simpa using floor_before_crossing hs ht0 h
    · rename_i h
      exact floor_after_crossing hs hs1 ht1 (le_of_not_gt h)
  rw [← endpoint zlo, ← endpoint zhi]
  exact Finset.mem_Icc.mpr ⟨Int.floor_mono hl, Int.floor_mono hh⟩

/-- Integrate the three upper bounds on the intervals cut out by the two crossing times. -/
theorem integral_le_three_pieces {f : ℝ → ℝ} {t1 t2 c1 c2 c3 : ℝ}
    (ht1 : 0 ≤ t1) (ht12 : t1 ≤ t2) (ht2 : t2 ≤ 1)
    (hf : IntervalIntegrable f volume 0 1)
    (h1 : ∀ t ∈ Ioo (0:ℝ) t1, f t ≤ c1)
    (h2 : ∀ t ∈ Ioo t1 t2, f t ≤ c2)
    (h3 : ∀ t ∈ Ioo t2 1, f t ≤ c3) :
    (∫ t in (0:ℝ)..1, f t) ≤ t1*c1 + (t2-t1)*c2 + (1-t2)*c3 := by
  have hann {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable f volume a b := by
    refine hf.mono_set ?_
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb
  have hi1 := hann le_rfl ht1 (ht12.trans ht2)
  have hi2 := hann ht1 ht12 ht2
  have hi3 := hann (ht1.trans ht12) ht2 le_rfl
  have he1 := integral_le_strip_max ht1 hi1 h1
  have he2 := integral_le_strip_max ht12 hi2 h2
  have he3 := integral_le_strip_max ht2 hi3 h3
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  simpa using add_le_add (add_le_add he1 he2) he3

/-- Bound a masked density by the maximum over a clipped integer row interval. -/
theorem masked_density_le_rows {M : ℕ} {v : ℝ} {lo hi : ℤ}
    (keep : ℤ → Bool) (rho : ℤ → ℕ) (hv : ⌊v⌋ ∈ Finset.Icc lo hi) :
    maskedDensity M keep rho v ≤
      ((Finset.Icc (max 0 lo) (min ((M : ℤ)-1) hi)).filter
        fun i => keep i = true).sup rho := by
  unfold maskedDensity
  split
  · rename_i h
    have hmem := Finset.mem_Icc.mp hv
    have h0 : (0 : ℤ) ≤ ⌊v⌋ := Int.floor_nonneg.mpr h.1
    have hM : ⌊v⌋ < (M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h.2.1)
    exact candidate_density_le (Finset.mem_Icc.mpr
      ⟨max_le h0 hmem.1, le_min (by omega) hmem.2⟩) h.2.2
  · exact Nat.zero_le _

/-- The exact-arithmetic three-piece bound for a tube of normalized strip length one. -/
theorem integral_le_moving_tube {zlo zhi slope : ℝ} {M : ℕ} {v : ℝ → ℝ}
    (keep : ℤ → Bool) (rho : ℤ → ℕ) (hs : 0 < slope) (hs1 : slope ≤ 1)
    (hv : ∀ t ∈ Ioo (0:ℝ) 1, zlo+slope*t ≤ v t ∧ v t ≤ zhi+slope*t)
    (hf : IntervalIntegrable (fun t => (maskedDensity M keep rho (v t) : ℝ)) volume 0 1) :
    let a := crossing zlo slope
    let b := crossing zhi slope
    let maxRows (lo hi : ℤ) : ℝ :=
      (↑(((Finset.Icc (max 0 lo) (min ((M : ℤ)-1) hi)).filter
        fun i => keep i = true).sup rho) : ℝ)
    (∫ t in (0:ℝ)..1, (maskedDensity M keep rho (v t) : ℝ)) ≤
      min a b * maxRows ⌊zlo⌋ ⌊zhi⌋ +
      (max a b - min a b) *
        (if a ≤ b then maxRows (⌊zlo⌋+1) ⌊zhi⌋ else maxRows ⌊zlo⌋ (⌊zhi⌋+1)) +
      (1 - max a b) * maxRows (⌊zlo⌋+1) (⌊zhi⌋+1) := by
  intro a b maxRows
  have ha : a ∈ Icc (0:ℝ) 1 := crossing_mem_unit _ _
  have hb : b ∈ Icc (0:ℝ) 1 := crossing_mem_unit _ _
  have h12 : min a b ≤ max a b := (min_le_left ..).trans (le_max_left ..)
  have hrows {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
      ⌊v t⌋ ∈ Finset.Icc (⌊zlo⌋ + if t < a then 0 else 1)
        (⌊zhi⌋ + if t < b then 0 else 1) :=
    moving_tube_rows hs hs1 ht.1.le ht.2 (hv t ht).1 (hv t ht).2
  have hmax {t : ℝ} {lo hi : ℤ} (ht : ⌊v t⌋ ∈ Finset.Icc lo hi) :
      (maskedDensity M keep rho (v t) : ℝ) ≤ maxRows lo hi := by
    dsimp only [maxRows]
    exact_mod_cast masked_density_le_rows (M := M) keep rho ht
  apply integral_le_three_pieces (le_min ha.1 hb.1) h12 (max_le ha.2 hb.2) hf
  · intro t ht
    have hta : t < a := ht.2.trans_le (min_le_left ..)
    have htb : t < b := ht.2.trans_le (min_le_right ..)
    apply hmax
    simpa [hta, htb] using hrows ⟨ht.1, hta.trans_le ha.2⟩
  · intro t ht
    have ht0 := (le_min ha.1 hb.1).trans_lt ht.1
    have ht1 := ht.2.trans_le (max_le ha.2 hb.2)
    by_cases hab : a ≤ b
    · rw [ite_eq_left hab]
      have hta : a < t := by simpa [min_eq_left hab] using ht.1
      have htb : t < b := by simpa [max_eq_right hab] using ht.2
      apply hmax
      simpa only [not_lt.mpr hta.le, htb, ite_true, ite_false, add_zero] using hrows ⟨ht0, ht1⟩
    · rw [ite_eq_right hab]
      have hba : b ≤ a := le_of_not_ge hab
      have hta : t < a := by simpa [max_eq_left hba] using ht.2
      have htb : b < t := by simpa [min_eq_right hba] using ht.1
      apply hmax
      simpa [hta, not_lt.mpr htb.le] using hrows ⟨ht0, ht1⟩
  · intro t ht
    have hta : a < t := (le_max_left ..).trans_lt ht.1
    have htb : b < t := (le_max_right ..).trans_lt ht.1
    apply hmax
    simpa only [not_lt.mpr hta.le, not_lt.mpr htb.le, ite_false] using hrows ⟨ha.1.trans_lt hta, ht.2⟩

noncomputable def stripPoint (L slope t : ℝ) : ℝ :=
  if 0 ≤ slope then L+t else L+1-t

private theorem stripPoint_mem {L slope t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    stripPoint L slope t ∈ Icc L (L+1) := by
  unfold stripPoint
  split <;> exact ⟨by linarith only [ht.1, ht.2], by linarith only [ht.1, ht.2]⟩

/-- Orient the strip from its lower nominal endpoint and translate its tube by the slope magnitude. -/
theorem oriented_tube_bounds {cx cy x y s s0 L t h ds : ℝ}
    (hx : |x-cx| ≤ h) (hy : |y-cy| ≤ h) (hs : |s-s0| ≤ ds)
    (ht : t ∈ Icc (0:ℝ) 1) :
    let Y := min (line cx cy s0 L) (line cx cy s0 (L+1))
    let e := epsilon cx s0 L (L+1) h ds
    Y - e + |s0| * t ≤ line x y s (stripPoint L s0 t) ∧
      line x y s (stripPoint L s0 t) ≤ Y + e + |s0| * t := by
  intro Y e
  have hmem := stripPoint_mem (L := L) (slope := s0) ht
  have hdev := abs_le.mp (deviation_le hx hy hs hmem.1 hmem.2)
  have hnom : line cx cy s0 (stripPoint L s0 t) = Y + |s0| * t := by
    by_cases hsign : 0 ≤ s0
    · have hline : line cx cy s0 L ≤ line cx cy s0 (L+1) := by
        unfold line
        nlinarith only [hsign]
      dsimp only [Y]
      rw [stripPoint, ite_eq_left hsign, min_eq_left hline, abs_of_nonneg hsign]
      unfold line
      ring
    · have hneg : s0 ≤ 0 := le_of_not_ge hsign
      have hline : line cx cy s0 (L+1) ≤ line cx cy s0 L := by
        unfold line
        nlinarith only [hneg]
      dsimp only [Y]
      rw [stripPoint, ite_eq_right hsign, min_eq_right hline, abs_of_nonpos hneg]
      unfold line
      ring
  rw [hnom] at hdev
  exact ⟨by linarith only [hdev.1], by linarith only [hdev.2]⟩

theorem oriented_integral (f : ℝ → ℝ) (L slope : ℝ) :
    (∫ t in (0:ℝ)..1, f (stripPoint L slope t)) = ∫ u in L..L+1, f u := by
  by_cases hs : 0 ≤ slope
  · simpa only [stripPoint, ite_eq_left hs, add_zero] using
      (intervalIntegral.integral_comp_add_left (a := 0) (b := 1) f L)
  · have h : L + 1 - 1 = L := by ring
    simpa only [stripPoint, ite_eq_right hs, sub_zero, h] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) f (L+1))

/-- Widen the exact lengths of the three pieces using directed endpoint enclosures. -/
theorem widen_three_pieces {t1 t2 t1lo t1hi t2lo t2hi c1 c2 c3 : ℝ}
    (h1lo : t1lo ≤ t1) (h1hi : t1 ≤ t1hi) (h2lo : t2lo ≤ t2) (h2hi : t2 ≤ t2hi)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    t1*c1 + (t2-t1)*c2 + (1-t2)*c3 ≤
      t1hi*c1 + max 0 (t2hi-t1lo)*c2 + max 0 (1-t2lo)*c3 := by
  apply add_le_add
  · apply add_le_add (mul_le_mul_of_nonneg_right h1hi hc1)
    exact mul_le_mul_of_nonneg_right ((sub_le_sub h2hi h1lo).trans (le_max_right ..)) hc2
  · exact mul_le_mul_of_nonneg_right ((sub_le_sub_left h2lo 1).trans (le_max_right ..)) hc3

end CertificateChordTube






