import CertificateRationalVerifier
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual M96 wavefront chord, with coordinates measured in grid-cell units.
The density is in milli-units until the final normalization by `96 * 1000`. -/

open Set MeasureTheory
open CertificateWavefront CertificateChordTube CertificateGridMask

namespace CertificateActualChord

def tableEntry (a b : ℤ) : ℕ := StaticDensityCertificate.entry a.toNat b.toNat

theorem tableEntry_le (a b : ℤ) : tableEntry a b ≤ 2918 := by
  unfold tableEntry StaticDensityCertificate.entry
  cases hrow : StaticDensityCertificate.matrix[a.toNat]? with
  | none => simp
  | some row =>
    have hm := List.mem_of_getElem? hrow
    simp only [Option.getD_some]
    cases hentry : row[b.toNat]? with
    | none => simp
    | some z => exact (StaticDensityCertificate.row_bounds hm).2.1 z (List.mem_of_getElem? hentry)

attribute [local irreducible] tableEntry

def inGrid (p : ℝ × ℝ) : Prop := p ∈ Ico 0 96 ×ˢ Ico 0 96

noncomputable def waveDensity (C : ℝ) (p : ℝ × ℝ) : ℝ := by
  classical
  exact if inGrid p ∧ arrival (p.1 / 96) (p.2 / 96) ≤ C then (tableEntry ⌊p.1⌋ ⌊p.2⌋ : ℝ)
    else 0

theorem continuous_arrival : Continuous (fun p : ℝ × ℝ => arrival p.1 p.2) := by
  unfold arrival wave
  fun_prop

set_option maxHeartbeats 1200000 in
theorem measurable_waveDensity (C : ℝ) : Measurable (waveDensity C) := by
  classical
  have ha : Continuous (fun p : ℝ × ℝ => arrival (p.1 / 96) (p.2 / 96)) := by
    unfold arrival wave
    fun_prop
  have hs : MeasurableSet {p : ℝ × ℝ | inGrid p ∧ arrival (p.1 / 96) (p.2 / 96) ≤ C} :=
    (measurableSet_Ico.prod measurableSet_Ico).inter (measurableSet_le ha.measurable measurable_const)
  have ht : Measurable (fun p : ℝ × ℝ => (tableEntry ⌊p.1⌋ ⌊p.2⌋ : ℝ)) :=
    (measurable_of_countable (fun q : ℤ × ℤ => (tableEntry q.1 q.2 : ℝ))).comp
      (measurable_fst.floor.prodMk measurable_snd.floor)
  unfold waveDensity
  exact Measurable.ite hs ht measurable_const

theorem waveDensity_nonneg (C : ℝ) (p : ℝ × ℝ) : 0 ≤ waveDensity C p := by
  unfold waveDensity
  split <;> positivity

theorem waveDensity_le (C : ℝ) (p : ℝ × ℝ) : waveDensity C p ≤ 2918 := by
  unfold waveDensity
  split
  · exact_mod_cast tableEntry_le ⌊p.1⌋ ⌊p.2⌋
  · norm_num

theorem waveDensity_mono {C D : ℝ} (hCD : C ≤ D) (p : ℝ × ℝ) :
    waveDensity C p ≤ waveDensity D p := by
  classical
  unfold waveDensity
  by_cases h : inGrid p ∧ arrival (p.1 / 96) (p.2 / 96) ≤ C
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.trans hCD⟩]
  · rw [ite_eq_right h]
    split <;> positivity

theorem waveDensity_swap (C u v : ℝ) : waveDensity C (u, v) = waveDensity C (v, u) := by
  classical
  have hswap : inGrid (u, v) ↔ inGrid (v, u) := and_comm
  have har := arrival_symmetric (u / 96) (v / 96)
  unfold waveDensity
  by_cases h : inGrid (u, v) ∧ arrival (u / 96) (v / 96) ≤ C
  · have h' : inGrid (v, u) ∧ arrival (v / 96) (u / 96) ≤ C := ⟨hswap.mp h.1, har ▸ h.2⟩
    rw [ite_eq_left h, ite_eq_left h']
    obtain ⟨⟨_, hu⟩, _, hv⟩ : u ∈ Ico (0 : ℝ) 96 ∧ v ∈ Ico (0 : ℝ) 96 := h.1
    have hu' : (⌊u⌋ : ℤ) < 96 := Int.floor_lt.mpr (by exact hu)
    have hv' : (⌊v⌋ : ℤ) < 96 := Int.floor_lt.mpr (by exact hv)
    have he : tableEntry ⌊u⌋ ⌊v⌋ = tableEntry ⌊v⌋ ⌊u⌋ := by
      unfold tableEntry
      exact StaticDensityCertificate.symmetric (by omega) (by omega)
    rw [he]
  · have h' : ¬ (inGrid (v, u) ∧ arrival (v / 96) (u / 96) ≤ C) :=
      fun hh => h ⟨hswap.mpr hh.1, har.symm ▸ hh.2⟩
    rw [ite_eq_right h, ite_eq_right h']

theorem intervalIntegrable_waveChord (C x y s a b : ℝ) :
    IntervalIntegrable (fun u => waveDensity C (u, line x y s u)) volume a b := by
  have hm : Measurable (fun u => waveDensity C (u, line x y s u)) :=
    (measurable_waveDensity C).comp (by unfold line; fun_prop)
  apply (intervalIntegrable_const (c := (2918 : ℝ))).mono_fun hm.aestronglyMeasurable
  exact ae_of_all _ fun u => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (waveDensity_nonneg C _),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2918)] using waveDensity_le C (u, line x y s u)

noncomputable def chord (C x y s : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..96, waveDensity C (u, line x y s u)) / 96000

theorem chord_nonneg (C x y s : ℝ) : 0 ≤ chord C x y s :=
  div_nonneg (intervalIntegral.integral_nonneg (by norm_num) (fun u _ => waveDensity_nonneg C _))
    (by norm_num)

theorem chord_le (C x y s : ℝ) : chord C x y s ≤ 1459 / 500 := by
  have h := intervalIntegral.integral_mono (by norm_num : (0 : ℝ) ≤ 96)
    (intervalIntegrable_waveChord C x y s 0 96) (intervalIntegrable_const (c := (2918 : ℝ)))
    (fun u => waveDensity_le C (u, line x y s u))
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 96000)).mpr
  norm_num at h ⊢
  exact h

theorem chord_mono {C D : ℝ} (hCD : C ≤ D) (x y s : ℝ) : chord C x y s ≤ chord D x y s := by
  unfold chord
  exact div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono (by norm_num) (intervalIntegrable_waveChord C x y s 0 96)
      (intervalIntegrable_waveChord D x y s 0 96) (fun u => waveDensity_mono hCD _)) (by norm_num)

theorem measurable_chord (C x y : ℝ) : Measurable (chord C x y) := by
  have hm : Measurable (fun p : ℝ × ℝ => waveDensity C (p.2, line x y p.1 p.2)) :=
    (measurable_waveDensity C).comp (by unfold line; fun_prop)
  have h := hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) 96))
  unfold chord
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 96)]
  exact h.measurable.div_const (96000 : ℝ)

theorem intervalIntegrable_chord_sq (C x y : ℝ) :
    IntervalIntegrable (fun s => chord C x y s ^ 2) volume (-1) 1 := by
  have hm := (measurable_chord C x y).pow_const 2
  apply (intervalIntegrable_const (c := ((1459 : ℝ) / 500) ^ 2)).mono_fun hm.aestronglyMeasurable
  exact ae_of_all _ fun s => by
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (chord C x y s)),
      abs_of_nonneg (sq_nonneg ((1459 : ℝ) / 500))]
    exact pow_le_pow_left₀ (chord_nonneg C x y s) (chord_le C x y s) 2

theorem alpha_mono {C D : ℝ} (hCD : C ≤ D) (x y : ℝ) :
    CertificateSlopeQuadrature.alpha (chord C x y) (chord C y x) ≤
      CertificateSlopeQuadrature.alpha (chord D x y) (chord D y x) := by
  have h (a b : ℝ) :
      (∫ s in (-1 : ℝ)..1, chord C a b s ^ 2) ≤ ∫ s in (-1 : ℝ)..1, chord D a b s ^ 2 :=
    intervalIntegral.integral_mono (by norm_num) (intervalIntegrable_chord_sq C a b)
      (intervalIntegrable_chord_sq D a b) (fun s =>
        pow_le_pow_left₀ (chord_nonneg C a b s) (chord_mono hCD a b s) 2)
  unfold CertificateSlopeQuadrature.alpha
  exact mul_le_mul_of_nonneg_left (add_le_add (h x y) (h y x)) (by positivity)

/-- The unit-square density in physical units. -/
noncomputable def unitDensity (C x y : ℝ) : ℝ := waveDensity C (96 * x, 96 * y) / 1000

theorem unit_chord_eq (C x y s : ℝ) :
    (∫ u in (0 : ℝ)..1, unitDensity C u (line x y s u)) = chord C (96 * x) (96 * y) s := by
  unfold unitDensity chord
  simp_rw [← scaled_line]
  rw [intervalIntegral.integral_div]
  have h := intervalIntegral.integral_comp_mul_left
    (fun u => waveDensity C (u, line (96 * x) (96 * y) s u))
    (a := 0) (b := 1) (c := 96) (by norm_num)
  rw [h]
  simp only [mul_zero, mul_one, smul_eq_mul]
  ring

theorem unit_vertical_chord_eq (C x y s : ℝ) :
    (∫ u in (0 : ℝ)..1, unitDensity C (line y x s u) u) = chord C (96 * y) (96 * x) s := by
  rw [← unit_chord_eq C y x s]
  apply intervalIntegral.integral_congr
  intro u _
  exact congrArg (fun w : ℝ => w / 1000) (waveDensity_swap C (96 * line y x s u) (96 * u))

def keepRow (leaf : RationalBox) (M : ℕ) (a b : ℤ) : Bool :=
  decide ((gridBox M a b).lower ≤ leaf.upper)

theorem waveDensity_le_coarseMask (leaf : RationalBox) {a : ℤ} {u v : ℝ}
    (ha : (a : ℝ) ≤ u ∧ u < (a : ℝ) + 1) :
    waveDensity leaf.upper (u, v) ≤ (maskedDensity 96 (keepRow leaf 96 a) (tableEntry a) v : ℝ) := by
  classical
  unfold waveDensity
  split
  · rename_i h
    obtain ⟨⟨hu0, hu1⟩, hv0, hv1⟩ :
        u ∈ Ico (0 : ℝ) 96 ∧ v ∈ Ico (0 : ℝ) 96 := h.1
    have hal : ⌊u⌋ = a := Int.floor_eq_iff.mpr ha
    have hm := gridBox_covers (M := 96) (by decide)
      (show 0 ≤ u / 96 by positivity) (show u / 96 < 1 by linarith [div_mul_cancel₀ u (by norm_num : (96 : ℝ) ≠ 0)])
      (show 0 ≤ v / 96 by positivity) (show v / 96 < 1 by linarith [div_mul_cancel₀ v (by norm_num : (96 : ℝ) ≠ 0)])
    norm_num [div_mul_cancel₀, hal] at hm
    have hmask : (gridBox 96 a ⌊v⌋).lower ≤ leaf.upper := Rat.cast_le.mp
      ((rational_enclosure hm).1.trans h.2)
    have hmask' : keepRow leaf 96 a ⌊v⌋ = true := decide_eq_true hmask
    simp [maskedDensity, hv0, hv1, hmask', hal]
  · exact Nat.cast_nonneg _

def keepFineRow (leaf : RationalBox) (a b : ℤ) : Bool :=
  keepRow leaf 96 (a / 16) (b / 16) &&
    (decide ((gridBox 96 (a / 16) (b / 16)).upper ≤ leaf.upper) || keepRow leaf 1536 a b)

private theorem fine_floor_parent (x : ℝ) : ⌊x⌋ / 16 = ⌊x / 16⌋ := by
  simpa only [Nat.cast_ofNat, div_mul_cancel₀ x (show (16 : ℝ) ≠ 0 by norm_num)] using
    (Int.mul_natCast_floor_div_cancel (n := 16) (by decide) (x / 16))

/-- Each truly active point survives the coarse and fine verifier tests. -/
theorem waveDensity_le_fineMask (leaf : RationalBox) {a : ℤ} {u v : ℝ}
    (ha : (a : ℝ) ≤ u ∧ u < (a : ℝ) + 1) :
    waveDensity leaf.upper (u / 16, v / 16) ≤
      (maskedDensity 1536 (keepFineRow leaf a) (fun b => tableEntry (a / 16) (b / 16)) v : ℝ) := by
  classical
  unfold waveDensity
  split
  · rename_i h
    obtain ⟨⟨hu0, hu1⟩, hv0, hv1⟩ :
        u / 16 ∈ Ico (0 : ℝ) 96 ∧ v / 16 ∈ Ico (0 : ℝ) 96 := h.1
    have huf0 : 0 ≤ u := by linarith
    have huf1 : u < 1536 := by linarith
    have hvf0 : 0 ≤ v := by linarith
    have hvf1 : v < 1536 := by linarith
    have hal : ⌊u⌋ = a := Int.floor_eq_iff.mpr ha
    have huc : ⌊u / 16⌋ = a / 16 := by rw [← fine_floor_parent, hal]
    have hvc : ⌊v / 16⌋ = ⌊v⌋ / 16 := (fine_floor_parent v).symm
    have hC : arrival (u / 1536) (v / 1536) ≤ (leaf.upper : ℝ) := by
      have he (w : ℝ) : w / 16 / 96 = w / 1536 := by ring
      simpa only [he] using h.2
    have hFine := gridBox_covers (M := 1536) (by decide)
      (show 0 ≤ u / 1536 by positivity) (show u / 1536 < 1 by linarith)
      (show 0 ≤ v / 1536 by positivity) (show v / 1536 < 1 by linarith)
    norm_num [div_mul_cancel₀, hal] at hFine
    have hf : keepRow leaf 1536 a ⌊v⌋ = true :=
      decide_eq_true (Rat.cast_le.mp ((rational_enclosure hFine).1.trans hC))
    have hCoarse := gridBox_covers (M := 96) (by decide)
      (show 0 ≤ (u / 16) / 96 by positivity) (show (u / 16) / 96 < 1 by linarith)
      (show 0 ≤ (v / 16) / 96 by positivity) (show (v / 16) / 96 < 1 by linarith)
    norm_num [div_mul_cancel₀, huc, hvc] at hCoarse
    have hc : keepRow leaf 96 (a / 16) (⌊v⌋ / 16) = true :=
      decide_eq_true (Rat.cast_le.mp ((rational_enclosure hCoarse).1.trans h.2))
    simp [maskedDensity, hvf0, hvf1, keepFineRow, hf, hc, huc, hvc]
  · exact Nat.cast_nonneg _

end CertificateActualChord
