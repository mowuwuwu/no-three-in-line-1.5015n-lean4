import CertificateActualChord

/-! Exact rational counterparts of the coarse and refined branches of the
M96 interval verifier. Refined strips use width `1/16` in M96 coordinates. -/

open CertificateWavefront CertificateChordTube CertificateGridMask
open CertificateSlopeQuadrature CertificateRationalVerifier CertificateActualChord
open Set MeasureTheory
open scoped BigOperators

namespace CertificateHybridVerifier

def ratLower (cx cy s L R h ds : ℚ) : ℚ :=
  min (ratLine cx cy s L) (ratLine cx cy s R) - ratEpsilon cx s L R h ds

def ratUpper (cx cy s L R h ds : ℚ) : ℚ :=
  max (ratLine cx cy s L) (ratLine cx cy s R) + ratEpsilon cx s L R h ds

theorem ratLower_cast (cx cy s L R h ds : ℚ) :
    (ratLower cx cy s L R h ds : ℝ) = lower cx cy s L R h ds := by
  simp [ratLower, lower, Rat.cast_min, ratLine_cast, ratEpsilon_cast]

theorem ratUpper_cast (cx cy s L R h ds : ℚ) :
    (ratUpper cx cy s L R h ds : ℝ) = upper cx cy s L R h ds := by
  simp [ratUpper, upper, Rat.cast_max, ratLine_cast, ratEpsilon_cast]

def fineCap (leaf : RationalBox) (K k : ℕ) (a : ℤ) (cx cy h : ℚ) : ℚ :=
  let L := (a : ℚ) / 16
  let R := ((a : ℚ) + 1) / 16
  let lo := 16 * ratLower cx cy (ratMidpoint K k) L R h (1 / (K : ℚ))
  let hi := 16 * ratUpper cx cy (ratMidpoint K k) L R h (1 / (K : ℚ))
  ratMaxRows 1536 (keepFineRow leaf a) (fun b => tableEntry (a / 16) (b / 16)) ⌊lo⌋ ⌊hi⌋

theorem fineCap_cast (leaf : RationalBox) (K k : ℕ) (a : ℤ) (cx cy h : ℚ) :
    (fineCap leaf K k a cx cy h : ℝ) =
      let L := (a : ℝ) / 16
      let R := ((a : ℝ) + 1) / 16
      let lo := 16 * lower cx cy (CertificateSlopeQuadrature.midpoint K k) L R h (1 / (K : ℝ))
      let hi := 16 * upper cx cy (CertificateSlopeQuadrature.midpoint K k) L R h (1 / (K : ℝ))
      ((((candidateRows 1536 lo hi).filter (fun b => keepFineRow leaf a b = true)).sup
        (fun b => tableEntry (a / 16) (b / 16)) : ℕ) : ℝ) := by
  unfold fineCap candidateRows
  dsimp only
  rw [ratMaxRows_cast]
  have hf (r : ℚ) : ⌊r⌋ = ⌊(r : ℝ)⌋ := (Rat.floor_cast r).symm
  rw [hf, hf]
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast, Rat.cast_natCast,
    Rat.cast_one, Rat.cast_ofNat, ratLower_cast, ratUpper_cast, ratMidpoint_cast]

theorem fine_integral_le (leaf : RationalBox) {K k : ℕ} {a : ℤ} {cx cy h : ℚ} {x y s : ℝ}
    (hx : |x - (cx : ℝ)| ≤ (h : ℝ)) (hy : |y - (cy : ℝ)| ≤ (h : ℝ))
    (hs : s ∈ Ioo (edge K k) (edge K (k + 1))) :
    (∫ u in (a : ℝ) / 16..((a : ℝ) + 1) / 16, waveDensity leaf.upper (u, line x y s u)) ≤
      (fineCap leaf K k a cx cy h : ℝ) / 16 := by
  have hlen : ((a : ℝ) + 1) / 16 - (a : ℝ) / 16 = 1 / 16 := by ring
  have hab : (a : ℝ) / 16 ≤ ((a : ℝ) + 1) / 16 := by linarith
  have h := integral_le_strip_max hab (intervalIntegrable_waveChord leaf.upper x y s _ _)
    (c := (fineCap leaf K k a cx cy h : ℝ)) ?_
  · rw [hlen] at h
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h
  · intro u hu
    have ha : (a : ℝ) ≤ 16 * u ∧ 16 * u < (a : ℝ) + 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hf := waveDensity_le_fineMask leaf ha (v := 16 * line x y s u)
    have hdiv (v : ℝ) : 16 * v / 16 = v := by ring
    rw [hdiv, hdiv] at hf
    refine hf.trans ?_
    rw [fineCap_cast]
    dsimp only
    unfold maskedDensity
    split
    · rename_i hactive
      exact_mod_cast candidate_density_le (rho := fun b => tableEntry (a / 16) (b / 16))
        (chord_refined_row_mem_candidates (by norm_num) hx hy (midpoint_radius hs.1.le hs.2.le)
          hu.1.le hu.2.le hactive.1 hactive.2.1) hactive.2.2
    · exact Nat.cast_nonneg _

private theorem intervalIntegrable_coarseMask (leaf : RationalBox) (a : ℤ) (x y s : ℝ) :
    IntervalIntegrable (fun u => (maskedDensity 96 (keepRow leaf 96 a) (tableEntry a)
      (line x y s u) : ℝ)) volume (a : ℝ) ((a : ℝ) + 1) := by
  classical
  let f : ℝ → ℝ := fun v => (maskedDensity 96 (keepRow leaf 96 a) (tableEntry a) v : ℝ)
  have hm : Measurable f := by
    unfold f maskedDensity
    push_cast
    have hkeep : Measurable (fun v : ℝ => keepRow leaf 96 a ⌊v⌋) :=
      (measurable_of_countable (keepRow leaf 96 a)).comp Int.measurable_floor
    have hvalid : MeasurableSet {v : ℝ | 0 ≤ v ∧ v < 96 ∧ keepRow leaf 96 a ⌊v⌋ = true} := by
      exact measurableSet_Ici.inter (measurableSet_Iio.inter (hkeep (measurableSet_singleton true)))
    exact Measurable.ite hvalid
      ((measurable_of_countable (fun b : ℤ => (tableEntry a b : ℝ))).comp Int.measurable_floor)
      measurable_const
  have hline : Measurable (fun u => line x y s u) := by unfold line; fun_prop
  apply (intervalIntegrable_const (c := (2918 : ℝ))).mono_fun (hm.comp hline).aestronglyMeasurable
  exact ae_of_all _ fun u => by
    change ‖(maskedDensity 96 (keepRow leaf 96 a) (tableEntry a) (line x y s u) : ℝ)‖ ≤ ‖(2918 : ℝ)‖
    have hnn : 0 ≤ (maskedDensity 96 (keepRow leaf 96 a) (tableEntry a) (line x y s u) : ℝ) :=
      Nat.cast_nonneg _
    simp only [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2918)]
    unfold maskedDensity
    split
    · exact_mod_cast tableEntry_le _ _
    · norm_num

theorem coarse_integral_le (leaf : RationalBox) {K k : ℕ} {a : ℤ} {cx cy h : ℚ} {x y s : ℝ}
    (hx : |x - (cx : ℝ)| ≤ (h : ℝ)) (hy : |y - (cy : ℝ)| ≤ (h : ℝ))
    (hs : s ∈ Ioo (edge K k) (edge K (k + 1)))
    (hmid₀ : 0 < |CertificateSlopeQuadrature.midpoint K k|) (hmid₁ : |CertificateSlopeQuadrature.midpoint K k| ≤ 1) :
    (∫ u in (a : ℝ)..(a : ℝ) + 1, waveDensity leaf.upper (u, line x y s u)) ≤
      (ratStripCap 96 K k a cx cy h (keepRow leaf 96 a) (tableEntry a) : ℝ) := by
  have hi := intervalIntegrable_coarseMask leaf a x y s
  apply (intervalIntegral.integral_mono_on_of_le_Ioo (by linarith)
    (intervalIntegrable_waveChord leaf.upper x y s _ _) hi (fun u hu =>
      waveDensity_le_coarseMask leaf ⟨hu.1.le, hu.2⟩)).trans
  rw [ratStripCap_cast]
  exact CertificateChordIntegral.strip_integral_le_moving_tube (keepRow leaf 96 a) (tableEntry a)
    hx hy hs hmid₀ hmid₁ hi

def useFine (leaf : RationalBox) (K k : ℕ) (a : ℤ) (cx cy h : ℚ) : Bool :=
  let s := ratMidpoint K k
  let ds := 1 / (K : ℚ)
  let lo := ratLower cx cy s a (a + 1 : ℚ) h ds
  let hi := ratUpper cx cy s a (a + 1 : ℚ) h ds
  decide (s = 0) || decide (((Finset.Icc (max 0 ⌊lo⌋) (min 95 ⌊hi⌋)).filter
    (fun b => keepRow leaf 96 a b = true ∧ leaf.upper < (gridBox 96 a b).upper)).Nonempty)

def stripCap (leaf : RationalBox) (K k : ℕ) (a : ℤ) (cx cy h : ℚ) : ℚ :=
  if useFine leaf K k a cx cy h then
    (∑ j ∈ Finset.range 16, fineCap leaf K k (a * 16 + j) cx cy h) / 16
  else ratStripCap 96 K k a cx cy h (keepRow leaf 96 a) (tableEntry a)

theorem strip_integral_le (leaf : RationalBox) {K k : ℕ} {a : ℤ} {cx cy h : ℚ} {x y s : ℝ}
    (hx : |x - (cx : ℝ)| ≤ (h : ℝ)) (hy : |y - (cy : ℝ)| ≤ (h : ℝ))
    (hs : s ∈ Ioo (edge K k) (edge K (k + 1))) (hmid : |CertificateSlopeQuadrature.midpoint K k| ≤ 1) :
    (∫ u in (a : ℝ)..(a : ℝ) + 1, waveDensity leaf.upper (u, line x y s u)) ≤
      (stripCap leaf K k a cx cy h : ℝ) := by
  unfold stripCap
  split
  · let ends (j : ℕ) : ℝ := (a : ℝ) + (j : ℝ) / 16
    have ha := intervalIntegral.sum_integral_adjacent_intervals (a := ends) (n := 16)
      (fun j _ => intervalIntegrable_waveChord leaf.upper x y s (ends j) (ends (j + 1)))
    have h0 : ends 0 = (a : ℝ) := by norm_num [ends]
    have h16 : ends 16 = (a : ℝ) + 1 := by norm_num [ends]
    rw [h0, h16] at ha
    rw [← ha, Rat.cast_div, Rat.cast_sum, Finset.sum_div]
    push_cast
    apply Finset.sum_le_sum
    intro j _
    have h := fine_integral_le leaf (a := a * 16 + j) hx hy hs
    have hj : ((a * 16 + (j : ℤ) : ℤ) : ℝ) / 16 = ends j := by push_cast; unfold ends; ring
    have hj1 : (((a * 16 + (j : ℤ) : ℤ) : ℝ) + 1) / 16 = ends (j + 1) := by
      push_cast
      unfold ends
      push_cast
      ring
    rwa [hj, hj1] at h
  · rename_i hnot
    have hne : ratMidpoint K k ≠ 0 := fun hz => hnot (by simp [useFine, hz])
    have hp : 0 < |CertificateSlopeQuadrature.midpoint K k| := by
      rw [← ratMidpoint_cast]
      exact abs_pos.mpr (by exact_mod_cast hne)
    exact coarse_integral_le leaf hx hy hs hp hmid

def binCap (leaf : RationalBox) (K k : ℕ) (cx cy h : ℚ) : ℚ :=
  (∑ a ∈ Finset.range 96, stripCap leaf K k (a : ℤ) cx cy h) / 96000

theorem midpoint_abs_le_one {K k : ℕ} (hK : 0 < K) (hk : k < K) : |CertificateSlopeQuadrature.midpoint K k| ≤ 1 := by
  have hp : (0 : ℝ) < K := by exact_mod_cast hK
  have hlt : (k : ℝ) + 1 ≤ K := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hn : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  unfold CertificateSlopeQuadrature.midpoint
  apply abs_le.mpr
  constructor
  · have h := div_nonneg (show 0 ≤ 2 * (k : ℝ) + 1 by positivity) hp.le
    linarith
  · have h : (2 * (k : ℝ) + 1) / K ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith

theorem chord_le_binCap (leaf : RationalBox) {K k : ℕ} {cx cy h : ℚ} {x y s : ℝ}
    (hK : 0 < K) (hk : k < K)
    (hx : |x - (cx : ℝ)| ≤ (h : ℝ)) (hy : |y - (cy : ℝ)| ≤ (h : ℝ))
    (hs : s ∈ Ioo (edge K k) (edge K (k + 1))) :
    chord leaf.upper x y s ≤ (binCap leaf K k cx cy h : ℝ) := by
  have ha := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ)) (n := 96)
    (fun j _ => intervalIntegrable_waveChord leaf.upper x y s (j : ℝ) ((j + 1 : ℕ) : ℝ))
  norm_num at ha
  unfold chord binCap
  rw [← ha, Rat.cast_div, Rat.cast_sum]
  push_cast
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro a _
  simpa using strip_integral_le leaf (a := (a : ℤ)) hx hy hs (midpoint_abs_le_one hK hk)

def leafScore (box : RationalBox) (K : ℕ) : ℚ :=
  CertificateLeafAlphaBridge.ratScore K (fun k => binCap box K k (96 * box.x) (96 * box.y) (96 * box.rx))
    (fun k => binCap box K k (96 * box.y) (96 * box.x) (96 * box.rx))

/-- The exact hybrid score controls the actual two oriented wavefront charts. -/
theorem alpha_le_of_leafScore {box : RationalBox} {K : ℕ} (hK : 0 < K)
    {x y : ℝ} (hbox : box.Covers x y) (hsquare : box.rx = box.ry)
    (hscore : leafScore box K ≤ 249 / 250) :
    alpha (chord box.upper (96 * x) (96 * y)) (chord box.upper (96 * y) (96 * x)) ≤ 249 / 250 := by
  have hx : |96 * x - ((96 * box.x : ℚ) : ℝ)| ≤ ((96 * box.rx : ℚ) : ℝ) := by
    push_cast
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 96)]
    exact mul_le_mul_of_nonneg_left hbox.2.2.2.2.1 (by norm_num)
  have hy : |96 * y - ((96 * box.y : ℚ) : ℝ)| ≤ ((96 * box.rx : ℚ) : ℝ) := by
    push_cast
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 96), hsquare]
    exact mul_le_mul_of_nonneg_left hbox.2.2.2.2.2 (by norm_num)
  exact CertificateLeafAlphaBridge.alpha_le_249_div_250_of_ratScore hK
    (intervalIntegrable_chord_sq ..) (intervalIntegrable_chord_sq ..)
    (fun s => chord_nonneg _ _ _ s) (fun s => chord_nonneg _ _ _ s)
    (fun _ hk _ hs => chord_le_binCap box hK hk hx hy hs)
    (fun _ hk _ hs => chord_le_binCap box hK hk hy hx hs) hscore

open CertificateLeafCover CertificateLeafFullCoverage in
def binsForLeaf (leaf : Leaf) : ℕ :=
  match leaf.depth - 4 with
  | 0 => 128
  | 1 | 2 => 256
  | 3 | 4 => 512
  | 5 => 1024
  | 6 | 7 => 2048
  | _ => 4096

theorem binsForLeaf_pos (leaf : CertificateLeafCover.Leaf) : 0 < binsForLeaf leaf := by
  unfold binsForLeaf
  split <;> decide

noncomputable def wavefrontAlpha (x y : ℝ) : ℝ :=
  alpha (chord (arrival x y) (96 * x) (96 * y)) (chord (arrival x y) (96 * y) (96 * x))

theorem wavefrontAlpha_symm (x y : ℝ) : wavefrontAlpha x y = wavefrontAlpha y x := by
  unfold wavefrontAlpha alpha
  rw [arrival_symmetric x y, add_comm]

/-- It is sufficient to verify the exact hybrid score on each original upper-triangle leaf. -/
theorem wavefrontAlpha_le_of_source_scores
    (hscores : ∀ leaf ∈ CertificateLeafFullCoverage.sourceLeaves,
      leafScore (gridBox (2 ^ leaf.depth) (leaf.x : ℤ) (leaf.y : ℤ)) (binsForLeaf leaf) ≤ 249 / 250)
    {x y : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    wavefrontAlpha x y ≤ 249 / 250 := by
  have hupper (u v : ℝ) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (huv : u ≤ v) :
      wavefrontAlpha u v ≤ 249 / 250 := by
    obtain ⟨leaf, hm, hc⟩ := CertificateLeafFullCoverage.source_leaves_cover_upper hu₀ hu₁ hv₀ hv₁ huv
    have hfull : leaf ∈ CertificateLeafPartition.fullLeaves := by
      unfold CertificateLeafPartition.fullLeaves CertificateLeafCover.reflectedLeaves
      exact List.mem_append_left _ hm
    have hbox := dyadic_leaf_box_covers (CertificateLeafPartition.full_leaf_valid leaf hfull) hc
    unfold wavefrontAlpha
    exact (alpha_mono (rational_enclosure hbox).2 (96 * u) (96 * v)).trans
      (alpha_le_of_leafScore (binsForLeaf_pos leaf) hbox rfl (hscores leaf hm))
  rcases le_total x y with hxy | hyx
  · exact hupper x y hx₀ hx₁ hy₀ hy₁ hxy
  · rw [wavefrontAlpha_symm]
    exact hupper y x hy₀ hy₁ hx₀ hx₁ hyx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- A refined strip in one of the numerically tightest source leaves. -/
theorem sampleFineCap : fineCap (gridBox 1024 267 740) 2048 1024 400
    (1605 / 64) (4443 / 64) (3 / 64) = 945 := by
  decide +kernel

end CertificateHybridVerifier
