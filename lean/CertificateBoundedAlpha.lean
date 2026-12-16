import CertificateActualChord

/-! Chord monotonicity on bounded measurable grid densities.
The second chart exchanges both the center and the density coordinates. -/

open Set MeasureTheory CertificateWavefront CertificateChordTube CertificateSlopeQuadrature
open CertificateActualChord

namespace CertificateBoundedAlpha

attribute [local irreducible] tableEntry

noncomputable def gridDensity (z : ℝ × ℝ) : ℝ := by
  classical
  exact if inGrid z then (tableEntry ⌊z.1⌋ ⌊z.2⌋ : ℝ) else 0

theorem gridDensity_measurable : Measurable gridDensity := by
  classical
  have hs : MeasurableSet {z : ℝ × ℝ | inGrid z} := measurableSet_Ico.prod measurableSet_Ico
  have hval : Measurable (fun z : ℝ × ℝ => (tableEntry ⌊z.1⌋ ⌊z.2⌋ : ℝ)) :=
    (measurable_of_countable (fun q : ℤ × ℤ => (tableEntry q.1 q.2 : ℝ))).comp
      (measurable_fst.floor.prodMk measurable_snd.floor)
  unfold gridDensity
  exact Measurable.ite hs hval measurable_const

theorem gridDensity_bounds (z : ℝ × ℝ) : 0 ≤ gridDensity z ∧ gridDensity z ≤ 2918 := by
  unfold gridDensity
  split
  · exact ⟨Nat.cast_nonneg _, by exact_mod_cast tableEntry_le ⌊z.1⌋ ⌊z.2⌋⟩
  · norm_num

theorem waveDensity_of_arrival_le {C : ℝ} {z : ℝ × ℝ}
    (hz : arrival (z.1 / 96) (z.2 / 96) ≤ C) : waveDensity C z = gridDensity z := by
  classical
  unfold waveDensity gridDensity
  by_cases h : inGrid z <;> simp [h, hz]

noncomputable def chart (f : ℝ × ℝ → ℝ) (x y s : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..96, f (u, line x y s u)) / 96000

noncomputable def chartAlpha (f : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  alpha (chart f x y) (chart (f ∘ Prod.swap) y x)

private theorem chart_integrable {f : ℝ × ℝ → ℝ} (hm : Measurable f)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 2918) (x y s : ℝ) :
    IntervalIntegrable (fun u => f (u, line x y s u)) volume 0 96 := by
  have hmeas : Measurable (fun u => f (u, line x y s u)) := hm.comp (by unfold line; fun_prop)
  apply (intervalIntegrable_const (c := (2918 : ℝ))).mono_fun hmeas.aestronglyMeasurable
  exact ae_of_all _ fun u => by
    simp only [Real.norm_eq_abs, abs_of_nonneg (hf (u, line x y s u)).1,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2918)]
    exact (hf _).2

private theorem chart_nonneg {f : ℝ × ℝ → ℝ} (hf : ∀ z, 0 ≤ f z) (x y s : ℝ) :
    0 ≤ chart f x y s :=
  div_nonneg (intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun u => hf _)) (by norm_num)

private theorem chart_square_integrable {f : ℝ × ℝ → ℝ} (hm : Measurable f)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 2918) (x y : ℝ) :
    IntervalIntegrable (fun s => chart f x y s ^ 2) volume (-1) 1 := by
  have hprod : Measurable (fun p : ℝ × ℝ => f (p.2, line x y p.1 p.2)) :=
    hm.comp (by unfold line; fun_prop)
  have hint := hprod.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 96))
  have hch : Measurable (chart f x y) := by
    unfold chart
    simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 96)]
    exact hint.measurable.div_const (96000 : ℝ)
  apply (intervalIntegrable_const (c := ((1459 : ℝ) / 500) ^ 2)).mono_fun
    (hch.pow_const (2 : ℕ)).aestronglyMeasurable
  refine ae_of_all _ fun s => ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (chart f x y s)),
    abs_of_nonneg (sq_nonneg ((1459 : ℝ) / 500))]
  apply pow_le_pow_left₀ (chart_nonneg (fun z => (hf z).1) x y s) _ 2
  have h := intervalIntegral.integral_mono (by norm_num : (0 : ℝ) ≤ 96)
    (chart_integrable hm hf x y s) (intervalIntegrable_const (c := (2918 : ℝ))) (fun u => (hf _).2)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 96000)).mpr
  norm_num at h ⊢
  exact h

theorem chartAlpha_mono {f g : ℝ × ℝ → ℝ} (hmf : Measurable f) (hmg : Measurable g)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 2918) (hg : ∀ z, 0 ≤ g z ∧ g z ≤ 2918) (hfg : f ≤ g)
    (x y : ℝ) : chartAlpha f x y ≤ chartAlpha g x y := by
  have hmono {f g : ℝ × ℝ → ℝ} (hmf : Measurable f) (hmg : Measurable g)
      (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 2918) (hg : ∀ z, 0 ≤ g z ∧ g z ≤ 2918) (hfg : f ≤ g)
      (x y : ℝ) : (∫ s in (-1 : ℝ)..1, chart f x y s ^ 2) ≤ ∫ s in (-1 : ℝ)..1, chart g x y s ^ 2 := by
    apply intervalIntegral.integral_mono (by norm_num)
      (chart_square_integrable hmf hf x y) (chart_square_integrable hmg hg x y)
    intro s
    apply pow_le_pow_left₀ (chart_nonneg (fun z => (hf z).1) x y s) _ 2
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact intervalIntegral.integral_mono (by norm_num) (chart_integrable hmf hf x y s)
      (chart_integrable hmg hg x y s) (fun u => hfg _)
  unfold chartAlpha alpha
  refine mul_le_mul_of_nonneg_left (add_le_add (hmono hmf hmg hf hg hfg x y) ?_) (by positivity)
  exact hmono (hmf.comp measurable_swap) (hmg.comp measurable_swap) (fun z => hf z.swap)
    (fun z => hg z.swap) (fun z => hfg z.swap) y x

theorem chartAlpha_waveDensity (C x y : ℝ) :
    chartAlpha (waveDensity C) x y = alpha (chord C x y) (chord C y x) := by
  have hs : waveDensity C ∘ Prod.swap = waveDensity C := by
    funext z
    exact waveDensity_swap C z.2 z.1
  rw [chartAlpha, hs]
  rfl

end CertificateBoundedAlpha
