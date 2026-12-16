import HarmonicLineTransition

/-! Convert the absolute one-line Bernoulli error to the compensated
relative drift needed in Lemma 3.2. -/

open Bench.Tier1ODE NoThreeInLine.HarmonicLine
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace RelativeHarmonicDrift

theorem survival_lower {s : ℕ} (hs : s < 2) {t U : ℝ} (ht : 0 ≤ t) (hU : t ≤ U) :
    Real.exp (-U) ≤ survival s t := by
  have hexp : Real.exp (-U) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (neg_le_neg hU)
  have hfactor : Real.exp (-t) ≤ (1 + t) * Real.exp (-t) := by
    simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + t by linarith) (Real.exp_nonneg (-t))
  interval_cases s
  · exact hexp.trans hfactor
  · exact hexp

theorem compensated_relative_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Set.Icc (0 : ℝ) 1) (C : Finset ι) (s : ℕ) (hs : s < 2)
    {u v horizon U : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvh : v ≤ horizon)
    (hU : horizon - u ≤ U) :
    let μ := Measure.pi (fun z => bernoulliMeasure true false (p z))
    let m := ∑ z ∈ C, (p z : ℝ)
    let pZero := μ.real {ω | ∀ z ∈ C, ω z = false}
    let pOne := μ.real (⋃ z ∈ C, NoThreeInLine.Activation.uniqueHit C z)
    |(pZero * harmonic s v horizon + pOne * harmonic (s + 1) v horizon) * (psi u / psi v) -
      harmonic s u horizon| ≤
      harmonic s u horizon * (Real.exp U * (2 * m ^ 2 + (2 + (v - u)) * |m - (v - u)|)) := by
  intro μ m pZero pOne
  have hd : 0 ≤ v - u := sub_nonneg.mpr huv
  have ht : 0 ≤ horizon - v := sub_nonneg.mpr hvh
  have hψv : 0 < psi v := psi_pos (hu.trans huv)
  have hψh : 0 < psi horizon := psi_pos (hu.trans (huv.trans hvh))
  let r := pZero * survival s (horizon - v) + pOne * survival (s + 1) (horizon - v)
  let a := survival s (horizon - u)
  let scale := psi u / psi horizon
  let err := 2 * m ^ 2 + (2 + (v - u)) * |m - (v - u)|
  have hscale : 0 ≤ scale := div_nonneg (psi_pos hu).le hψh.le
  have herr : 0 ≤ err := by
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (add_nonneg (by norm_num) hd) (abs_nonneg _))
  have hraw : |r - a| ≤ err := by
    have h := bernoulli_step_error p C s hd ht
    dsimp only at h
    rw [show v - u + (horizon - v) = horizon - u by ring] at h
    exact h
  have hnorm : harmonic s u horizon = a * scale := by
    unfold harmonic a scale
    rw [mul_div_assoc]
  have hL : Real.exp U * a ≥ 1 := by
    have ha : Real.exp (-U) ≤ a := survival_lower hs (sub_nonneg.mpr (huv.trans hvh)) hU
    calc
      _ ≥ Real.exp U * Real.exp (-U) := mul_le_mul_of_nonneg_left ha (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfac :
      (pZero * harmonic s v horizon + pOne * harmonic (s + 1) v horizon) * (psi u / psi v) =
        r * scale := by
    unfold harmonic r scale
    field_simp [hψv.ne', hψh.ne'] <;> ring
  rw [hfac, hnorm, ← sub_mul, abs_mul, abs_of_nonneg hscale]
  calc
    _ ≤ err * scale := mul_le_mul_of_nonneg_right hraw hscale
    _ ≤ ((Real.exp U * a) * err) * scale := by
      apply mul_le_mul_of_nonneg_right _ hscale
      simpa using mul_le_mul_of_nonneg_right hL herr
    _ = _ := by ring

end RelativeHarmonicDrift
