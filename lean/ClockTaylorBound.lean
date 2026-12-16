import HarmonicLineTransition
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The quadratic inverse-clock estimate in Lemma 3.1(1).
The gap 2c from saturation supplies a lower bound on the derivative. -/

open Bench.Tier1ODE NoThreeInLine.HarmonicLine

namespace ClockTaylorBound

theorem psi_lipschitz_on_nonnegative {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |psi v - psi u| ≤ v - u := by
  rcases eq_or_lt_of_le huv with h | h
  · subst v
    simp
  · have hcont : Continuous psi :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_psi x).continuousAt
    obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope psi
      (fun x => -x * Real.exp (-x)) h hcont.continuousOn (fun x _ => hasDerivAt_psi x)
    have hx₀ : 0 ≤ x := hu.trans hx.1.le
    have hneg : -x * Real.exp (-x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx₀) (Real.exp_nonneg _)
    have hbound : |-x * Real.exp (-x)| ≤ 1 := by
      rw [show |-x * Real.exp (-x)| = x * Real.exp (-x) by rw [abs_of_nonpos hneg]; ring]
      exact (Real.mul_exp_neg_le_exp_neg_one x).trans (Real.exp_le_one_iff.mpr (by norm_num))
    rw [← (eq_div_iff (sub_ne_zero.mpr h.ne')).mp hslope, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact mul_le_of_le_one_left (sub_nonneg.mpr h.le) hbound

theorem inverse_clock_error {u v c : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hc : 0 < c)
    (hgap : mu v ≤ 2 - 2 * c) :
    |(v - u) - (mu v - mu u) / psi u| ≤ (mu v - mu u) ^ 2 / c ^ 3 := by
  rcases eq_or_lt_of_le huv with h | h
  · subst v
    simp
  · have hcont : Continuous mu :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_mu x).continuousAt
    obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope mu psi h
      hcont.continuousOn (fun x _ => hasDerivAt_mu x)
    have hx₀ : 0 ≤ x := hu.trans hx.1.le
    let d := v - u
    let load := mu v - mu u
    have hd : 0 ≤ d := sub_nonneg.mpr h.le
    have huC : c ≤ psi u := by
      linarith [psi_ge_half_gap hu, mu_mono hu h.le]
    have hxC : c ≤ psi x := by
      linarith [psi_ge_half_gap hx₀, mu_mono hx₀ hx.2.le]
    have hpsi : 0 < psi u := hc.trans_le huC
    have hload : load = psi x * d := ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp hslope).symm
    have hdLoad : d ≤ load / c := by
      apply (le_div_iff₀ hc).mpr
      rw [hload, mul_comm d c]
      exact mul_le_mul_of_nonneg_right hxC hd
    have hdiff : |psi u - psi x| ≤ d := by
      rw [abs_sub_comm]
      exact (psi_lipschitz_on_nonnegative hu hx.1.le).trans
        (sub_le_sub_right hx.2.le u)
    change |d - load / psi u| ≤ load ^ 2 / c ^ 3
    calc
      _ = |psi u - psi x| * d / psi u := by
        have he : d - load / psi u = ((psi u - psi x) * d) / psi u := by
          rw [hload]
          field_simp
        rw [he, abs_div, abs_mul, abs_of_nonneg hd, abs_of_pos hpsi]
      _ ≤ d ^ 2 / psi u := by
        apply div_le_div_of_nonneg_right _ hpsi.le
        simpa [pow_two] using mul_le_mul_of_nonneg_right hdiff hd
      _ ≤ d ^ 2 / c := div_le_div_of_nonneg_left (sq_nonneg _) hc huC
      _ ≤ (load / c) ^ 2 / c := by
        apply div_le_div_of_nonneg_right _ hc.le
        exact pow_le_pow_left₀ hd hdLoad _
      _ = _ := by ring

end ClockTaylorBound
