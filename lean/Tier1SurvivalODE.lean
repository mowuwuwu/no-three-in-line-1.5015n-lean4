import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace Bench.Tier1ODE

noncomputable def mu (u : ℝ) : ℝ := 2 - (2 + u) * Real.exp (-u)
noncomputable def psi (u : ℝ) : ℝ := (1 + u) * Real.exp (-u)

theorem mu_lt_two {u : ℝ} (hu : 0 ≤ u) : mu u < 2 := by
  have hsum : 0 < 2 + u := by nlinarith
  have hprod : 0 < (2 + u) * Real.exp (-u) := by
    exact mul_pos hsum (Real.exp_pos (-u))
  unfold mu
  nlinarith

theorem mu_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ mu u := by
  have hexp : 1 + u ≤ Real.exp u := by
    have h := Real.add_one_le_exp u
    linarith
  have hle_arg : 2 + u ≤ 2 * Real.exp u := by
    nlinarith [hexp, hu]
  have hmul := mul_le_mul_of_nonneg_right hle_arg (Real.exp_nonneg (-u))
  have hprod : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add]
    have h : u + -u = 0 := by ring
    rw [h, Real.exp_zero]
  have hle : (2 + u) * Real.exp (-u) ≤ 2 := by
    calc
      (2 + u) * Real.exp (-u) ≤ (2 * Real.exp u) * Real.exp (-u) := hmul
      _ = 2 := by
        rw [mul_assoc, hprod, mul_one]
  unfold mu
  nlinarith

theorem psi_ge_half_gap {u : ℝ} (hu : 0 ≤ u) : (2 - mu u) / 2 ≤ psi u := by
  have hcoef : (2 + u) / 2 ≤ 1 + u := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg (-u))
  unfold mu psi
  calc
    (2 - (2 - (2 + u) * Real.exp (-u))) / 2 = ((2 + u) / 2) * Real.exp (-u) := by ring
    _ ≤ (1 + u) * Real.exp (-u) := hmul

theorem mu_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : mu u ≤ mu v := by
  let d : ℝ := v - u
  have hd : 0 ≤ d := by
    dsimp [d]
    linarith
  have hexp_bound : 1 + d ≤ Real.exp d := by
    have h := Real.add_one_le_exp d
    linarith
  have hcoef_nonneg : 0 ≤ 2 + u := by nlinarith
  have hmul_bound : (2 + u) * (1 + d) ≤ (2 + u) * Real.exp d :=
    mul_le_mul_of_nonneg_left hexp_bound hcoef_nonneg
  have hpre : 2 + v ≤ (2 + u) * (1 + d) := by
    have hprod : 0 ≤ (1 + u) * d := by
      exact mul_nonneg (by nlinarith [hu]) hd
    dsimp [d] at hprod ⊢
    nlinarith [hprod]
  have harg : 2 + v ≤ (2 + u) * Real.exp d := le_trans hpre hmul_bound
  have hmul := mul_le_mul_of_nonneg_right harg (Real.exp_nonneg (-v))
  have hfv_fu : (2 + v) * Real.exp (-v) ≤ (2 + u) * Real.exp (-u) := by
    calc
      (2 + v) * Real.exp (-v) ≤ ((2 + u) * Real.exp d) * Real.exp (-v) := hmul
      _ = (2 + u) * Real.exp (-u) := by
        rw [mul_assoc]
        rw [← Real.exp_add]
        have hd_eq : d + -v = -u := by
          dsimp [d]
          ring
        rw [hd_eq]
  unfold mu
  nlinarith

end Bench.Tier1ODE
