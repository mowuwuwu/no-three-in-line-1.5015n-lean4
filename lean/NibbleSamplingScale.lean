import RawNibbleProcess
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The usable (G4) lower bound on the compensator implies the exact
unclipped sampling formula and the two power bounds used in §4.2. -/

open GridLineSupports RawNibbleProcess

namespace NibbleSamplingScale

theorem scale_bounds {n δ Z α η : ℝ} (hn : 1 ≤ n) (hη : 0 < η)
    (hα : α ≤ 1 - η) (hδ : δ ≤ n ^ (-η / 5))
    (hZ : n ^ (-α - η / 10) ≤ Z) :
    1 / (n * Z) ≤ n ^ (-(9 * η / 10)) ∧
      δ / (n * Z) ≤ n ^ (-(11 * η / 10)) := by
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  have hden : n ^ (1 - α - η / 10) ≤ n * Z := by
    rw [show 1 - α - η / 10 = 1 + (-α - η / 10) by ring,
      Real.rpow_add hnpos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hZ hnpos.le
  have hp : 0 < n ^ (1 - α - η / 10) := Real.rpow_pos_of_pos hnpos _
  constructor
  · calc
      _ ≤ 1 / n ^ (1 - α - η / 10) := div_le_div_of_nonneg_left zero_le_one hp hden
      _ = n ^ (-(1 - α - η / 10)) := by rw [Real.rpow_neg hnpos.le, one_div]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  · calc
      _ ≤ n ^ (-η / 5) / (n * Z) :=
        div_le_div_of_nonneg_right hδ (hp.le.trans hden)
      _ ≤ n ^ (-η / 5) / n ^ (1 - α - η / 10) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hnpos.le _) hp hden
      _ = n ^ (-η / 5 - (1 - α - η / 10)) := (Real.rpow_sub hnpos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)

theorem sampling_unclipped_and_le (sc : Schedule) (t : ℕ) (s : State) (v : Point)
    {α η : ℝ} (hv : v ∈ candidates sc t s) (hn : 1 ≤ (sc.side : ℝ)) (hη : 0 < η)
    (hα : α ≤ 1 - η) (hδ : sc.increment t ≤ (sc.side : ℝ) ^ (-η / 5))
    (hZ : (sc.side : ℝ) ^ (-α - η / 10) ≤ compensator sc t s v) :
    sampling sc t s v = sc.increment t / ((sc.side : ℝ) * compensator sc t s v) ∧
      sampling sc t s v ≤ (sc.side : ℝ) ^ (-(11 * η / 10)) := by
  have hbound := (scale_bounds hn hη hα hδ hZ).2
  have hpow : (sc.side : ℝ) ^ (-(11 * η / 10)) ≤ 1 := by
    rw [← Real.rpow_zero (sc.side : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have heq := sampling_eq_ratio sc t s v hv (hbound.trans hpow)
  exact ⟨heq, heq.symm ▸ hbound⟩

end NibbleSamplingScale
