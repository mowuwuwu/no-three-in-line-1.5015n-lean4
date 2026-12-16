import NibbleCertifiedG4Closure

open Filter NibbleAsymptoticRates NibbleConcreteG1G2G3G4Defs NibbleCertifiedG4Closure
open scoped Topology

namespace NibbleG4FreedmanRates

private theorem eventually_polylog_le_power (m : ℕ) {C c β γ : ℝ}
    (hc : 0 < c) (hexp : β < γ) :
    ∀ᶠ n : ℕ in atTop, C * (Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-γ) ≤ c * (n : ℝ) ^ (-β) := by
  have ht := (tendsto_log_pow_mul_rpow_neg_atTop m (sub_pos.mpr hexp)).const_mul C
  have he : Tendsto (fun n : ℕ => C * ((Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-(γ - β)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht
  filter_upwards [he.eventually_le_const hc, eventually_gt_atTop (0 : ℕ)] with n h hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ = C * (Real.log (n : ℝ)) ^ m * ((n : ℝ) ^ (-(γ - β)) * (n : ℝ) ^ (-β)) := by
      rw [← Real.rpow_add hnR, show -(γ - β) + -β = -γ by ring]
    _ = C * ((Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-(γ - β))) * (n : ℝ) ^ (-β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hnR.le _)

/-- Supplies the numerical G4 Freedman tail once the actual jump and
predictable variation have the manuscript's power-logarithmic bounds. -/
theorem eventually_g4_tail_of_variation_rates
    (M V threshold : ℕ → ℝ) (jumpLogs varLogs : ℕ) {CM CV c β : ℝ}
    (hc : 0 < c) (hβmax : β ≤ eta0 / 18)
    (hcaps : ∀ᶠ n : ℕ in atTop,
      0 < M n ∧ M n ≤ CM * (Real.log (n : ℝ)) ^ jumpLogs * (n : ℝ) ^ (-(eta0 / 8)) ∧
      0 < V n ∧ V n ≤ CV * (Real.log (n : ℝ)) ^ varLogs * (n : ℝ) ^ (-(eta0 / 8)) ∧
      c * (n : ℝ) ^ (-β) ≤ threshold n) :
    ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-(min (threshold n ^ 2 / V n) (threshold n / M n)) / 4) ≤
      2 * (n : ℝ) ^ (-25 : ℝ) := by
  have hβ₁ : β < eta0 / 8 := by norm_num [eta0] at hβmax ⊢; linarith
  have hβ₂ : 2 * β < eta0 / 8 := by norm_num [eta0] at hβmax ⊢; linarith
  have hm := eventually_polylog_le_power (jumpLogs + 3) (C := 4 * CM) (c := c) hc hβ₁
  have hv := eventually_polylog_le_power (varLogs + 3) (C := 4 * CV) (c := c ^ 2)
    (by positivity) hβ₂
  apply eventually_freedman_g4_tail_le
  filter_upwards [hcaps, hm, hv, eventually_ge_atTop (1 : ℕ)] with n caps hmn hvn hn
  obtain ⟨hM, hmCap, hV, hvCap, hthreshold⟩ := caps
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hcoef : 0 ≤ 4 * Real.log (n : ℝ) ^ 3 := by positivity
  apply le_min
  · apply (le_div_iff₀ hV).mpr
    calc
      _ ≤ (4 * Real.log (n : ℝ) ^ 3) *
          (CV * (Real.log (n : ℝ)) ^ varLogs * (n : ℝ) ^ (-(eta0 / 8))) :=
        mul_le_mul_of_nonneg_left hvCap hcoef
      _ = 4 * CV * (Real.log (n : ℝ)) ^ (varLogs + 3) * (n : ℝ) ^ (-(eta0 / 8)) := by rw [pow_add]; ring
      _ ≤ c ^ 2 * (n : ℝ) ^ (-(2 * β)) := hvn
      _ = (c * (n : ℝ) ^ (-β)) ^ 2 := by
        rw [mul_pow, pow_two ((n : ℝ) ^ (-β)), ← Real.rpow_add hnPos, show -β + -β = -(2 * β) by ring]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hthreshold 2
  · apply (le_div_iff₀ hM).mpr
    calc
      _ ≤ (4 * Real.log (n : ℝ) ^ 3) *
          (CM * (Real.log (n : ℝ)) ^ jumpLogs * (n : ℝ) ^ (-(eta0 / 8))) :=
        mul_le_mul_of_nonneg_left hmCap hcoef
      _ = 4 * CM * (Real.log (n : ℝ)) ^ (jumpLogs + 3) * (n : ℝ) ^ (-(eta0 / 8)) := by rw [pow_add]; ring
      _ ≤ _ := hmn.trans hthreshold

end NibbleG4FreedmanRates
