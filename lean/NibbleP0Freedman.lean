import NibbleP0Observable

/-! Relaxed scalar Freedman parameters and asymptotic tail/threshold bounds for `P0`:
    - `M_P0 n = n ^ (1 / 8)`
    - `V_P0 n = (2 * B0 + 1) * n ^ (5 / 4)`
    - `boundary_P0 n = n ^ (3 / 4)`
    - Positivity, variation budget containment `2 * B0 * n * M_P0 n ^ 2 ≤ V_P0 n`,
      Freedman tail `≤ 2 * n ^ (-25)`, threshold absorption `boundary_P0 n ≤ (1 / 4) * errOf n * μ_q`,
      and generic polylog-power absorption `C * (1 + log n)^k * n^δ ≤ M_P0 n` for `δ < 1 / 8`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000

open RawNibbleProcess CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibbleAsymptoticRates NibbleCertifiedG4Closure NibbleCertifiedActiveCountClosure
open NibbleP0RectangleBounds NibbleP0Observable
open Filter
open scoped BigOperators Classical Topology

namespace NibbleP0Freedman

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

/-- Relaxed per-bit jump cap `M_P0(n) = n^(1/8)`. -/
noncomputable def M_P0 (n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / 8)

/-- Relaxed cumulative predictable quadratic variation cap `V_P0(n) = (2 * B0 + 1) * n^(5/4)`. -/
noncomputable def V_P0 (n : ℕ) : ℝ := (2 * B0 + 1) * (n : ℝ) ^ ((5 : ℝ) / 4)

/-- Relaxed Freedman martingale deviation threshold `boundary_P0(n) = n^(3/4)`. -/
noncomputable def boundary_P0 (n : ℕ) : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4)

theorem B0_nonneg : (0 : ℝ) ≤ B0 := NibbleConcreteG1G2G3G4Defs.B0_nonneg

theorem M_P0_pos {n : ℕ} (hn : 1 ≤ n) : 0 < M_P0 n := by
  unfold M_P0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact Real.rpow_pos_of_pos hn_pos _

theorem V_P0_pos {n : ℕ} (hn : 1 ≤ n) : 0 < V_P0 n := by
  unfold V_P0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcoef : (0 : ℝ) < 2 * B0 + 1 := by linarith [B0_nonneg]
  exact mul_pos hcoef (Real.rpow_pos_of_pos hn_pos _)

theorem boundary_P0_pos {n : ℕ} (hn : 1 ≤ n) : 0 < boundary_P0 n := by
  unfold boundary_P0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact Real.rpow_pos_of_pos hn_pos _

/-- The sampling-mass variation budget `2 * B0 * n * M_P0(n)^2` fits inside `V_P0(n)`. -/
theorem p0_variation_budget_le_V_P0 {n : ℕ} (hn : 1 ≤ n) :
    2 * B0 * (n : ℝ) * (M_P0 n) ^ 2 ≤ V_P0 n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm2 : (n : ℝ) * (M_P0 n) ^ 2 = (n : ℝ) ^ ((5 : ℝ) / 4) := by
    unfold M_P0
    calc
      (n : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2
        = (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 8)) := by
            rw [Real.rpow_one, sq]
      _ = (n : ℝ) ^ ((1 : ℝ) + ((1 : ℝ) / 8 + (1 : ℝ) / 8)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ = (n : ℝ) ^ ((5 : ℝ) / 4) := by congr 1; norm_num
  unfold V_P0
  rw [mul_assoc, hm2]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le _)

/-- Freedman exponential tail bound `≤ 2 * n^(-25)` for `(M_P0, V_P0, boundary_P0)`. -/
theorem p0_freedman_tail_le :
    ∀ᶠ n : ℕ in atTop,
      2 * Real.exp (-(min (boundary_P0 n ^ 2 / V_P0 n) (boundary_P0 n / M_P0 n)) / 4) ≤
        2 * (n : ℝ) ^ (-25 : ℝ) := by
  have hcoef_pos : (0 : ℝ) < 2 * B0 + 1 := by linarith [B0_nonneg]
  have hlim1 : Tendsto (fun n : ℕ => (4 * (2 * B0 + 1)) * ((Real.log (n : ℝ)) ^ 3 *
      (n : ℝ) ^ (-((1 : ℝ) / 4)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_log_pow_mul_rpow_neg_atTop 3 (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
        (4 * (2 * B0 + 1))
  have hlim2 : Tendsto (fun n : ℕ => (4 : ℝ) * ((Real.log (n : ℝ)) ^ 3 *
      (n : ℝ) ^ (-((5 : ℝ) / 8)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_log_pow_mul_rpow_neg_atTop 3 (by norm_num : (0 : ℝ) < 5 / 8)).const_mul 4
  apply eventually_freedman_g4_tail_le
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hlim1.eventually_le_const zero_lt_one,
    hlim2.eventually_le_const zero_lt_one] with n hn1 h1 h2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  apply le_min
  · rw [le_div_iff₀ (V_P0_pos hn1)]
    have hb2 : boundary_P0 n ^ 2 = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      unfold boundary_P0
      rw [sq, ← Real.rpow_add hn_pos]
      congr 1; norm_num
    rw [hb2]
    unfold V_P0
    have hsplit : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((5 : ℝ) / 4) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    rw [hsplit]
    have hmul : 4 * Real.log (n : ℝ) ^ 3 * (2 * B0 + 1) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpos : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
      have hinv : (n : ℝ) ^ (-((1 : ℝ) / 4)) * (n : ℝ) ^ ((1 : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add hn_pos]; simp
      have h1' := mul_le_mul_of_nonneg_right h1 hpos.le
      calc
        4 * Real.log (n : ℝ) ^ 3 * (2 * B0 + 1)
          = 4 * (2 * B0 + 1) * (Real.log (n : ℝ) ^ 3 *
              ((n : ℝ) ^ (-((1 : ℝ) / 4)) * (n : ℝ) ^ ((1 : ℝ) / 4))) := by rw [hinv]; ring
        _ = 4 * (2 * B0 + 1) * (Real.log (n : ℝ) ^ 3 * (n : ℝ) ^ (-((1 : ℝ) / 4))) *
              (n : ℝ) ^ ((1 : ℝ) / 4) := by ring
        _ ≤ 1 * (n : ℝ) ^ ((1 : ℝ) / 4) := h1'
        _ = (n : ℝ) ^ ((1 : ℝ) / 4) := one_mul _
    calc
      4 * Real.log (n : ℝ) ^ 3 * ((2 * B0 + 1) * (n : ℝ) ^ ((5 : ℝ) / 4))
        = (4 * Real.log (n : ℝ) ^ 3 * (2 * B0 + 1)) * (n : ℝ) ^ ((5 : ℝ) / 4) := by ring
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((5 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hn_pos.le _)
  · rw [le_div_iff₀ (M_P0_pos hn1)]
    unfold boundary_P0 M_P0
    have hsplit : (n : ℝ) ^ ((3 : ℝ) / 4) = (n : ℝ) ^ ((5 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    rw [hsplit]
    have hmul : 4 * Real.log (n : ℝ) ^ 3 ≤ (n : ℝ) ^ ((5 : ℝ) / 8) := by
      have hpos : 0 < (n : ℝ) ^ ((5 : ℝ) / 8) := Real.rpow_pos_of_pos hn_pos _
      have hinv : (n : ℝ) ^ (-((5 : ℝ) / 8)) * (n : ℝ) ^ ((5 : ℝ) / 8) = 1 := by
        rw [← Real.rpow_add hn_pos]; simp
      have h2' := mul_le_mul_of_nonneg_right h2 hpos.le
      calc
        4 * Real.log (n : ℝ) ^ 3
          = 4 * (Real.log (n : ℝ) ^ 3 *
              ((n : ℝ) ^ (-((5 : ℝ) / 8)) * (n : ℝ) ^ ((5 : ℝ) / 8))) := by rw [hinv]; ring
        _ = 4 * (Real.log (n : ℝ) ^ 3 * (n : ℝ) ^ (-((5 : ℝ) / 8))) *
              (n : ℝ) ^ ((5 : ℝ) / 8) := by ring
        _ ≤ 1 * (n : ℝ) ^ ((5 : ℝ) / 8) := h2'
        _ = (n : ℝ) ^ ((5 : ℝ) / 8) := one_mul _
    exact mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hn_pos.le _)

/-- Eventually for all active target rounds `q < R₀ n`,
    `boundary_P0 n ≤ (1 / 4) * errOf n * μ_q`. -/
theorem eventually_boundary_P0_le_quarter_err_mu :
    ∀ᶠ n : ℕ in atTop, ∀ q < R₀ n,
      boundary_P0 n ≤ (1 / 4) * errOf n * ((((sc₀ n).rectangle q).card : ℝ) / (n : ℝ)) := by
  obtain ⟨cRect, hc_pos, hmu⟩ := eventually_p0_mu_lower
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / 4 - (14 : ℝ) / 100 * eta0 := by
    norm_num [eta0]
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((1 : ℝ) / 4 - (14 : ℝ) / 100 * eta0)))
      atTop (𝓝 0) :=
    tendsto_natCast_rpow_neg_atTop hexp_pos
  filter_upwards [eventually_ge_atTop (1 : ℕ), hmu,
    hlim.eventually_le_const (show (0 : ℝ) < cRect / 4 by positivity)] with n hn1 hmu_n hle q hq
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmu_q : cRect * (n : ℝ) ≤ (((sc₀ n).rectangle q).card : ℝ) / (n : ℝ) := hmu_n q hq
  have herr_nn : 0 ≤ (1 / 4 : ℝ) * errOf n := mul_nonneg (by norm_num) (errOf_nonneg n)
  have hstep1 : (cRect / 4) * (errOf n * (n : ℝ)) ≤
      (1 / 4) * errOf n * ((((sc₀ n).rectangle q).card : ℝ) / (n : ℝ)) := by
    calc
      (cRect / 4) * (errOf n * (n : ℝ))
        = (1 / 4) * errOf n * (cRect * (n : ℝ)) := by ring
      _ ≤ (1 / 4) * errOf n * ((((sc₀ n).rectangle q).card : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hmu_q herr_nn
  have hstep2 : boundary_P0 n ≤ (cRect / 4) * (errOf n * (n : ℝ)) := by
    unfold boundary_P0 errOf
    have hsplit : (n : ℝ) ^ ((3 : ℝ) / 4) =
        (n : ℝ) ^ (-((1 : ℝ) / 4 - (14 : ℝ) / 100 * eta0)) *
          ((n : ℝ) ^ (-(0.14 * eta0)) * (n : ℝ)) := by
      calc
        (n : ℝ) ^ ((3 : ℝ) / 4)
          = (n : ℝ) ^ (-((1 : ℝ) / 4 - (14 : ℝ) / 100 * eta0) + (-(0.14 * eta0) + (1 : ℝ))) := by
              congr 1; norm_num [eta0]
        _ = (n : ℝ) ^ (-((1 : ℝ) / 4 - (14 : ℝ) / 100 * eta0)) *
              ((n : ℝ) ^ (-(0.14 * eta0)) * (n : ℝ) ^ (1 : ℝ)) := by
              rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (-((1 : ℝ) / 4 - (14 : ℝ) / 100 * eta0)) *
              ((n : ℝ) ^ (-(0.14 * eta0)) * (n : ℝ)) := by
              rw [Real.rpow_one]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hle (mul_nonneg (Real.rpow_nonneg hn_pos.le _) hn_pos.le)
  exact hstep2.trans hstep1

/-- Generic polylog-power absorption into `M_P0 n = n^(1/8)` for any `δ < 1 / 8`. -/
theorem eventually_polylog_rpow_le_M_P0 (C : ℝ) (k : ℕ) {δ : ℝ} (hδ : δ < (1 : ℝ) / 8) :
    ∀ᶠ n : ℕ in atTop,
      C * (1 + Real.log (n : ℝ)) ^ k * (n : ℝ) ^ δ ≤ M_P0 n := by
  have hgap : (0 : ℝ) < (1 : ℝ) / 8 - δ := sub_pos.mpr hδ
  have hlim_pow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((1 : ℝ) / 8 - δ))) atTop (𝓝 0) :=
    tendsto_natCast_rpow_neg_atTop hgap
  have hlim_log : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-((1 : ℝ) / 8 - δ)))
      atTop (𝓝 0) :=
    tendsto_log_pow_mul_rpow_neg_atTop k hgap
  have hlim : Tendsto (fun n : ℕ => (|C| * (2 : ℝ) ^ k) *
      ((n : ℝ) ^ (-((1 : ℝ) / 8 - δ)) + (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-((1 : ℝ) / 8 - δ))))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hlim_pow.add hlim_log).const_mul (|C| * (2 : ℝ) ^ k)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hlim.eventually_le_const zero_lt_one] with n hn1 hle
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have h1log_le : (1 + Real.log (n : ℝ)) ^ k ≤ (2 : ℝ) ^ k * (1 + (Real.log (n : ℝ)) ^ k) := by
    have hmax : 1 + Real.log (n : ℝ) ≤ 2 * max 1 (Real.log (n : ℝ)) := by
      have h1 : (1 : ℝ) ≤ max 1 (Real.log (n : ℝ)) := le_max_left _ _
      have h2 : Real.log (n : ℝ) ≤ max 1 (Real.log (n : ℝ)) := le_max_right _ _
      linarith
    have hpow : (1 + Real.log (n : ℝ)) ^ k ≤ (2 * max 1 (Real.log (n : ℝ))) ^ k :=
      pow_le_pow_left₀ (by linarith) hmax k
    rw [mul_pow] at hpow
    have hm : (max 1 (Real.log (n : ℝ))) ^ k ≤ 1 + (Real.log (n : ℝ)) ^ k := by
      rcases le_total 1 (Real.log (n : ℝ)) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hlog_nn k]
    exact hpow.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hsplit : (n : ℝ) ^ δ = (n : ℝ) ^ (-((1 : ℝ) / 8 - δ)) * M_P0 n := by
    unfold M_P0
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  calc
    C * (1 + Real.log (n : ℝ)) ^ k * (n : ℝ) ^ δ
      ≤ |C| * (1 + Real.log (n : ℝ)) ^ k * (n : ℝ) ^ δ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (by linarith) k))
          (Real.rpow_nonneg hn_pos.le _)
    _ ≤ |C| * ((2 : ℝ) ^ k * (1 + (Real.log (n : ℝ)) ^ k)) * (n : ℝ) ^ δ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1log_le (abs_nonneg C))
          (Real.rpow_nonneg hn_pos.le _)
    _ = (|C| * (2 : ℝ) ^ k) *
          ((n : ℝ) ^ (-((1 : ℝ) / 8 - δ)) + (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-((1 : ℝ) / 8 - δ))) *
          M_P0 n := by
        rw [hsplit]; ring
    _ ≤ 1 * M_P0 n := mul_le_mul_of_nonneg_right hle (M_P0_pos hn1).le
    _ = M_P0 n := one_mul _

end NibbleP0Freedman
