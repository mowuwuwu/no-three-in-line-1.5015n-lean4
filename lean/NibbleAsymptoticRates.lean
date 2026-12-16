import NibbleConcreteInstantiation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Concrete asymptotic convergence rates for §4.4–4.6:
1. Elementary polylog / negative-power limits `(Real.log n)^k * n^(-c) → 0` for `c > 0`.
2. Automated `Tendsto ... atTop (𝓝 0)` discharge for `certifiedRounds η n` round-failure
   sums and §4.6 average conflict deletion `O(n^(-c) (log n)^k) → 0`.
3. `certified_eventually_target_of_poly_rates`: discharges all three limit
   hypotheses of `NibbleConcreteInstantiation.certified_eventually_target_of_budgets`
   from explicit polynomial/polylog bounds. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open NibbleConcreteInstantiation CertificateScheduleSetup
open Filter
open scoped BigOperators Topology Classical

namespace NibbleAsymptoticRates

section PolylogLimits

theorem tendsto_natCast_rpow_neg_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-c)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop

theorem tendsto_log_pow_mul_rpow_neg_atTop (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-c)) atTop (𝓝 0) := by
  let ε : ℝ := c / (2 * ((k : ℝ) + 1))
  have hε : 0 < ε := by positivity
  have hbound : ∀ᶠ n : ℕ in atTop,
      0 ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-c) ∧
        (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-c) ≤ ε⁻¹ ^ k * (n : ℝ) ^ (-(c / 2)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ ε / ε :=
      Real.log_le_rpow_div hn_pos.le hε
    have hpow : (Real.log (n : ℝ)) ^ k ≤ ((n : ℝ) ^ ε / ε) ^ k :=
      pow_le_pow_left₀ hlog_nn hlog_le k
    have hpow_eq : ((n : ℝ) ^ ε / ε) ^ k = ε⁻¹ ^ k * (n : ℝ) ^ ((k : ℝ) * ε) := by
      rw [div_pow, div_eq_mul_inv, inv_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε) k,
        ← Real.rpow_mul hn_pos.le, mul_comm ε (k : ℝ)]
      ring
    have hkε : (k : ℝ) * ε ≤ c / 2 := by
      have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      calc
        (k : ℝ) * ε = (k : ℝ) * (c / (2 * ((k : ℝ) + 1))) := rfl
        _ ≤ ((k : ℝ) + 1) * (c / (2 * ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hk1 (by positivity)
        _ = c / 2 := by
            have hne : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
    have hrpow_le : (n : ℝ) ^ ((k : ℝ) * ε) ≤ (n : ℝ) ^ (c / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hkε
    refine ⟨mul_nonneg (pow_nonneg hlog_nn k) (Real.rpow_nonneg hn_pos.le _), ?_⟩
    calc
      (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-c)
          ≤ (ε⁻¹ ^ k * (n : ℝ) ^ ((k : ℝ) * ε)) * (n : ℝ) ^ (-c) :=
            mul_le_mul_of_nonneg_right (hpow.trans_eq hpow_eq) (Real.rpow_nonneg hn_pos.le _)
      _ ≤ (ε⁻¹ ^ k * (n : ℝ) ^ (c / 2)) * (n : ℝ) ^ (-c) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
              (Real.rpow_nonneg hn_pos.le _)
      _ = ε⁻¹ ^ k * ((n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-c)) := by ring
      _ = ε⁻¹ ^ k * (n : ℝ) ^ (-(c / 2)) := by
            rw [← Real.rpow_add hn_pos]
            congr 2
            ring_nf
  have hlim : Tendsto (fun n : ℕ => ε⁻¹ ^ k * (n : ℝ) ^ (-(c / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_natCast_rpow_neg_atTop (half_pos hc)).const_mul (ε⁻¹ ^ k)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

theorem tendsto_zero_of_eventually_nonneg_le {f g : ℕ → ℝ}
    (hf0 : ∀ᶠ n in atTop, 0 ≤ f n) (hfg : ∀ᶠ n in atTop, f n ≤ g n)
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg hf0 hfg

end PolylogLimits

section CertifiedRateDischarge

/-- If per-round failure bounds satisfy `0 ≤ ε_i n t ≤ C * n^(-b)` with `η / 5 < b`,
then `∑ t < certifiedRounds η n, (ε1 n t + ε2 n t + ε3 n t + ε4 n t) → 0`. -/
theorem certified_round_budget_tendsto_zero {η C b : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) (hb : η / 5 < b)
    (ε1 ε2 ε3 ε4 : ℕ → ℕ → ℝ)
    (hnn : ∀ᶠ n in atTop, ∀ t < certifiedRounds η n,
      0 ≤ ε1 n t + ε2 n t + ε3 n t + ε4 n t)
    (hle : ∀ᶠ n in atTop, ∀ t < certifiedRounds η n,
      ε1 n t + ε2 n t + ε3 n t + ε4 n t ≤ C * (n : ℝ) ^ (-b)) :
    Tendsto (fun n => ∑ t ∈ Finset.range (certifiedRounds η n),
        (ε1 n t + ε2 n t + ε3 n t + ε4 n t)) atTop (𝓝 0) := by
  let D : ℝ := (certifiedStages.map NibbleRectanglePlan.RectangleStage.density).sum
  let L : ℝ := (certifiedStages.length : ℝ)
  have hD : 0 ≤ D := List.sum_nonneg fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact certifiedStages_density_nonneg r hr
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hgap : 0 < b - η / 5 := sub_pos.mpr hb
  let dom : ℕ → ℝ := fun n =>
    (D * C) * (n : ℝ) ^ (-(b - η / 5)) + (L * C) * (n : ℝ) ^ (-b)
  have hdom_lim : Tendsto dom atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (D * C) * (n : ℝ) ^ (-(b - η / 5))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop hgap).const_mul (D * C)
    have h2 : Tendsto (fun n : ℕ => (L * C) * (n : ℝ) ^ (-b)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_natCast_rpow_neg_atTop (lt_trans (by positivity) hb)).const_mul (L * C)
    simpa only [add_zero] using h1.add h2
  refine tendsto_zero_of_eventually_nonneg_le ?_ ?_ hdom_lim
  · filter_upwards [hnn] with n hn
    exact Finset.sum_nonneg fun t ht => hn t (Finset.mem_range.mp ht)
  · filter_upwards [hle, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hsum :
        (∑ t ∈ Finset.range (certifiedRounds η n), (ε1 n t + ε2 n t + ε3 n t + ε4 n t)) ≤
          (certifiedRounds η n : ℝ) * (C * (n : ℝ) ^ (-b)) := by
      calc
        _ ≤ ∑ _t ∈ Finset.range (certifiedRounds η n), (C * (n : ℝ) ^ (-b)) :=
            Finset.sum_le_sum fun t ht => hn t (Finset.mem_range.mp ht)
        _ = (certifiedRounds η n : ℝ) * (C * (n : ℝ) ^ (-b)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hR := certifiedSchedule_round_count_le η n
    have hCn_nn : 0 ≤ C * (n : ℝ) ^ (-b) := mul_nonneg hC (Real.rpow_nonneg hn_pos.le _)
    calc
      (∑ t ∈ Finset.range (certifiedRounds η n), (ε1 n t + ε2 n t + ε3 n t + ε4 n t))
          ≤ (certifiedRounds η n : ℝ) * (C * (n : ℝ) ^ (-b)) := hsum
      _ ≤ ((n : ℝ) ^ (η / 5) * D + L) * (C * (n : ℝ) ^ (-b)) :=
          mul_le_mul_of_nonneg_right hR hCn_nn
      _ = (D * C) * ((n : ℝ) ^ (η / 5) * (n : ℝ) ^ (-b)) + (L * C) * (n : ℝ) ^ (-b) := by ring
      _ = dom n := by
          rw [← Real.rpow_add hn_pos]
          dsimp [dom]
          congr 3
          ring_nf

/-- If per-round conflict deletion caps satisfy `0 ≤ stepCap n t ≤ C * n^(1 - η/5 - c) * (log n)^k`
with `c > 0`, then `(∑ t < certifiedRounds η n, stepCap n t) / n → 0`. -/
theorem certified_conflict_avg_tendsto_zero {η C c : ℝ} (k : ℕ)
    (hη : 0 < η) (hC : 0 ≤ C) (hc : 0 < c)
    (stepCap : ℕ → ℕ → ℝ)
    (hnn : ∀ᶠ n in atTop, ∀ t < certifiedRounds η n, 0 ≤ stepCap n t)
    (hle : ∀ᶠ n in atTop, ∀ t < certifiedRounds η n,
      stepCap n t ≤ C * (n : ℝ) ^ (1 - η / 5 - c) * (Real.log (n : ℝ)) ^ k) :
    Tendsto (fun n => (∑ t ∈ Finset.range (certifiedRounds η n), stepCap n t) / n)
      atTop (𝓝 0) := by
  let D : ℝ := (certifiedStages.map NibbleRectanglePlan.RectangleStage.density).sum
  let L : ℝ := (certifiedStages.length : ℝ)
  have hD : 0 ≤ D := List.sum_nonneg fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact certifiedStages_density_nonneg r hr
  have hL : 0 ≤ L := Nat.cast_nonneg _
  let dom : ℕ → ℝ := fun n =>
    (D * C) * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-c)) +
      (L * C) * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(η / 5 + c)))
  have hdom_lim : Tendsto dom atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (D * C) * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-c)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_log_pow_mul_rpow_neg_atTop k hc).const_mul (D * C)
    have h2 : Tendsto (fun n : ℕ =>
          (L * C) * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(η / 5 + c)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_log_pow_mul_rpow_neg_atTop k (show 0 < η / 5 + c by linarith)).const_mul (L * C)
    simpa only [add_zero] using h1.add h2
  refine tendsto_zero_of_eventually_nonneg_le ?_ ?_ hdom_lim
  · filter_upwards [hnn, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    exact div_nonneg (Finset.sum_nonneg fun t ht => hn t (Finset.mem_range.mp ht)) hn_pos.le
  · filter_upwards [hle, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1R
    have hstep_nn : 0 ≤ C * (n : ℝ) ^ (1 - η / 5 - c) * (Real.log (n : ℝ)) ^ k :=
      mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hn_pos.le _)) (pow_nonneg hlog_nn k)
    have hsum :
        (∑ t ∈ Finset.range (certifiedRounds η n), stepCap n t) ≤
          (certifiedRounds η n : ℝ) * (C * (n : ℝ) ^ (1 - η / 5 - c) * (Real.log (n : ℝ)) ^ k) := by
      calc
        _ ≤ ∑ _t ∈ Finset.range (certifiedRounds η n),
              (C * (n : ℝ) ^ (1 - η / 5 - c) * (Real.log (n : ℝ)) ^ k) :=
            Finset.sum_le_sum fun t ht => hn t (Finset.mem_range.mp ht)
        _ = (certifiedRounds η n : ℝ) *
              (C * (n : ℝ) ^ (1 - η / 5 - c) * (Real.log (n : ℝ)) ^ k) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hR := certifiedSchedule_round_count_le η n
    calc
      (∑ t ∈ Finset.range (certifiedRounds η n), stepCap n t) / (n : ℝ)
          ≤ ((certifiedRounds η n : ℝ) *
              (C * (n : ℝ) ^ (1 - η / 5 - c) * (Real.log (n : ℝ)) ^ k)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hsum hn_pos.le
      _ ≤ (((n : ℝ) ^ (η / 5) * D + L) *
              (C * (n : ℝ) ^ (1 - η / 5 - c) * (Real.log (n : ℝ)) ^ k)) / (n : ℝ) := by
            apply div_le_div_of_nonneg_right _ hn_pos.le
            exact mul_le_mul_of_nonneg_right hR hstep_nn
      _ = (D * C) * ((Real.log (n : ℝ)) ^ k * ((n : ℝ) ^ (η / 5) * (n : ℝ) ^ (1 - η / 5 - c) * (n : ℝ)⁻¹)) +
          (L * C) * ((Real.log (n : ℝ)) ^ k * ((n : ℝ) ^ (1 - η / 5 - c) * (n : ℝ)⁻¹)) := by
            ring
      _ = dom n := by
            have hinv : (n : ℝ)⁻¹ = (n : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
            rw [hinv, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            dsimp [dom]
            congr 3 <;> ring_nf

/-- Final polynomial/polylog-rate entry point: discharges all three asymptotic limit
obligations of `NibbleConcreteInstantiation.certified_eventually_target_of_budgets`
from explicit polynomial/polylog decay rates. -/
theorem certified_eventually_target_of_poly_rates
    (cutoff : ℕ) {η C_bad b C_raw c_raw C_del c_del : ℝ} (k_del : ℕ)
    (hη : 0 < η) (hC_bad : 0 ≤ C_bad) (hb : η / 5 < b)
    (_hC_raw : 0 ≤ C_raw) (hc_raw : 0 < c_raw)
    (hC_del : 0 ≤ C_del) (hc_del : 0 < c_del)
    (G1 G2 G3 G4 : ℕ → ℕ → State → Prop)
    (ε1 ε2 ε3 ε4 stepCap : ℕ → ℕ → ℝ)
    (δraw : ℕ → ℝ)
    (hBadRate : ∀ᶠ n in atTop, ∀ t < certifiedRounds η n,
      ε1 n t + ε2 n t + ε3 n t + ε4 n t ≤ C_bad * (n : ℝ) ^ (-b))
    (hRawRate : ∀ᶠ n in atTop, 0 ≤ δraw n ∧ δraw n ≤ C_raw * (n : ℝ) ^ (-c_raw))
    (hDelRate : ∀ᶠ n in atTop, ∀ t < certifiedRounds η n,
      stepCap n t ≤ C_del * (n : ℝ) ^ (1 - η / 5 - c_del) * (Real.log (n : ℝ)) ^ k_del)
    (hBudgets : ∀ᶠ n in atTop,
      (∀ t, 0 ≤ ε1 n t) ∧ (∀ t, 0 ≤ ε2 n t) ∧
      (∀ t, 0 ≤ ε3 n t) ∧ (∀ t, 0 ≤ ε4 n t) ∧ (∀ t, 0 ≤ stepCap n t) ∧
      (G1 n 0 initial ∧ G2 n 0 initial ∧ G3 n 0 initial ∧ G4 n 0 initial) ∧
      (∀ t s bits,
        (G1 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits) ∧
         G2 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits) ∧
         G3 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits) ∧
         G4 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)) →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s)) ∧
      (∀ t < certifiedRounds η n, ∀ s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
          roundLaw (certifiedSchedule cutoff η n) t s bits *
            (if G1 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε1 n t) ∧
      (∀ t < certifiedRounds η n, ∀ s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
          roundLaw (certifiedSchedule cutoff η n) t s bits *
            (if G2 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε2 n t) ∧
      (∀ t < certifiedRounds η n, ∀ s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
          roundLaw (certifiedSchedule cutoff η n) t s bits *
            (if G3 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε3 n t) ∧
      (∀ t < certifiedRounds η n, ∀ s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
        (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
        (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
          roundLaw (certifiedSchedule cutoff η n) t s bits *
            (if G4 n (t + 1) (transition (certifiedSchedule cutoff η n) t s bits)
             then (0 : ℝ) else 1)) ≤ ε4 n t))
    (hRaw : ∀ᶠ n in atTop, ∀ out : State,
      (G1 n (certifiedRounds η n) out ∧ G2 n (certifiedRounds η n) out ∧
       G3 n (certifiedRounds η n) out ∧ G4 n (certifiedRounds η n) out) →
      (1 - δraw n) * (144193 / 96000 : ℝ) * n ≤ (out.raw.card : ℝ))
    (hDelStep : ∀ᶠ n in atTop, ∀ t s, Reachable (certifiedSchedule cutoff η n) t 0 initial s →
      (G1 n t s ∧ G2 n t s ∧ G3 n t s ∧ G4 n t s) →
      (∑ bits : (certifiedSchedule cutoff η n).grid → Bool,
        roundLaw (certifiedSchedule cutoff η n) t s bits *
          (((transition (certifiedSchedule cutoff η n) t s bits).raw \
            retained (transition (certifiedSchedule cutoff η n) t s bits)).card : ℝ)) ≤
        ((s.raw \ retained s).card : ℝ) + stepCap n t) :
    ∀ᶠ n in atTop, GridDensityTarget.target n := by
  have hBadLim : Tendsto (fun n => ∑ t ∈ Finset.range (certifiedRounds η n),
      (ε1 n t + ε2 n t + ε3 n t + ε4 n t)) atTop (𝓝 0) := by
    refine certified_round_budget_tendsto_zero hη hC_bad hb ε1 ε2 ε3 ε4 ?_ hBadRate
    filter_upwards [hBudgets] with n hb' t _
    exact add_nonneg (add_nonneg (add_nonneg (hb'.1 t) (hb'.2.1 t)) (hb'.2.2.1 t)) (hb'.2.2.2.1 t)
  have hRawLim : Tendsto δraw atTop (𝓝 0) := by
    refine tendsto_zero_of_eventually_nonneg_le
      (hRawRate.mono fun _ h => h.1) (hRawRate.mono fun _ h => h.2) ?_
    simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop hc_raw).const_mul C_raw
  have hDelLim : Tendsto (fun n => (∑ t ∈ Finset.range (certifiedRounds η n), stepCap n t) / n)
      atTop (𝓝 0) := by
    refine certified_conflict_avg_tendsto_zero k_del hη hC_del hc_del stepCap ?_ hDelRate
    filter_upwards [hBudgets] with n hb' t _
    exact hb'.2.2.2.2.1 t
  exact certified_eventually_target_of_budgets cutoff η G1 G2 G3 G4 ε1 ε2 ε3 ε4 stepCap δraw
    hBadLim hRawLim hDelLim hBudgets hRaw hDelStep

end CertifiedRateDischarge

end NibbleAsymptoticRates
