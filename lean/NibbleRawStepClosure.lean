import NibbleConcreteG1G2G3G4Defs

/-! Unconditional §4.6 step-concentration closure (`hRawStep` and `hStepRate`)
on `certifiedSchedule cutoff0 eta0`:
1. Truncated round expectation `roundExpTrunc` keeps rounds with `μ ≥ n^(1/2)`.
2. `step_concentration_tail_le`: per-round failure probability is at most
   `2 * exp(-(1/4) * n^(1/4))`, and the `certifiedRounds`-summed failure
   probability vanishes as `n → ∞`.
3. `sum_roundExpTrunc_ge_sub_sqrt`: total truncated expectation differs from
   the full sampling sum by at most `certifiedRounds * n^(1/2) = o(n)`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open NibbleConcreteInstantiation CertificateScheduleSetup NibbleAsymptoticRates
open NibbleG1G2Closure NibbleRawCountClosure NibbleConcreteG1G2G3G4Defs
open Filter
open scoped BigOperators Topology Classical

namespace NibbleRawStepClosure

noncomputable def roundExpTrunc (n t : ℕ) (s : State) : ℝ :=
  let μ := ∑ v ∈ candidates (certifiedSchedule cutoff0 eta0 n) t s,
    sampling (certifiedSchedule cutoff0 eta0 n) t s v
  if (n : ℝ) ^ (1 / 2 : ℝ) ≤ μ then μ else 0

noncomputable def deltaStep (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(1 / 8 : ℝ))

theorem roundExpTrunc_nonneg (n t : ℕ) (s : State)
    (hinc : 0 ≤ (certifiedSchedule cutoff0 eta0 n).increment t)
    (hshort : ∀ v, 0 ≤ (certifiedSchedule cutoff0 eta0 n).shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v) :
    0 ≤ roundExpTrunc n t s := by
  unfold roundExpTrunc
  dsimp only
  split_ifs
  · exact Finset.sum_nonneg fun v _ =>
      sampling_nonneg (certifiedSchedule cutoff0 eta0 n) t s v hinc (hshort v) (hlong v)
  · exact le_rfl

theorem sum_roundExpTrunc_ge_sub_sqrt (n : ℕ) (f : ℕ → State) :
    (∑ t ∈ Finset.range (certifiedRounds eta0 n),
      ∑ v ∈ candidates (certifiedSchedule cutoff0 eta0 n) t (f t),
        sampling (certifiedSchedule cutoff0 eta0 n) t (f t) v) -
      (certifiedRounds eta0 n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤
    ∑ t ∈ Finset.range (certifiedRounds eta0 n), roundExpTrunc n t (f t) := by
  have hterm : ∀ t ∈ Finset.range (certifiedRounds eta0 n),
      (∑ v ∈ candidates (certifiedSchedule cutoff0 eta0 n) t (f t),
        sampling (certifiedSchedule cutoff0 eta0 n) t (f t) v) - (n : ℝ) ^ (1 / 2 : ℝ) ≤
        roundExpTrunc n t (f t) := by
    intro t _
    unfold roundExpTrunc
    dsimp only
    split_ifs with h
    · linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 2 : ℝ)]
    · linarith
  have hsum := Finset.sum_le_sum hterm
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum

theorem step_concentration_tail_le_schedule (sc : Schedule) (n t : ℕ) (s : State) (hn : 1 ≤ n)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v) :
    let μ := ∑ v ∈ candidates sc t s, sampling sc t s v
    let roundExp := if (n : ℝ) ^ (1 / 2 : ℝ) ≤ μ then μ else 0
    (∑ bits : sc.grid → Bool,
      roundLaw sc t s bits *
        (if ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) <
            (1 - deltaStep n) * roundExp
         then (1 : ℝ) else 0)) ≤
      2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
  intro μ roundExp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  dsimp only [roundExp]
  split_ifs with hμ
  · have hδ0 : 0 ≤ deltaStep n := Real.rpow_nonneg hn_pos.le _
    have hδ1 : deltaStep n ≤ 1 := by
      unfold deltaStep
      rw [← Real.rpow_zero (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hμ0 : 0 ≤ μ := (Real.rpow_nonneg hn_pos.le _).trans hμ
    have htail := drawn_card_lower_tail_of_mu_lower sc t s hinc hshort hlong hδ0 hδ1 hμ0 le_rfl
    refine htail.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hsq : deltaStep n ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      unfold deltaStep
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 8 : ℝ))) 2,
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1
      norm_num
    have hcoeff : 0 ≤ deltaStep n ^ 2 / 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hμ hcoeff
    linarith [hsq]
  · have hzero : ∀ bits : sc.grid → Bool,
        (if ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) < (1 - deltaStep n) * 0
         then (1 : ℝ) else 0) = 0 := fun bits => by simp
    simp_rw [hzero, mul_zero, Finset.sum_const_zero]
    positivity

theorem step_concentration_tail_le (n t : ℕ) (s : State) (hn : 1 ≤ n)
    (hinc : 0 ≤ (certifiedSchedule cutoff0 eta0 n).increment t)
    (hshort : ∀ v, 0 ≤ (certifiedSchedule cutoff0 eta0 n).shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v) :
    (∑ bits : (certifiedSchedule cutoff0 eta0 n).grid → Bool,
      roundLaw (certifiedSchedule cutoff0 eta0 n) t s bits *
        (if ((drawn (certifiedSchedule cutoff0 eta0 n) t s
              (liftBits (certifiedSchedule cutoff0 eta0 n).grid bits)).card : ℝ) <
            (1 - deltaStep n) * roundExpTrunc n t s
         then (1 : ℝ) else 0)) ≤
      2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
  step_concentration_tail_le_schedule (certifiedSchedule cutoff0 eta0 n) n t s hn hinc hshort hlong

theorem step_concentration_sum_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (certifiedRounds eta0 n : ℝ) * (2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))))
      atTop (𝓝 0) := by
  let D : ℝ := (certifiedStages.map NibbleRectanglePlan.RectangleStage.density).sum
  let L : ℝ := (certifiedStages.length : ℝ)
  have hD : 0 ≤ D := List.sum_nonneg fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact certifiedStages_density_nonneg r hr
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hbound : ∀ n : ℕ, 1 ≤ n →
      0 ≤ (certifiedRounds eta0 n : ℝ) * (2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) ∧
      (certifiedRounds eta0 n : ℝ) * (2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) ≤
        ((n : ℝ) ^ (eta0 / 5) * D + L) * (2 * (24 * 256 / (n : ℝ))) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hR := certifiedSchedule_round_count_le eta0 n
    have hle_exp : Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ 24 * 256 / (n : ℝ) := by
      let u : ℝ := (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
      have hu0 : 0 < u := by positivity
      have hpow : u ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp u :=
        Real.pow_div_factorial_le_exp u hu0.le 4
      have hu4 : u ^ 4 = (n : ℝ) / 256 := by
        dsimp [u]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hn_pos.le]
        norm_num
        ring
      rw [hu4] at hpow
      have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num
      rw [hfact] at hpow
      rw [show -(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = -u by dsimp [u]; ring,
        Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos u)]
      have h1 : (1 : ℝ) ≤ (24 * 256 / (n : ℝ)) * (((n : ℝ) / 256) / 24) := by
        field_simp [hn_pos.ne']
        norm_num
      exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    refine ⟨by positivity, ?_⟩
    exact mul_le_mul hR (mul_le_mul_of_nonneg_left hle_exp (by norm_num)) (by positivity) (by positivity)
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) ^ (eta0 / 5) * D + L) * (2 * (24 * 256 / (n : ℝ))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 * 24 * 256 * D) * (n : ℝ) ^ (-(1 - eta0 / 5))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_natCast_rpow_neg_atTop (show 0 < 1 - eta0 / 5 by unfold eta0; norm_num)).const_mul _
    have h2 : Tendsto (fun n : ℕ => (2 * 24 * 256 * L) * (n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_natCast_rpow_neg_atTop one_pos).const_mul _
    have hadd := h1.add h2
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    rw [show -(1 - eta0 / 5) = eta0 / 5 + (-1 : ℝ) by ring, Real.rpow_add hn_pos,
      Real.rpow_neg_one]
    ring
  exact tendsto_zero_of_eventually_nonneg_le
    ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => (hbound n hn).1)
    ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => (hbound n hn).2)
    hlim

end NibbleRawStepClosure
