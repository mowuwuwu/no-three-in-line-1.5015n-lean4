import NibbleRoundClosures
import NibbleGammaEventOne

/-! Concrete Event 1 and `(G2)` moment-tail closures on `certifiedSchedule`:
1. `eventOne_certified_failure_le` & `eventOne_certified_tendsto_zero`:
   combines `NibbleGammaEventOne.accumulated_eventOne_failure_le` with
   `NibbleConcreteInstantiation.certifiedSchedule_round_count_le` and proves
   `R * n^6 * exp(-(n^(η/10) - 1) + (exp 1 - 1)) → 0`.
2. `g2_line_poly_decay` & `g2_certified_line_tail_le`:
   combines `NibbleClosuresG2Conflict.g2_line_tail_le`, `g2_line_card_le`,
   `g2_roundOverlapCost_le`, and `NibbleReplayBridge.G4_inv_compensator_le`
   to produce explicit `O(n^(-(k * δ)))` polynomial decay for `(G2)`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open NibbleConcreteInstantiation CertificateScheduleSetup NibbleAsymptoticRates
open NibbleGammaEventOne NibbleClosuresG2Conflict NibbleReplayBridge SubPoissonDominance
open Filter
open scoped BigOperators Topology Classical

namespace NibbleG1G2Closure

section EventOneConcrete

theorem tendsto_rpow_mul_exp_neg_rpow {A α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ A * Real.exp (-((n : ℝ) ^ α))) atTop (𝓝 0) := by
  let m : ℕ := Nat.ceil ((max 0 A + α) / α)
  have hm_ge : max 0 A + α ≤ (m : ℝ) * α := by
    have hceil : (max 0 A + α) / α ≤ (m : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hα).mp hceil
  have hexp_le : ∀ n : ℕ, 1 ≤ n →
      0 ≤ (n : ℝ) ^ A * Real.exp (-((n : ℝ) ^ α)) ∧
        (n : ℝ) ^ A * Real.exp (-((n : ℝ) ^ α)) ≤ (Nat.factorial m : ℝ) * (n : ℝ) ^ (-α) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hx_nn : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg hn_pos.le α
    have hpow_le : ((n : ℝ) ^ α) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp ((n : ℝ) ^ α) :=
      Real.pow_div_factorial_le_exp ((n : ℝ) ^ α) hx_nn m
    have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hpow_eq : ((n : ℝ) ^ α) ^ m = (n : ℝ) ^ ((m : ℝ) * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, mul_comm α (m : ℝ)]
    have hexp_neg : Real.exp (-((n : ℝ) ^ α)) ≤ (Nat.factorial m : ℝ) * (n : ℝ) ^ (-((m : ℝ) * α)) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      have h1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) * ((n : ℝ) ^ (-((m : ℝ) * α)) * Real.exp ((n : ℝ) ^ α)) := by
        have hpos_pow : 0 < (n : ℝ) ^ ((m : ℝ) * α) := Real.rpow_pos_of_pos hn_pos _
        calc
          (1 : ℝ) = (n : ℝ) ^ (-((m : ℝ) * α)) * ((n : ℝ) ^ ((m : ℝ) * α)) := by
              rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
          _ = (n : ℝ) ^ (-((m : ℝ) * α)) * ((Nat.factorial m : ℝ) * (((n : ℝ) ^ α) ^ m / (Nat.factorial m : ℝ))) := by
              rw [hpow_eq, mul_div_cancel₀ _ hfact_pos.ne']
          _ ≤ (n : ℝ) ^ (-((m : ℝ) * α)) * ((Nat.factorial m : ℝ) * Real.exp ((n : ℝ) ^ α)) := by
              gcongr
          _ = (Nat.factorial m : ℝ) * ((n : ℝ) ^ (-((m : ℝ) * α)) * Real.exp ((n : ℝ) ^ α)) := by ring
      linarith
    have hA_le : A - (m : ℝ) * α ≤ -α := by linarith [le_max_right (0 : ℝ) A]
    have hrpow_le : (n : ℝ) ^ (A - (m : ℝ) * α) ≤ (n : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hA_le
    refine ⟨mul_nonneg (Real.rpow_nonneg hn_pos.le A) (Real.exp_nonneg _), ?_⟩
    calc
      (n : ℝ) ^ A * Real.exp (-((n : ℝ) ^ α))
          ≤ (n : ℝ) ^ A * ((Nat.factorial m : ℝ) * (n : ℝ) ^ (-((m : ℝ) * α))) :=
            mul_le_mul_of_nonneg_left hexp_neg (Real.rpow_nonneg hn_pos.le A)
      _ = (Nat.factorial m : ℝ) * ((n : ℝ) ^ A * (n : ℝ) ^ (-((m : ℝ) * α))) := by ring
      _ = (Nat.factorial m : ℝ) * (n : ℝ) ^ (A - (m : ℝ) * α) := by
            rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
      _ ≤ (Nat.factorial m : ℝ) * (n : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_left hrpow_le hfact_pos.le
  have hlim : Tendsto (fun n : ℕ => (Nat.factorial m : ℝ) * (n : ℝ) ^ (-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_natCast_rpow_neg_atTop hα).const_mul (Nat.factorial m : ℝ)
  exact tendsto_zero_of_eventually_nonneg_le
    ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => (hexp_le n hn).1)
    ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => (hexp_le n hn).2)
    hlim

/-- Accumulated Event 1 failure mass on `certifiedSchedule` vanishes as `n → ∞`. -/
theorem eventOne_certified_tendsto_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (certifiedRounds η n : ℝ) * ((n : ℝ) ^ (6 : ℝ) *
      Real.exp (-((n : ℝ) ^ (η / 10) - 1) + (Real.exp 1 - 1)))) atTop (𝓝 0) := by
  let D : ℝ := (certifiedStages.map NibbleRectanglePlan.RectangleStage.density).sum
  let L : ℝ := (certifiedStages.length : ℝ)
  have hD : 0 ≤ D := List.sum_nonneg fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact certifiedStages_density_nonneg r hr
  have hL : 0 ≤ L := Nat.cast_nonneg _
  let C : ℝ := Real.exp (Real.exp 1)
  let dom : ℕ → ℝ := fun n =>
    (D * C) * ((n : ℝ) ^ (6 + η / 5) * Real.exp (-((n : ℝ) ^ (η / 10)))) +
    (L * C) * ((n : ℝ) ^ (6 : ℝ) * Real.exp (-((n : ℝ) ^ (η / 10))))
  have hdom_lim : Tendsto dom atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (D * C) * ((n : ℝ) ^ (6 + η / 5) * Real.exp (-((n : ℝ) ^ (η / 10)))))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_mul_exp_neg_rpow (A := 6 + η / 5) (α := η / 10) (by positivity)).const_mul (D * C)
    have h2 : Tendsto (fun n : ℕ => (L * C) * ((n : ℝ) ^ (6 : ℝ) * Real.exp (-((n : ℝ) ^ (η / 10)))))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_mul_exp_neg_rpow (A := 6) (α := η / 10) (by positivity)).const_mul (L * C)
    simpa only [add_zero] using h1.add h2
  refine tendsto_zero_of_eventually_nonneg_le ?_ ?_ hdom_lim
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hR := certifiedSchedule_round_count_le η n
    have hexp_eq : Real.exp (-((n : ℝ) ^ (η / 10) - 1) + (Real.exp 1 - 1)) =
        C * Real.exp (-((n : ℝ) ^ (η / 10))) := by
      dsimp [C]
      rw [← Real.exp_add]
      congr 1
      ring
    have hpos_f : 0 ≤ (n : ℝ) ^ (6 : ℝ) * Real.exp (-((n : ℝ) ^ (η / 10) - 1) + (Real.exp 1 - 1)) := by
      positivity
    calc
      (certifiedRounds η n : ℝ) * ((n : ℝ) ^ (6 : ℝ) * Real.exp (-((n : ℝ) ^ (η / 10) - 1) + (Real.exp 1 - 1)))
          ≤ ((n : ℝ) ^ (η / 5) * D + L) * ((n : ℝ) ^ (6 : ℝ) * (C * Real.exp (-((n : ℝ) ^ (η / 10))))) := by
              rw [hexp_eq]
              exact mul_le_mul_of_nonneg_right hR (by rw [← hexp_eq]; exact hpos_f)
      _ = (D * C) * (((n : ℝ) ^ (η / 5) * (n : ℝ) ^ (6 : ℝ)) * Real.exp (-((n : ℝ) ^ (η / 10)))) +
          (L * C) * ((n : ℝ) ^ (6 : ℝ) * Real.exp (-((n : ℝ) ^ (η / 10)))) := by ring
      _ = dom n := by
            rw [← Real.rpow_add hn_pos]
            dsimp [dom]
            congr 3
            ring_nf

end EventOneConcrete

section G2Concrete

/-- Clean moment-tail decay lemma: from `max (C0 / n * B.card) m_bound ≤ M_0 * n^(-δ)`
and `∑ j ∈ range q, E_bound j ≤ C_E`, the `g2_line_tail_le` upper bound is at most
`((k^k * M_0^k * exp C_E) / threshold^k) * n^(-(k * δ))`. -/
theorem g2_bound_le_poly {k n : ℕ} {C0 Bcard m_bound M_0 δ E_sum C_E threshold : ℝ}
    (hn : 1 ≤ n) (_hC0 : 0 ≤ C0) (_hBc : 0 ≤ Bcard) (hm0 : 0 ≤ m_bound) (hM0 : 0 ≤ M_0)
    (hthresh : 0 < threshold)
    (hB : C0 / (n : ℝ) * Bcard ≤ M_0 * (n : ℝ) ^ (-δ))
    (hm : m_bound ≤ M_0 * (n : ℝ) ^ (-δ))
    (hE : E_sum ≤ C_E) :
    ((k : ℝ) ^ k) * (max (C0 / (n : ℝ) * Bcard) m_bound) ^ k * Real.exp E_sum / threshold ^ k ≤
      (((k : ℝ) ^ k * M_0 ^ k * Real.exp C_E) / threshold ^ k) * (n : ℝ) ^ (-((k : ℝ) * δ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmax_nn : 0 ≤ max (C0 / (n : ℝ) * Bcard) m_bound := le_max_of_le_right hm0
  have hmax_le : max (C0 / (n : ℝ) * Bcard) m_bound ≤ M_0 * (n : ℝ) ^ (-δ) := max_le hB hm
  have hpow_le : (max (C0 / (n : ℝ) * Bcard) m_bound) ^ k ≤ (M_0 * (n : ℝ) ^ (-δ)) ^ k :=
    pow_le_pow_left₀ hmax_nn hmax_le k
  have hpow_eq : (M_0 * (n : ℝ) ^ (-δ)) ^ k = M_0 ^ k * (n : ℝ) ^ (-((k : ℝ) * δ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-δ)) k, ← Real.rpow_mul hn_pos.le]
    congr 2
    ring
  have hexp_le : Real.exp E_sum ≤ Real.exp C_E := Real.exp_le_exp.mpr hE
  have hk_nn : 0 ≤ (k : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg k) k
  have hden_pos : 0 < threshold ^ k := pow_pos hthresh k
  calc
    ((k : ℝ) ^ k) * (max (C0 / (n : ℝ) * Bcard) m_bound) ^ k * Real.exp E_sum / threshold ^ k
        ≤ ((k : ℝ) ^ k) * (M_0 ^ k * (n : ℝ) ^ (-((k : ℝ) * δ))) * Real.exp C_E / threshold ^ k := by
            apply div_le_div_of_nonneg_right _ hden_pos.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hpow_le.trans_eq hpow_eq) hk_nn)
              hexp_le (Real.exp_nonneg _)
              (mul_nonneg hk_nn (mul_nonneg (pow_nonneg hM0 k) (Real.rpow_nonneg hn_pos.le _)))
    _ = (((k : ℝ) ^ k * M_0 ^ k * Real.exp C_E) / threshold ^ k) * (n : ℝ) ^ (-((k : ℝ) * δ)) := by
          ring

/-- Direct `(G2)` polynomial-decay tail bound on a line `B` combining `g2_line_tail_le`
with `G4_inv_compensator_le` (`m_bound = n^(-(9η/10))`) and `g2_line_card_le` (`B.card ≤ 2 n^(1 - η/4)`). -/
theorem g2_certified_line_tail_le (sc : Schedule) (q k : ℕ) (B : Finset Point)
    (active : ℕ → State → Prop) (C0 threshold C_E : ℝ) {α η : ℝ} (E_bound : ℕ → ℝ)
    (hn : 1 ≤ sc.side) (hC0 : 0 < C0) (hη : 0 < η) (hα : α ≤ 1 - η)
    (hthresh : 0 < threshold)
    (hinc : ∀ r, 0 ≤ sc.increment r)
    (hinc_q : sc.increment q ≤ (sc.side : ℝ) ^ (-η / 5))
    (hshort_nn : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (hshort_pos : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshort_q : ∀ x ∈ B, 0 < sc.shortSurvival q x ∧ C0⁻¹ ≤ sc.shortSurvival q x)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, active r s → ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (hG4 : ∀ out : State, Reachable sc q 0 initial out → active q out →
      ∀ x ∈ B, (sc.side : ℝ) ^ (-α - η / 10) ≤ compensator sc q out x)
    (hB_card : (B.card : ℝ) ≤ 2 * (sc.side : ℝ) ^ (1 - η / 4))
    (hoverlap : ∀ U : Finset Point, U ⊆ B → U.card ≤ k →
      ∀ r < q, ∀ s, active r s → roundOverlapCost sc r s ∅ U ≤ E_bound r)
    (hE_sum : (∑ j ∈ Finset.range q, E_bound j) ≤ C_E) :
    let δ := min (η / 4) (9 * η / 10)
    let M_0 := max (2 * C0) 1
    expectationFrom sc (fun out =>
        if active q out ∧ threshold ≤ ∑ x ∈ B,
            if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
              1 / ((sc.side : ℝ) * compensator sc q out x) else 0
        then (1 : ℝ) else 0) q 0 initial ≤
      (((k : ℝ) ^ k * M_0 ^ k * Real.exp C_E) / threshold ^ k) * (sc.side : ℝ) ^ (-((k : ℝ) * δ)) := by
  intro δ M_0
  have hnR : (1 : ℝ) ≤ (sc.side : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (sc.side : ℝ) := by linarith
  have hm_nn : 0 ≤ (sc.side : ℝ) ^ (-(9 * η / 10)) := Real.rpow_nonneg hn_pos.le _
  have hinv_le : ∀ out : State, Reachable sc q 0 initial out → active q out →
      ∀ x ∈ B, OpenFlipWitness.IsOpen (out.raw : Set Point) x →
        1 / ((sc.side : ℝ) * compensator sc q out x) ≤ (sc.side : ℝ) ^ (-(9 * η / 10)) := by
    intro out hreach hact x hx _
    exact G4_inv_compensator_le sc q out x hnR hη hα hinc_q (hG4 out hreach hact x hx)
  have hline := g2_line_tail_le sc q k B active C0 ((sc.side : ℝ) ^ (-(9 * η / 10))) threshold E_bound
    hC0 hm_nn hthresh hn hinc hshort_nn hshort_pos hshort_q hactive_mono hcap hinv_le hoverlap
  refine hline.trans ?_
  have hB_le : C0 / (sc.side : ℝ) * (B.card : ℝ) ≤ M_0 * (sc.side : ℝ) ^ (-δ) := by
    have h1 : C0 / (sc.side : ℝ) * (B.card : ℝ) ≤ C0 / (sc.side : ℝ) * (2 * (sc.side : ℝ) ^ (1 - η / 4)) :=
      mul_le_mul_of_nonneg_left hB_card (div_nonneg hC0.le hn_pos.le)
    have h2 : C0 / (sc.side : ℝ) * (2 * (sc.side : ℝ) ^ (1 - η / 4)) = (2 * C0) * (sc.side : ℝ) ^ (-(η / 4)) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one, Real.rpow_neg hn_pos.le]
      field_simp [hn_pos.ne']
    have h3 : (2 * C0) * (sc.side : ℝ) ^ (-(η / 4)) ≤ M_0 * (sc.side : ℝ) ^ (-δ) := by
      refine mul_le_mul (le_max_left _ _) ?_ (Real.rpow_nonneg hn_pos.le _) (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hnR (neg_le_neg (min_le_left _ _))
    exact (h1.trans_eq h2).trans h3
  have hm_le : (sc.side : ℝ) ^ (-(9 * η / 10)) ≤ M_0 * (sc.side : ℝ) ^ (-δ) := by
    have h1 : (sc.side : ℝ) ^ (-(9 * η / 10)) ≤ (sc.side : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le hnR (neg_le_neg (min_le_right _ _))
    have h2 : (1 : ℝ) ≤ M_0 := le_max_right _ _
    calc
      (sc.side : ℝ) ^ (-(9 * η / 10)) ≤ (sc.side : ℝ) ^ (-δ) := h1
      _ = 1 * (sc.side : ℝ) ^ (-δ) := (one_mul _).symm
      _ ≤ M_0 * (sc.side : ℝ) ^ (-δ) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn_pos.le _)
  exact g2_bound_le_poly hn hC0.le (Nat.cast_nonneg _) hm_nn (by positivity) hthresh hB_le hm_le hE_sum

end G2Concrete

end NibbleG1G2Closure
