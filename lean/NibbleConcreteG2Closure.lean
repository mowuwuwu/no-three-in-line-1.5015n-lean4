import NibbleConcreteEventOneClosure

/-! Concrete `(G2)` polynomial-decay closure on `certifiedSchedule cutoff0 eta0`:
1. `g2Checks n` indexes all point pairs `(p, q)` in `(grid n)^2` (`card = n^4`).
2. `g2_certified_line_order25_le`: chooses `k := Nat.ceil (25 / min (eta0/4) (9*eta0/10))`
   so `g2_certified_line_tail_le` yields `O(n^(-25))` per line.
3. `g2_certified_union_tendsto_zero`: shows the union bound over `n^4` lines and
   `certifiedRounds eta0 n` rounds vanishes as `n → ∞`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open NibbleConcreteInstantiation CertificateScheduleSetup NibbleAsymptoticRates
open NibbleG1G2Closure NibbleClosuresG2Conflict NibbleConcreteG1G2G3G4Defs
open SubPoissonDominance SubPoissonMomentClosures
open NibbleConcreteEventOneClosure
open Filter
open scoped BigOperators Topology Classical

namespace NibbleConcreteG2Closure

noncomputable def g2Checks (n : ℕ) : Finset (Point × Point) :=
  (RawNibbleTarget.grid n) ×ˢ (RawNibbleTarget.grid n)

noncomputable def g2Line (n : ℕ) (pq : Point × Point) : Finset Point :=
  (RawNibbleTarget.grid n).filter (fun w => det pq.1 pq.2 w = 0)

theorem g2Checks_card_eq (n : ℕ) : (g2Checks n).card = n ^ 4 := by
  unfold g2Checks
  rw [Finset.card_product, grid_card_eq]
  ring

noncomputable def g2Delta : ℝ :=
  min (eta0 / 4) (9 * eta0 / 10)

theorem g2Delta_pos : 0 < g2Delta := by
  unfold g2Delta eta0
  norm_num

noncomputable def g2Order : ℕ :=
  Nat.ceil (25 / g2Delta)

theorem g2Order_mul_delta_ge : (25 : ℝ) ≤ (g2Order : ℝ) * g2Delta := by
  unfold g2Order
  exact (div_le_iff₀ g2Delta_pos).mp (Nat.le_ceil _)

theorem g2_certified_line_order25_le (sc : Schedule) (n q : ℕ) (B : Finset Point)
    (active : ℕ → State → Prop) (C0 threshold C_E : ℝ) (E_bound : ℕ → ℝ)
    (hside : sc.side = n) (hn : 1 ≤ n) (hC0 : 0 < C0) (hthresh : 0 < threshold)
    (hinc : ∀ r, 0 ≤ sc.increment r)
    (hinc_q : sc.increment q ≤ (n : ℝ) ^ (-eta0 / 5))
    (hshort_nn : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (hshort_pos : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshort_q : ∀ x ∈ B, 0 < sc.shortSurvival q x ∧ C0⁻¹ ≤ sc.shortSurvival q x)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, active r s → ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (hG4 : ∀ out : State, Reachable sc q 0 initial out → active q out → ∀ x ∈ B,
      (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤ compensator sc q out x)
    (hB_card : (B.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - eta0 / 4))
    (hoverlap : ∀ U : Finset Point, U ⊆ B → U.card ≤ g2Order →
      ∀ r < q, ∀ s, active r s → roundOverlapCost sc r s ∅ U ≤ E_bound r)
    (hE_sum : (∑ j ∈ Finset.range q, E_bound j) ≤ C_E) :
    let M_0 := max (2 * C0) 1
    expectationFrom sc (fun out =>
        if active q out ∧ threshold ≤ ∑ x ∈ B,
            if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
              1 / ((n : ℝ) * compensator sc q out x) else 0
        then (1 : ℝ) else 0) q 0 initial ≤
      (((g2Order : ℝ) ^ g2Order * M_0 ^ g2Order * Real.exp C_E) / threshold ^ g2Order) *
        (n : ℝ) ^ (-25 : ℝ) := by
  intro M_0
  subst hside
  have hnR : (1 : ℝ) ≤ (sc.side : ℝ) := by exact_mod_cast hn
  have hbase := g2_certified_line_tail_le sc q g2Order B active
    C0 threshold C_E (α := (249 : ℝ) / 250) (η := eta0) E_bound
    hn hC0 eta0_pos alpha_le_one_sub_eta0 hthresh
    hinc hinc_q hshort_nn hshort_pos hshort_q
    hactive_mono hcap hG4 hB_card hoverlap hE_sum
  refine hbase.trans ?_
  have hcoeff : 0 ≤ ((g2Order : ℝ) ^ g2Order * M_0 ^ g2Order * Real.exp C_E) / threshold ^ g2Order := by
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hcoeff
  exact Real.rpow_le_rpow_of_exponent_le hnR (neg_le_neg g2Order_mul_delta_ge)

theorem g2_certified_union_tendsto_zero (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ =>
      (certifiedRounds eta0 n : ℝ) * ((g2Checks n).card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)))
      atTop (𝓝 0) := by
  let D : ℝ := (certifiedStages.map NibbleRectanglePlan.RectangleStage.density).sum
  let L : ℝ := (certifiedStages.length : ℝ)
  have hD : 0 ≤ D := List.sum_nonneg fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact certifiedStages_density_nonneg r hr
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hbound : ∀ n : ℕ, 1 ≤ n →
      0 ≤ (certifiedRounds eta0 n : ℝ) * ((g2Checks n).card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)) ∧
      (certifiedRounds eta0 n : ℝ) * ((g2Checks n).card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)) ≤
        (D * C) * (n : ℝ) ^ (-(21 - eta0 / 5 : ℝ)) + (L * C) * (n : ℝ) ^ (-21 : ℝ) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hR := certifiedSchedule_round_count_le eta0 n
    have hcard : ((g2Checks n).card : ℝ) = (n : ℝ) ^ (4 : ℝ) := by
      rw [g2Checks_card_eq, Nat.cast_pow]
      norm_num
    refine ⟨by positivity, ?_⟩
    calc
      (certifiedRounds eta0 n : ℝ) * ((g2Checks n).card : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ))
          ≤ ((n : ℝ) ^ (eta0 / 5) * D + L) * (n : ℝ) ^ (4 : ℝ) * (C * (n : ℝ) ^ (-25 : ℝ)) := by
              rw [hcard]
              gcongr
      _ = (D * C) * ((n : ℝ) ^ (eta0 / 5) * ((n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ (-25 : ℝ))) +
          (L * C) * ((n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ (-25 : ℝ)) := by ring
      _ = (D * C) * (n : ℝ) ^ (-(21 - eta0 / 5 : ℝ)) + (L * C) * (n : ℝ) ^ (-21 : ℝ) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 2
          · congr 1; ring
          · congr 1; norm_num
  have hlim : Tendsto (fun n : ℕ =>
      (D * C) * (n : ℝ) ^ (-(21 - eta0 / 5 : ℝ)) + (L * C) * (n : ℝ) ^ (-21 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (D * C) * (n : ℝ) ^ (-(21 - eta0 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_natCast_rpow_neg_atTop (show 0 < 21 - eta0 / 5 by unfold eta0; norm_num)).const_mul _
    have h2 : Tendsto (fun n : ℕ => (L * C) * (n : ℝ) ^ (-21 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_natCast_rpow_neg_atTop (by norm_num : (0 : ℝ) < 21)).const_mul _
    simpa only [add_zero] using h1.add h2
  exact tendsto_zero_of_eventually_nonneg_le
    ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => (hbound n hn).1)
    ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => (hbound n hn).2)
    hlim

end NibbleConcreteG2Closure
