import NibbleG1G2OverlapClosure
import NibbleG1aEventOne
import NibbleAggregateClosure
import GridCodegreeSum
import DivisorPowerBound

/-! Higher-moment closures for `Comp.g2line` (Tier-3 long-line `hittingWeight` cap,
Prop 4.3) and `Comp.yov` (off-axis shared-witness overlap `Y`, Prop 4.2 via 4-case
inductive peeling). Both take abstract `hcap`/`hoverlap` (and `hinv_le` for `G2line`)
and are instantiated in `NibbleCertifiedActiveCountClosure` using `certified_general_hoverlap`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibbleGammaEventOne NibbleGammaSystem NibbleG4OverlapDrift NibbleConcreteG2Closure
open NibbleClosuresG2Conflict NibbleCertifiedLineLoad NibbleRound0Codegree NibbleMedLineGamma
open NibbleReplayBridge NibbleG1aEventOne NibbleG1G2OverlapClosure
open NibbleReachableExpectation NibbleReplayHistory NibbleAggregateClosure
open SubPoissonDominance SubPoissonMomentClosures GridCodegreeGrouping GridCodegreeSum
open DivisorPowerBound NibbleAsymptoticRates PrimitiveLineDivisors PrimitiveLineHarmonic
open PrimitiveLineHitting NibbleShortSurvivalClosure
open Filter
open scoped BigOperators Classical Topology

namespace NibbleYovG2LineClosure

section Unpackers

private theorem certifiedSchedule_grid_eq' (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    (certifiedSchedule cutoff η n).grid = RawNibbleTarget.grid n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η' : ℝ) (m : ℕ),
      (NibblePlanBounds.subdividedSchedule st c η' m).grid = RawNibbleTarget.grid m := fun _ _ _ _ => rfl
  rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
  exact h _ cutoff η n

private theorem certifiedSchedule_side_eq' (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    (certifiedSchedule cutoff η n).side = n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η' : ℝ) (m : ℕ),
      (NibblePlanBounds.subdividedSchedule st c η' m).side = m := fun _ _ _ _ => rfl
  rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
  exact h _ cutoff η n

end Unpackers

attribute [local irreducible] certifiedSchedule certifiedPlan certifiedStages
attribute [local irreducible] CertificateRectangleSchedule.stages
attribute [local irreducible] CertificateLeafPartition.fullLeaves
attribute [local irreducible] NibblePlanBounds.subdividedStages

section G2LineClosure

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

/-- Moment order for `G2line`: threshold is `n ^ (-(eta0 / 8))` while the per-vertex
factor is `O(n ^ (-(eta0 / 4)))`, giving slack `eta0 / 8` per order. -/
noncomputable def g2LineOrder : ℕ := Nat.ceil ((25 : ℝ) / (eta0 / 8))

theorem g2LineOrder_mul_slack_ge : (25 : ℝ) ≤ (g2LineOrder : ℝ) * (eta0 / 8) := by
  unfold g2LineOrder
  exact (div_le_iff₀ (show (0 : ℝ) < eta0 / 8 by norm_num [eta0])).mp (Nat.le_ceil _)

theorem stepSize_self_eq_zero (x : Point) : stepSize x x = 0 := by
  simp [stepSize, directionSize]

theorem g2line_card_le_of_aStar0_lt {n : ℕ} (hn : 1 ≤ n) {pq : Point × Point}
    (hpq : aStar0 n < stepSize pq.1 pq.2) :
    ((g2Line n pq).card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - eta0 / 4) := by
  have hne : pq.1 ≠ pq.2 := by
    intro h
    rw [h, stepSize_self_eq_zero] at hpq
    omega
  obtain ⟨d, hd_mem, hd_size_nd, hd_det⟩ := canonical_dir_of_pair pq.1 pq.2 hne.symm
  obtain ⟨_, hd_gcd, _⟩ := NibbleMedDirectionBudget.mem_shortDirections_iff.mp hd_mem
  have hd_ne : d ≠ (0, 0) := by
    intro h0
    rw [h0] at hd_gcd
    norm_num at hd_gcd
  have hd_size : directionSize d = stepSize pq.1 pq.2 := by
    rw [hd_size_nd, directionSize_normalizedDirection_eq_stepSize]
  have hstep_eq : step d = (directionSize d : ℤ) := by
    simp [step, directionSize, Nat.cast_max]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hceil : (n : ℝ) ^ (eta0 / 4) ≤ (aStar0 n : ℝ) := by
    unfold aStar0
    exact Nat.le_ceil _
  have hlt : (aStar0 n : ℝ) < (stepSize pq.1 pq.2 : ℝ) := by exact_mod_cast hpq
  have hlarge : (n : ℝ) ^ (eta0 / 4) ≤ (step d : ℝ) := by
    rw [hstep_eq, Int.cast_natCast, hd_size]
    exact hceil.trans hlt.le
  have hline_eq : lineVertices (RawNibbleTarget.grid n) pq.1 d = g2Line n pq :=
    lineVertices_grid_eq_g2Line n hne hd_ne hd_det
  rw [← hline_eq]
  refine g2_line_card_le n (lineVertices (RawNibbleTarget.grid n) pq.1 d) pq.1 d hn
    (by norm_num [eta0]) hd_gcd hlarge ?_ ?_
  · intro w hw
    exact (RawNibbleTarget.mem_grid_iff n w).mp (Finset.mem_filter.mp hw).1
  · intro w hw
    exact (Finset.mem_filter.mp hw).2

/-- **Single-line conditional higher-moment tail bound for `Comp.g2line` (reachable variant).** -/
theorem g2line_single_check_tail_reachable :
    ∃ C_g2 : ℝ, 0 < C_g2 ∧
      ∀ᶠ n in atTop, ∀ (q : ℕ) (active : ℕ → State → Prop)
        (pq : Point × Point) (hpq : pq ∈ g2Checks n) (hstep : aStar0 n < stepSize pq.1 pq.2)
        (E_bound : ℕ → ℝ) (C_E : ℝ),
        (∀ r s bits, active (r + 1) (transition (sc₀ n) r s bits) → active r s) →
        (∀ r < q, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
          ∀ w : (sc₀ n).grid, sampling (sc₀ n) r s w.val ≤ 1 / 2) →
        (∀ out : State, Reachable (sc₀ n) q 0 initial out → active q out →
          ∀ x ∈ g2Line n pq ∩ (sc₀ n).rectangle q,
            OpenFlipWitness.IsOpen (out.raw : Set Point) x →
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) q out x) ≤
              (n : ℝ) ^ (-(9 * eta0 / 10))) →
        (∀ U : Finset Point,
          U ⊆ g2Line n pq ∩ (sc₀ n).rectangle q →
          U.card ≤ g2LineOrder →
          ∀ r < q, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
            roundOverlapCost (sc₀ n) r s ∅ U ≤ E_bound r) →
        (∑ r ∈ Finset.range q, E_bound r) ≤ C_E →
        expectationFrom (sc₀ n) (fun out =>
            if active q out ∧ (n : ℝ) ^ (-(eta0 / 8)) < hittingWeight (sc₀ n) q out (g2Line n pq)
            then (1 : ℝ) else 0) q 0 initial ≤
          (C_g2 * Real.exp C_E) * (n : ℝ) ^ (-25 : ℝ) := by
  obtain ⟨c_short, hc_pos, _, hShort⟩ := eventually_certifiedSchedule_shortSurvival_lower
  let M0 : ℝ := max (2 * c_short⁻¹) 1
  let C_g2 : ℝ := (g2LineOrder : ℝ) ^ g2LineOrder * M0 ^ g2LineOrder
  have hord_pos : 0 < g2LineOrder := Nat.ceil_pos.mpr (by unfold eta0; norm_num)
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_pos : 0 < C_g2 := by positivity
  refine ⟨C_g2, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), certifiedSchedule_setup cutoff0 eta0, hShort]
    with n hn1 hsetup hshort_low
  intro q active pq hpq hstep E_bound C_E hactive_mono hcap hinv_le hoverlap hE_sum
  obtain ⟨_, _, hinc, hshort_nn⟩ := hsetup
  let B := g2Line n pq
  let B_rect := B ∩ (sc₀ n).rectangle q
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hside_eq : (sc₀ n).side = n := certifiedSchedule_side_eq' cutoff0 eta0 n
  have hside_pos : 0 < (sc₀ n).side := by rw [hside_eq]; omega
  have hshort_pos : ∀ r < q, ∀ v, 0 < (sc₀ n).shortSurvival r v :=
    fun r _ v => lt_of_lt_of_le hc_pos (hshort_low r v)
  have hshort_q : ∀ x ∈ B_rect,
      0 < (sc₀ n).shortSurvival q x ∧ (c_short⁻¹)⁻¹ ≤ (sc₀ n).shortSurvival q x := by
    intro x _
    rw [inv_inv]
    exact ⟨lt_of_lt_of_le hc_pos (hshort_low q x), hshort_low q x⟩
  have hm_nn : 0 ≤ (n : ℝ) ^ (-(9 * eta0 / 10)) := Real.rpow_nonneg hn_pos.le _
  have hthresh : 0 < (n : ℝ) ^ (-(eta0 / 8)) := Real.rpow_pos_of_pos hn_pos _
  have htail := g2_line_tail_le_reachable (sc₀ n) q g2LineOrder B_rect active c_short⁻¹
    ((n : ℝ) ^ (-(9 * eta0 / 10))) ((n : ℝ) ^ (-(eta0 / 8))) E_bound (inv_pos.mpr hc_pos)
    hm_nn hthresh hside_pos hinc hshort_nn hshort_pos hshort_q hactive_mono hcap hinv_le hoverlap
  have hcomp_point :
      expectationFrom (sc₀ n) (fun out =>
          if active q out ∧ (n : ℝ) ^ (-(eta0 / 8)) < hittingWeight (sc₀ n) q out B
          then (1 : ℝ) else 0) q 0 initial ≤
        expectationFrom (sc₀ n) (fun out =>
          if active q out ∧ (n : ℝ) ^ (-(eta0 / 8)) ≤ ∑ x ∈ B_rect,
              if OpenFlipWitness.IsOpen (out.raw : Set Point) x then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) q out x) else 0
          then (1 : ℝ) else 0) q 0 initial := by
    apply expectationFrom_le_of_reachable (sc₀ n) _ _ q 0 initial
      (fun r _ _ => hinc r) (fun r _ _ v => hshort_nn r v) (fun _ => zero_le_one)
    intro out hreach
    have hlong := reachable_longSurvival_nonneg (sc₀ n) q 0 initial out hreach (fun _ => zero_le_one)
    have hhw := hittingWeight_le_open_inverse_sum (sc₀ n) q out B_rect (hshort_nn q) hlong
    rw [← hittingWeight_eq_inter_rectangle (sc₀ n) q out B] at hhw
    split_ifs with hl hr
    · exact le_rfl
    · exfalso
      exact hr ⟨hl.1, hl.2.le.trans hhw⟩
    · exact zero_le_one
    · exact le_rfl
  refine hcomp_point.trans (htail.trans ?_)
  have hB_le : (B_rect.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - eta0 / 4) := by
    have hsub : (B_rect.card : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    exact hsub.trans (g2line_card_le_of_aStar0_lt hn1 hstep)
  have hc_inv_nn : 0 ≤ c_short⁻¹ := (inv_pos.mpr hc_pos).le
  have hmax_le :
      max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (-(9 * eta0 / 10))) ≤
        M0 * (n : ℝ) ^ (-(eta0 / 4)) := by
    apply max_le
    · rw [show ((sc₀ n).side : ℝ) = (n : ℝ) by exact_mod_cast hside_eq]
      have hdiv_le : c_short⁻¹ / (n : ℝ) * (B_rect.card : ℝ) ≤
          (2 * c_short⁻¹) * (n : ℝ) ^ (-(eta0 / 4)) := by
        calc
          c_short⁻¹ / (n : ℝ) * (B_rect.card : ℝ)
            ≤ c_short⁻¹ / (n : ℝ) * (2 * (n : ℝ) ^ (1 - eta0 / 4)) :=
              mul_le_mul_of_nonneg_left hB_le (div_nonneg hc_inv_nn hn_pos.le)
          _ = (2 * c_short⁻¹) * ((n : ℝ) ^ (1 - eta0 / 4) / (n : ℝ)) := by ring
          _ = (2 * c_short⁻¹) * (n : ℝ) ^ (-(eta0 / 4)) := by
              have hpow_div : (n : ℝ) ^ (1 - eta0 / 4) / (n : ℝ) = (n : ℝ) ^ (-(eta0 / 4)) := by
                calc
                  (n : ℝ) ^ (1 - eta0 / 4) / (n : ℝ)
                    = (n : ℝ) ^ (1 - eta0 / 4) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
                  _ = (n : ℝ) ^ ((1 - eta0 / 4) - 1) := (Real.rpow_sub hn_pos _ _).symm
                  _ = (n : ℝ) ^ (-(eta0 / 4)) := by ring_nf
              rw [hpow_div]
      exact hdiv_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hp_le : (n : ℝ) ^ (-(9 * eta0 / 10)) ≤ (n : ℝ) ^ (-(eta0 / 4)) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
      calc
        (n : ℝ) ^ (-(9 * eta0 / 10)) ≤ 1 * (n : ℝ) ^ (-(eta0 / 4)) := by simpa using hp_le
        _ ≤ M0 * (n : ℝ) ^ (-(eta0 / 4)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hratio_le :
      max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (-(9 * eta0 / 10))) /
          (n : ℝ) ^ (-(eta0 / 8)) ≤
        M0 * (n : ℝ) ^ (-(eta0 / 8)) := by
    calc
      _ ≤ (M0 * (n : ℝ) ^ (-(eta0 / 4))) / (n : ℝ) ^ (-(eta0 / 8)) :=
          div_le_div_of_nonneg_right hmax_le hthresh.le
      _ = M0 * ((n : ℝ) ^ (-(eta0 / 4)) / (n : ℝ) ^ (-(eta0 / 8))) := by ring
      _ = M0 * (n : ℝ) ^ (-(eta0 / 8)) := by
          rw [← Real.rpow_sub hn_pos]
          congr 2
          ring
  have hpow_le :
      (max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (-(9 * eta0 / 10)))) ^
          g2LineOrder / ((n : ℝ) ^ (-(eta0 / 8))) ^ g2LineOrder ≤
        M0 ^ g2LineOrder * (n : ℝ) ^ (-25 : ℝ) := by
    rw [← div_pow]
    calc
      (max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ)) ((n : ℝ) ^ (-(9 * eta0 / 10))) /
          (n : ℝ) ^ (-(eta0 / 8))) ^ g2LineOrder
        ≤ (M0 * (n : ℝ) ^ (-(eta0 / 8))) ^ g2LineOrder :=
          pow_le_pow_left₀ (div_nonneg (le_max_of_le_right hm_nn) hthresh.le) hratio_le _
      _ = M0 ^ g2LineOrder * ((n : ℝ) ^ (-(eta0 / 8))) ^ g2LineOrder := by rw [mul_pow]
      _ = M0 ^ g2LineOrder * (n : ℝ) ^ (-((g2LineOrder : ℝ) * (eta0 / 8))) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-(eta0 / 8))) g2LineOrder,
            ← Real.rpow_mul hn_pos.le]
          congr 2
          ring
      _ ≤ M0 ^ g2LineOrder * (n : ℝ) ^ (-25 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hnR (neg_le_neg g2LineOrder_mul_slack_ge))
            (by positivity)
  have hexp_le : Real.exp (∑ j ∈ Finset.range q, E_bound j) ≤ Real.exp C_E :=
    Real.exp_le_exp.mpr hE_sum
  calc
    ((g2LineOrder : ℝ) ^ g2LineOrder *
        (max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ))
          ((n : ℝ) ^ (-(9 * eta0 / 10)))) ^ g2LineOrder *
        Real.exp (∑ j ∈ Finset.range q, E_bound j)) / ((n : ℝ) ^ (-(eta0 / 8))) ^ g2LineOrder
      = (g2LineOrder : ℝ) ^ g2LineOrder *
          ((max (c_short⁻¹ / ((sc₀ n).side : ℝ) * (B_rect.card : ℝ))
            ((n : ℝ) ^ (-(9 * eta0 / 10)))) ^ g2LineOrder /
            ((n : ℝ) ^ (-(eta0 / 8))) ^ g2LineOrder) *
          Real.exp (∑ j ∈ Finset.range q, E_bound j) := by ring
    _ ≤ (g2LineOrder : ℝ) ^ g2LineOrder * (M0 ^ g2LineOrder * (n : ℝ) ^ (-25 : ℝ)) *
          Real.exp C_E := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          hexp_le (Real.exp_nonneg _) (by positivity)
    _ = (C_g2 * Real.exp C_E) * (n : ℝ) ^ (-25 : ℝ) := by dsimp [C_g2]; ring

end G2LineClosure

section YovClosure

/-- Witness triples `(z, u, v)` explaining `z ∈ rawOverlap s x1 x2`. -/
noncomputable def yTriples (n : ℕ) (x1 x2 : Point) : Finset (Point × Point × Point) :=
  ((offAxis (RawNibbleTarget.grid n) x1 x2) ×ˢ
    ((RawNibbleTarget.grid n) ×ˢ (RawNibbleTarget.grid n))).filter fun p =>
      p.2.1 ≠ x1 ∧ det x1 p.1 p.2.1 = 0 ∧ p.2.2 ≠ x2 ∧ det x2 p.1 p.2.2 = 0 ∧ p.2.1 ≠ p.2.2

/-- Union of the witness vertices `p.2.1, p.2.2` appearing in a tuple `f`. -/
noncomputable def witnessUnion {m : ℕ} (f : Fin m → Point × Point × Point) : Finset Point :=
  Finset.univ.biUnion fun i => {(f i).2.1, (f i).2.2}

theorem witnessUnion_card_le {m : ℕ} (f : Fin m → Point × Point × Point) :
    (witnessUnion f).card ≤ 2 * m := by
  unfold witnessUnion
  calc
    (Finset.univ.biUnion fun i : Fin m => ({(f i).2.1, (f i).2.2} : Finset Point)).card
      ≤ ∑ i : Fin m, ({(f i).2.1, (f i).2.2} : Finset Point).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum fun i _ => Finset.card_le_two
    _ = 2 * m := by simp [mul_comm]

theorem witnessUnion_subset_grid {n m : ℕ} {x1 x2 : Point}
    (f : Fin m → yTriples n x1 x2) :
    witnessUnion (fun i => (f i).1) ⊆ RawNibbleTarget.grid n := by
  intro w hw
  obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
  have hmem := (Finset.mem_filter.mp (f i).2).1
  have hprod := (Finset.mem_product.mp hmem).2
  have h2 := Finset.mem_product.mp hprod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwi
  rcases hwi with rfl | rfl
  · exact h2.1
  · exact h2.2

private theorem det_eq_zero_of_two_collinear {a b c d : Point}
    (hab : a ≠ b) (hc : det a c b = 0) (hd : det a d b = 0) :
    det c d a = 0 := by
  have hab_nz : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hab (Prod.ext (by omega) (by omega))
  have h1 : det a c b = 0 := hc
  have h2 : det a d b = 0 := hd
  have hdx : (b.1 - a.1) * det c d a = 0 := by
    unfold det at h1 h2 ⊢
    linear_combination (d.1 - a.1) * h1 - (c.1 - a.1) * h2
  have hdy : (b.2 - a.2) * det c d a = 0 := by
    unfold det at h1 h2 ⊢
    linear_combination (d.2 - a.2) * h1 - (c.2 - a.2) * h2
  rcases hab_nz with hx | hy
  · exact (mul_eq_zero.mp hdx).resolve_left hx
  · exact (mul_eq_zero.mp hdy).resolve_left hy

theorem yTriple_witnesses_mem_offAxis {n : ℕ} {x1 x2 : Point} {p : Point × Point × Point}
    (hp : p ∈ yTriples n x1 x2) :
    p.2.1 ∈ offAxis (RawNibbleTarget.grid n) x1 x2 ∧
      p.2.2 ∈ offAxis (RawNibbleTarget.grid n) x1 x2 := by
  obtain ⟨hmem, hu_ne, hu_det, hv_ne, hv_det, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hzOff, hgrid2⟩ := Finset.mem_product.mp hmem
  obtain ⟨huG, hvG⟩ := Finset.mem_product.mp hgrid2
  have hzDet : det x1 x2 p.1 ≠ 0 := (Finset.mem_filter.mp hzOff).2
  refine ⟨Finset.mem_filter.mpr ⟨huG, fun hu0 => ?_⟩, Finset.mem_filter.mpr ⟨hvG, fun hv0 => ?_⟩⟩
  · have hcol := det_eq_zero_of_two_collinear hu_ne.symm hu0 hu_det
    apply hzDet
    unfold det at hcol ⊢
    linear_combination hcol
  · have hv0' : det x2 x1 p.2.2 = 0 := by unfold det at hv0 ⊢; linear_combination -hv0
    have hcol := det_eq_zero_of_two_collinear hv_ne.symm hv0' hv_det
    apply hzDet
    unfold det at hcol ⊢
    linear_combination -hcol

theorem rawOverlap_card_le_yTriples_sum {n q : ℕ} {s : State} {x1 x2 : Point}
    (hreach : Reachable (sc₀ n) q 0 initial s) :
    ((rawOverlap (sc₀ n) s x1 x2).card : ℝ) ≤
      ∑ p ∈ yTriples n x1 x2, if p.2.1 ∈ s.raw ∧ p.2.2 ∈ s.raw then (1 : ℝ) else 0 := by
  have hraw_grid : s.raw ⊆ RawNibbleTarget.grid n := by
    have h1 := run_raw_subset_grid (sc₀ n) (decode s) q
    rw [reachable_replay (sc₀ n) q s hreach, certifiedSchedule_grid_eq'] at h1
    exact h1
  let F := (yTriples n x1 x2).filter (fun p => p.2.1 ∈ s.raw ∧ p.2.2 ∈ s.raw)
  have hsub : (rawOverlap (sc₀ n) s x1 x2).image Subtype.val ⊆ F.image Prod.fst := by
    intro z hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, hz_det, u, hu, v, hv, huv⟩ := Finset.mem_filter.mp hz'
    obtain ⟨huRaw, hu_ne, hu_det⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvRaw, hv_ne, hv_det⟩ := Finset.mem_filter.mp hv
    have hzG : z'.1 ∈ RawNibbleTarget.grid n := by
      have hzS : z'.1 ∈ (certifiedSchedule cutoff0 eta0 n).grid := z'.2
      rw [← certifiedSchedule_grid_eq' cutoff0 eta0 n]
      exact hzS
    have hp_mem : (z'.1, u, v) ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hzG, hz_det⟩, Finset.mem_product.mpr ⟨hraw_grid huRaw, hraw_grid hvRaw⟩⟩,
        hu_ne, hu_det, hv_ne, hv_det, huv⟩, huRaw, hvRaw⟩
    exact Finset.mem_image.mpr ⟨(z'.1, u, v), hp_mem, rfl⟩
  have hcard : (rawOverlap (sc₀ n) s x1 x2).card ≤ F.card := by
    calc
      (rawOverlap (sc₀ n) s x1 x2).card
        = ((rawOverlap (sc₀ n) s x1 x2).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (F.image Prod.fst).card := Finset.card_le_card hsub
      _ ≤ F.card := Finset.card_image_le
  have hsum_eq : (F.card : ℝ) =
      ∑ p ∈ yTriples n x1 x2, if p.2.1 ∈ s.raw ∧ p.2.2 ∈ s.raw then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [← hsum_eq]
  exact_mod_cast hcard

private theorem yov_case2_fiber_sum_le (n : ℕ) (hn : 1 ≤ n) (x1 x2 u : Point)
    (hx1 : inGrid n x1) (hx2 : inGrid n x2)
    (hu : u ∈ offAxis (RawNibbleTarget.grid n) x1 x2) :
    (∑ z ∈ (offAxis (RawNibbleTarget.grid n) x1 x2).filter (fun z => det x1 z u = 0),
      (((RawNibbleTarget.grid n).filter (fun v => v ≠ x2 ∧ det x2 z v = 0)).card : ℝ)) ≤
      10 * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) := by
  let grid := RawNibbleTarget.grid n
  let S_u := (offAxis grid x1 x2).filter (fun z => det x1 z u = 0)
  obtain ⟨huG, huDet⟩ := Finset.mem_filter.mp hu
  have huIn : inGrid n u := (RawNibbleTarget.mem_grid_iff n u).mp huG
  have hu_ne : x1 ≠ u := fun h => huDet (by rw [← h]; unfold det; ring)
  let d := normalizedDirection x1 u
  let g := displacementGCD x1 u
  obtain ⟨hd_prim, hd_step, hd_pt, _⟩ := normalized_direction_data hu_ne
  change pointAt x1 d (g : ℤ) = u at hd_pt
  have hd_ne : d ≠ (0, 0) := by
    intro h0
    have hgcd : d.1.gcd d.2 = 1 := hd_prim
    rw [h0] at hgcd
    norm_num at hgcd
  have hd_off : detFromLine x1 d x2 ≠ 0 := by
    intro heq
    apply huDet
    have hline : det x1 (pointAt x1 d (g : ℤ)) x2 = (g : ℤ) * detFromLine x1 d x2 :=
      det_pointAt x1 d x2 (g : ℤ)
    rw [hd_pt, heq, mul_zero] at hline
    unfold det at hline ⊢
    linear_combination -hline
  have hd_step_le : step d ≤ (n : ℤ) := by
    have hstep_eq : step d = (directionSize d : ℤ) := by
      simp [step, directionSize, Nat.cast_max]
    have hd_lt : directionSize d < n :=
      directionSize_normalizedDirection_lt hx1 huIn hu_ne.symm
    rw [hstep_eq]
    exact_mod_cast hd_lt.le
  have hd_det_le : (detFromLine x1 d x2).natAbs ≤ 2 * n * n :=
    determinant_natAbs_le x1 d x2 n hx1 hx2 hd_step_le
  have htau_le : ((detFromLine x1 d x2).natAbs.divisors.card : ℝ) ≤ (tauMax (2 * n * n) : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun m : ℕ => m.divisors.card)
      (Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hd_off, hd_det_le⟩)
  have hu_df : detFromLine x1 d u = 0 := by
    rw [← hd_pt]
    unfold detFromLine pointAt
    dsimp
    ring
  have hz_df : ∀ z ∈ S_u, detFromLine x1 d z = 0 := by
    intro z hz
    have hdetz := (Finset.mem_filter.mp hz).2
    have hdetu : det x1 u z = 0 := by unfold det at hdetz ⊢; linear_combination -hdetz
    exact (det_eq_zero_iff_detFromLine_eq_zero hd_ne hu_ne.symm hu_df z).mp hdetu
  let param (z : S_u) : ℤ := Classical.choose (exists_pointAt_of_det_zero hd_prim (hz_df z.1 z.2))
  have hParam (z : S_u) : pointAt x1 d (param z) = z.1 :=
    Classical.choose_spec (exists_pointAt_of_det_zero hd_prim (hz_df z.1 z.2))
  let params : Finset ℤ := S_u.attach.image param
  have hparams_card : params.card ≤ n := by
    refine grid_parameters_card_le x1 d params n hd_step fun k hk => ?_
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hk
    rw [hParam z]
    have hzG := (Finset.mem_filter.mp (Finset.mem_filter.mp z.2).1).1
    exact (RawNibbleTarget.mem_grid_iff n z.1).mp hzG
  have hz_sec : ∀ z ∈ S_u,
      ((grid.filter (fun v => v ≠ x2 ∧ det x2 z v = 0)).card : ℝ) ≤
        2 * (n : ℝ) * reciprocalStep x2 z := by
    intro z hz
    have hzOff := (Finset.mem_filter.mp hz).1
    obtain ⟨hzG, hzDet⟩ := Finset.mem_filter.mp hzOff
    have hz_in : inGrid n z := (RawNibbleTarget.mem_grid_iff n z).mp hzG
    have hne2 : x2 ≠ z := fun h => hzDet (by rw [← h]; unfold det; ring)
    have hgcd2 : 0 < displacementGCD x2 z := by
      by_cases hx : z.1 - x2.1 = 0
      · have hy : z.2 - x2.2 ≠ 0 := fun h =>
          hne2 (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp h).symm)
        exact Int.gcd_pos_of_ne_zero_right _ hy
      · exact Int.gcd_pos_of_ne_zero_left _ hx
    exact grid_secant_card_le x2 z (grid.filter (fun v => v ≠ x2 ∧ det x2 z v = 0)) n
      hx2 hz_in hgcd2 (fun v hv => (RawNibbleTarget.mem_grid_iff n v).mp (Finset.mem_filter.mp hv).1)
      (fun v hv => (Finset.mem_filter.mp hv).2.2)
  have hsum_bij : (∑ z ∈ S_u, reciprocalStep x2 z) =
      ∑ k ∈ params, reciprocalStep x2 (pointAt x1 d k) := by
    calc
      ∑ z ∈ S_u, reciprocalStep x2 z
        = ∑ z ∈ S_u.attach, reciprocalStep x2 z.1 := by
            rw [← Finset.sum_attach S_u (fun z => reciprocalStep x2 z)]
      _ = ∑ z ∈ S_u.attach, reciprocalStep x2 (pointAt x1 d (param z)) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [hParam z]
      _ = ∑ k ∈ params, reciprocalStep x2 (pointAt x1 d k) := by
            symm
            refine Finset.sum_image fun a _ b _ hab => ?_
            apply Subtype.ext
            exact (hParam a).symm.trans ((congrArg (pointAt x1 d) hab).trans (hParam b))
  have hdiv := divisor_full_sum_le x1 d x2 params n hn hparams_card hd_prim hd_off hd_step
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hstep1 : (1 : ℝ) ≤ (step d : ℝ) := by exact_mod_cast hd_step
  have hcoef_le : 1 + (4 / (step d : ℝ)) * (1 + Real.log (n : ℝ)) ≤
      5 * (1 + Real.log (n : ℝ)) := by
    have h4 : 4 / (step d : ℝ) ≤ 4 := div_le_self (by norm_num) hstep1
    nlinarith [hlog_nn]
  have hsum_recip : (∑ z ∈ S_u, reciprocalStep x2 z) ≤
      5 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) := by
    rw [hsum_bij]
    refine hdiv.trans ?_
    calc
      ((detFromLine x1 d x2).natAbs.divisors.card : ℝ) *
          (1 + (4 / (step d : ℝ)) * (1 + Real.log (n : ℝ)))
        ≤ (tauMax (2 * n * n) : ℝ) * (5 * (1 + Real.log (n : ℝ))) :=
          mul_le_mul htau_le hcoef_le (by positivity) (by positivity)
      _ = 5 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) := by ring
  calc
    ∑ z ∈ S_u, (((grid.filter (fun v => v ≠ x2 ∧ det x2 z v = 0)).card : ℝ))
      ≤ ∑ z ∈ S_u, 2 * (n : ℝ) * reciprocalStep x2 z := Finset.sum_le_sum hz_sec
    _ = 2 * (n : ℝ) * ∑ z ∈ S_u, reciprocalStep x2 z := by rw [Finset.mul_sum]
    _ ≤ 2 * (n : ℝ) * (5 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_recip (by positivity)
    _ = 10 * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) := by ring

/-- Deterministic per-step growth factor for the 4-case `Yov` peeling induction. -/
noncomputable def yovStepBound (n K : ℕ) (R : ℝ) : ℝ :=
  480 * R ^ 2 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 +
    20 * (K : ℝ) * R * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) +
    (K : ℝ) ^ 2

theorem yovStepBound_nonneg (n K : ℕ) (R : ℝ) (hn : 1 ≤ n) (hR : 0 ≤ R) :
    0 ≤ yovStepBound n K R := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hn1]
  unfold yovStepBound
  positivity

private theorem yov_one_step_peeling (n K : ℕ) (x1 x2 : Point) (hn : 1 ≤ n)
    (hx1 : inGrid n x1) (hx2 : inGrid n x2) (hx12 : x1 ≠ x2)
    (T : Finset Point) (hT : T ⊆ offAxis (RawNibbleTarget.grid n) x1 x2) (hTK : T.card ≤ K)
    {p_rate R : ℝ} (hp0 : 0 ≤ p_rate) (hpR : p_rate ≤ R / (n : ℝ)) (hR0 : 0 ≤ R) :
    (∑ p ∈ yTriples n x1 x2, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) ≤
      p_rate ^ T.card * yovStepBound n K R := by
  let grid := RawNibbleTarget.grid n
  let Y := yTriples n x1 x2
  let A1 := Y.filter (fun p => p.2.1 ∉ T ∧ p.2.2 ∉ T)
  let A2 := Y.filter (fun p => p.2.1 ∈ T ∧ p.2.2 ∉ T)
  let A3 := Y.filter (fun p => p.2.1 ∉ T ∧ p.2.2 ∈ T)
  let A4 := Y.filter (fun p => p.2.1 ∈ T ∧ p.2.2 ∈ T)
  have hsplit :
      (∑ p ∈ Y, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) =
        (∑ p ∈ A1, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) +
        (∑ p ∈ A2, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) +
        (∑ p ∈ A3, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) +
        (∑ p ∈ A4, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) := by
    have h0 := Finset.sum_filter_add_sum_filter_not Y (fun p => p.2.1 ∉ T)
      (fun p => p_rate ^ (T ∪ {p.2.1, p.2.2}).card)
    have hL := Finset.sum_filter_add_sum_filter_not (Y.filter fun p => p.2.1 ∉ T)
      (fun p => p.2.2 ∉ T) (fun p => p_rate ^ (T ∪ {p.2.1, p.2.2}).card)
    have hR := Finset.sum_filter_add_sum_filter_not (Y.filter fun p => ¬ p.2.1 ∉ T)
      (fun p => p.2.2 ∉ T) (fun p => p_rate ^ (T ∪ {p.2.1, p.2.2}).card)
    have hA1 : (Y.filter fun p => p.2.1 ∉ T).filter (fun p => p.2.2 ∉ T) = A1 := by
      ext p; simp [A1, and_assoc]
    have hA3 : (Y.filter fun p => p.2.1 ∉ T).filter (fun p => ¬ p.2.2 ∉ T) = A3 := by
      ext p; simp [A3, and_assoc]
    have hA2 : (Y.filter fun p => ¬ p.2.1 ∉ T).filter (fun p => p.2.2 ∉ T) = A2 := by
      ext p; simp [A2, and_assoc]
    have hA4 : (Y.filter fun p => ¬ p.2.1 ∉ T).filter (fun p => ¬ p.2.2 ∉ T) = A4 := by
      ext p; simp [A4, and_assoc]
    rw [hA1, hA3] at hL
    rw [hA2, hA4] at hR
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hTK_R : (T.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hTK
  have hgrid_in : ∀ z ∈ grid, inGrid n z := fun z hz => (RawNibbleTarget.mem_grid_iff n z).mp hz
  -- Case 1: u ∉ T, v ∉ T
  have hA1_eq : (∑ p ∈ A1, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) =
      p_rate ^ T.card * ((A1.card : ℝ) * p_rate ^ 2) := by
    have hterm : ∀ p ∈ A1, p_rate ^ (T ∪ {p.2.1, p.2.2}).card = p_rate ^ T.card * p_rate ^ 2 := by
      intro p hp
      obtain ⟨hpY, huT, hvT⟩ := Finset.mem_filter.mp hp
      have huv : p.2.1 ≠ p.2.2 := (Finset.mem_filter.mp hpY).2.2.2.2.2
      have hcard : (T ∪ {p.2.1, p.2.2}).card = T.card + 2 := by
        rw [Finset.union_comm, show ({p.2.1, p.2.2} : Finset Point) ∪ T =
          insert p.2.1 (insert p.2.2 T) from by ext w; simp]
        rw [Finset.card_insert_of_notMem (by simp [huT, huv]), Finset.card_insert_of_notMem hvT]
      rw [hcard, pow_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  have hA1_card : (A1.card : ℝ) ≤
      480 * (n : ℝ) ^ 2 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
    let L1 (z : Point) := grid.filter (fun u => u ≠ x1 ∧ det x1 z u = 0)
    let L2 (z : Point) := grid.filter (fun v => v ≠ x2 ∧ det x2 z v = 0)
    let U1 := (offAxis grid x1 x2).biUnion (fun z => ({z} : Finset Point) ×ˢ (L1 z ×ˢ L2 z))
    have hsub1 : A1 ⊆ U1 := by
      intro p hp
      obtain ⟨hpY, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hmem, hu_ne, hu_det, hv_ne, hv_det, _⟩ := Finset.mem_filter.mp hpY
      obtain ⟨hzOff, hgrid2⟩ := Finset.mem_product.mp hmem
      obtain ⟨huG, hvG⟩ := Finset.mem_product.mp hgrid2
      exact Finset.mem_biUnion.mpr ⟨p.1, hzOff, Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨huG, hu_ne, hu_det⟩,
          Finset.mem_filter.mpr ⟨hvG, hv_ne, hv_det⟩⟩⟩⟩
    have hcard_le : (A1.card : ℝ) ≤
        ∑ z ∈ offAxis grid x1 x2, ((L1 z).card : ℝ) * ((L2 z).card : ℝ) := by
      have h1 : A1.card ≤ ∑ z ∈ offAxis grid x1 x2,
          (({z} : Finset Point) ×ˢ (L1 z ×ˢ L2 z)).card :=
        (Finset.card_le_card hsub1).trans Finset.card_biUnion_le
      have h2 : (A1.card : ℝ) ≤ ∑ z ∈ offAxis grid x1 x2,
          (((({z} : Finset Point) ×ˢ (L1 z ×ˢ L2 z)).card : ℝ)) := by exact_mod_cast h1
      refine h2.trans_eq (Finset.sum_congr rfl fun z _ => ?_)
      simp [Finset.card_product]
    have hz_term : ∀ z ∈ offAxis grid x1 x2,
        ((L1 z).card : ℝ) * ((L2 z).card : ℝ) ≤
          4 * (n : ℝ) ^ 2 * (reciprocalStep x1 z * reciprocalStep x2 z) := by
      intro z hz
      obtain ⟨hzG, hzDet⟩ := Finset.mem_filter.mp hz
      have hzIn : inGrid n z := hgrid_in z hzG
      have hne1 : x1 ≠ z := fun h => hzDet (by rw [← h]; unfold det; ring)
      have hne2 : x2 ≠ z := fun h => hzDet (by rw [← h]; unfold det; ring)
      have hgcd : ∀ a b : Point, a ≠ b → 0 < displacementGCD a b := fun a b hab => by
        by_cases hx : b.1 - a.1 = 0
        · have hy : b.2 - a.2 ≠ 0 := fun h =>
            hab (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp h).symm)
          exact Int.gcd_pos_of_ne_zero_right _ hy
        · exact Int.gcd_pos_of_ne_zero_left _ hx
      have hc1 : ((L1 z).card : ℝ) ≤ 2 * (n : ℝ) * reciprocalStep x1 z :=
        grid_secant_card_le x1 z (L1 z) n hx1 hzIn (hgcd x1 z hne1)
          (fun u hu => hgrid_in u (Finset.mem_filter.mp hu).1)
          (fun u hu => (Finset.mem_filter.mp hu).2.2)
      have hc2 : ((L2 z).card : ℝ) ≤ 2 * (n : ℝ) * reciprocalStep x2 z :=
        grid_secant_card_le x2 z (L2 z) n hx2 hzIn (hgcd x2 z hne2)
          (fun v hv => hgrid_in v (Finset.mem_filter.mp hv).1)
          (fun v hv => (Finset.mem_filter.mp hv).2.2)
      have hrec1 : 0 ≤ reciprocalStep x1 z := by
        unfold reciprocalStep distance; positivity
      calc
        ((L1 z).card : ℝ) * ((L2 z).card : ℝ)
          ≤ (2 * (n : ℝ) * reciprocalStep x1 z) * (2 * (n : ℝ) * reciprocalStep x2 z) :=
            mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (mul_nonneg (by positivity) hrec1)
        _ = 4 * (n : ℝ) ^ 2 * (reciprocalStep x1 z * reciprocalStep x2 z) := by ring
    have hcodeg := codegree_sum_sq_log_le grid x1 x2 n hn hx1 hx2 hgrid_in
    calc
      (A1.card : ℝ) ≤ ∑ z ∈ offAxis grid x1 x2, ((L1 z).card : ℝ) * ((L2 z).card : ℝ) := hcard_le
      _ ≤ ∑ z ∈ offAxis grid x1 x2, 4 * (n : ℝ) ^ 2 * (reciprocalStep x1 z * reciprocalStep x2 z) :=
          Finset.sum_le_sum hz_term
      _ = 4 * (n : ℝ) ^ 2 * ∑ z ∈ offAxis grid x1 x2, reciprocalStep x1 z * reciprocalStep x2 z := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * (n : ℝ) ^ 2 * (120 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcodeg (by positivity)
      _ = 480 * (n : ℝ) ^ 2 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by ring
  have hA1_bound : (∑ p ∈ A1, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) ≤
      p_rate ^ T.card * (480 * R ^ 2 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) ^ 2) := by
    rw [hA1_eq]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
    have hp2 : p_rate ^ 2 ≤ (R / (n : ℝ)) ^ 2 := pow_le_pow_left₀ hp0 hpR 2
    calc
      (A1.card : ℝ) * p_rate ^ 2
        ≤ (480 * (n : ℝ) ^ 2 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) ^ 2) *
            (R / (n : ℝ)) ^ 2 :=
          mul_le_mul hA1_card hp2 (pow_nonneg hp0 2) (by positivity)
      _ = 480 * R ^ 2 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
          field_simp [hn_pos.ne']
  -- Case 2: u ∈ T, v ∉ T
  have hA2_eq : (∑ p ∈ A2, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) =
      p_rate ^ T.card * ((A2.card : ℝ) * p_rate) := by
    have hterm : ∀ p ∈ A2, p_rate ^ (T ∪ {p.2.1, p.2.2}).card = p_rate ^ T.card * p_rate := by
      intro p hp
      obtain ⟨_, huT, hvT⟩ := Finset.mem_filter.mp hp
      have heq : T ∪ {p.2.1, p.2.2} = insert p.2.2 T := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (hw | rfl | rfl)
          · exact Or.inr hw
          · exact Or.inr huT
          · exact Or.inl rfl
        · rintro (rfl | hw)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl hw
      rw [heq, Finset.card_insert_of_notMem hvT, pow_succ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  have hA2_card : (A2.card : ℝ) ≤
      10 * (K : ℝ) * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) := by
    let F2 (u : Point) :=
      ((offAxis grid x1 x2).filter (fun z => det x1 z u = 0)).biUnion fun z =>
        ((grid.filter (fun v => v ≠ x2 ∧ det x2 z v = 0)).image fun v => (z, u, v))
    have hsub2 : A2 ⊆ T.biUnion F2 := by
      intro p hp
      obtain ⟨hpY, huT, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hmem, _, hu_det, hv_ne, hv_det, _⟩ := Finset.mem_filter.mp hpY
      obtain ⟨hzOff, hgrid2⟩ := Finset.mem_product.mp hmem
      have hvG := (Finset.mem_product.mp hgrid2).2
      refine Finset.mem_biUnion.mpr ⟨p.2.1, huT, Finset.mem_biUnion.mpr ⟨p.1,
        Finset.mem_filter.mpr ⟨hzOff, hu_det⟩, Finset.mem_image.mpr
          ⟨p.2.2, Finset.mem_filter.mpr ⟨hvG, hv_ne, hv_det⟩, rfl⟩⟩⟩
    have hF2_card : ∀ u ∈ T,
        ((F2 u).card : ℝ) ≤ 10 * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) := by
      intro u hu
      have h1 : (F2 u).card ≤ ∑ z ∈ (offAxis grid x1 x2).filter (fun z => det x1 z u = 0),
          (grid.filter (fun v => v ≠ x2 ∧ det x2 z v = 0)).card := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_image_le)
      have h2 : ((F2 u).card : ℝ) ≤ ∑ z ∈ (offAxis grid x1 x2).filter (fun z => det x1 z u = 0),
          ((grid.filter (fun v => v ≠ x2 ∧ det x2 z v = 0)).card : ℝ) := by exact_mod_cast h1
      exact h2.trans (yov_case2_fiber_sum_le n hn x1 x2 u hx1 hx2 (hT hu))
    have hT_card : (A2.card : ℝ) ≤ ∑ u ∈ T, ((F2 u).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub2).trans Finset.card_biUnion_le
    calc
      (A2.card : ℝ) ≤ ∑ u ∈ T, ((F2 u).card : ℝ) := hT_card
      _ ≤ ∑ _u ∈ T, (10 * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) :=
          Finset.sum_le_sum hF2_card
      _ = (T.card : ℝ) * (10 * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (10 * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hTK_R (by positivity)
      _ = 10 * (K : ℝ) * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) := by ring
  have hA2_bound : (∑ p ∈ A2, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) ≤
      p_rate ^ T.card * (10 * (K : ℝ) * R * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) := by
    rw [hA2_eq]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
    calc
      (A2.card : ℝ) * p_rate
        ≤ (10 * (K : ℝ) * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) *
            (R / (n : ℝ)) := mul_le_mul hA2_card hpR hp0 (by positivity)
      _ = 10 * (K : ℝ) * R * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) := by
          field_simp [hn_pos.ne']
  -- Case 3: u ∉ T, v ∈ T (symmetric to Case 2)
  have hA3_eq : (∑ p ∈ A3, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) =
      p_rate ^ T.card * ((A3.card : ℝ) * p_rate) := by
    have hterm : ∀ p ∈ A3, p_rate ^ (T ∪ {p.2.1, p.2.2}).card = p_rate ^ T.card * p_rate := by
      intro p hp
      obtain ⟨_, huT, hvT⟩ := Finset.mem_filter.mp hp
      have heq : T ∪ {p.2.1, p.2.2} = insert p.2.1 T := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (hw | rfl | rfl)
          · exact Or.inr hw
          · exact Or.inl rfl
          · exact Or.inr hvT
        · rintro (rfl | hw)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hw
      rw [heq, Finset.card_insert_of_notMem huT, pow_succ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  have hA3_card : (A3.card : ℝ) ≤
      10 * (K : ℝ) * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) := by
    let F3 (v : Point) :=
      ((offAxis grid x2 x1).filter (fun z => det x2 z v = 0)).biUnion fun z =>
        ((grid.filter (fun u => u ≠ x1 ∧ det x1 z u = 0)).image fun u => (z, u, v))
    have hsub3 : A3 ⊆ T.biUnion F3 := by
      intro p hp
      obtain ⟨hpY, _, hvT⟩ := Finset.mem_filter.mp hp
      obtain ⟨hmem, hu_ne, hu_det, _, hv_det, _⟩ := Finset.mem_filter.mp hpY
      obtain ⟨hzOff, hgrid2⟩ := Finset.mem_product.mp hmem
      have huG := (Finset.mem_product.mp hgrid2).1
      obtain ⟨hzG, hzDet⟩ := Finset.mem_filter.mp hzOff
      have hzOff21 : p.1 ∈ offAxis grid x2 x1 := Finset.mem_filter.mpr ⟨hzG, fun h => by
        apply hzDet; unfold det at h ⊢; linear_combination -h⟩
      refine Finset.mem_biUnion.mpr ⟨p.2.2, hvT, Finset.mem_biUnion.mpr ⟨p.1,
        Finset.mem_filter.mpr ⟨hzOff21, hv_det⟩, Finset.mem_image.mpr
          ⟨p.2.1, Finset.mem_filter.mpr ⟨huG, hu_ne, hu_det⟩, rfl⟩⟩⟩
    have hF3_card : ∀ v ∈ T,
        ((F3 v).card : ℝ) ≤ 10 * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) := by
      intro v hv
      have h1 : (F3 v).card ≤ ∑ z ∈ (offAxis grid x2 x1).filter (fun z => det x2 z v = 0),
          (grid.filter (fun u => u ≠ x1 ∧ det x1 z u = 0)).card := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_image_le)
      have h2 : ((F3 v).card : ℝ) ≤ ∑ z ∈ (offAxis grid x2 x1).filter (fun z => det x2 z v = 0),
          ((grid.filter (fun u => u ≠ x1 ∧ det x1 z u = 0)).card : ℝ) := by exact_mod_cast h1
      have hv21 : v ∈ offAxis grid x2 x1 := by
        obtain ⟨hvG, hvDet⟩ := Finset.mem_filter.mp (hT hv)
        exact Finset.mem_filter.mpr ⟨hvG, fun h => by
          apply hvDet; unfold det at h ⊢; linear_combination -h⟩
      exact h2.trans (yov_case2_fiber_sum_le n hn x2 x1 v hx2 hx1 hv21)
    have hT_card : (A3.card : ℝ) ≤ ∑ v ∈ T, ((F3 v).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub3).trans Finset.card_biUnion_le
    calc
      (A3.card : ℝ) ≤ ∑ v ∈ T, ((F3 v).card : ℝ) := hT_card
      _ ≤ ∑ _v ∈ T, (10 * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) :=
          Finset.sum_le_sum hF3_card
      _ = (T.card : ℝ) * (10 * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (10 * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hTK_R (by positivity)
      _ = 10 * (K : ℝ) * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) := by ring
  have hA3_bound : (∑ p ∈ A3, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) ≤
      p_rate ^ T.card * (10 * (K : ℝ) * R * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) := by
    rw [hA3_eq]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
    calc
      (A3.card : ℝ) * p_rate
        ≤ (10 * (K : ℝ) * (n : ℝ) * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) *
            (R / (n : ℝ)) := mul_le_mul hA3_card hpR hp0 (by positivity)
      _ = 10 * (K : ℝ) * R * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) := by
          field_simp [hn_pos.ne']
  -- Case 4: u ∈ T, v ∈ T
  have hA4_eq : (∑ p ∈ A4, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) =
      p_rate ^ T.card * (A4.card : ℝ) := by
    have hterm : ∀ p ∈ A4, p_rate ^ (T ∪ {p.2.1, p.2.2}).card = p_rate ^ T.card := by
      intro p hp
      obtain ⟨_, huT, hvT⟩ := Finset.mem_filter.mp hp
      have heq : T ∪ {p.2.1, p.2.2} = T := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (hw | rfl | rfl); exact hw; exact huT; exact hvT, Or.inl⟩
      rw [heq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hA4_card : (A4.card : ℝ) ≤ (K : ℝ) ^ 2 := by
    have hinj : Set.InjOn (fun p : Point × Point × Point => (p.2.1, p.2.2)) A4 := by
      intro p hp q hq hpq
      have hu_eq : p.2.1 = q.2.1 := congrArg Prod.fst hpq
      have hv_eq : p.2.2 = q.2.2 := congrArg Prod.snd hpq
      obtain ⟨hpY, huT, hvT⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqY, _, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hpM, _, hp1, _, hp2, _⟩ := Finset.mem_filter.mp hpY
      obtain ⟨hqM, _, hq1, _, hq2, _⟩ := Finset.mem_filter.mp hqY
      have hz1Off := (Finset.mem_product.mp hpM).1
      have hz1Det := (Finset.mem_filter.mp hz1Off).2
      have huDet := (Finset.mem_filter.mp (hT huT)).2
      have hvDet := (Finset.mem_filter.mp (hT hvT)).2
      have hu_ne : p.2.1 ≠ x1 := fun h => huDet (by rw [h]; unfold det; ring)
      have hv_ne : p.2.2 ≠ x2 := fun h => hvDet (by rw [h]; unfold det; ring)
      have hz_eq : p.1 = q.1 := by
        by_contra hzz'
        have hcol1 := det_eq_zero_of_two_collinear hu_ne.symm (c := p.1) (d := q.1)
          hp1 (by rw [hu_eq]; exact hq1)
        have hcol2 := det_eq_zero_of_two_collinear hv_ne.symm (c := p.1) (d := q.1)
          hp2 (by rw [hv_eq]; exact hq2)
        have hcol := det_eq_zero_of_two_collinear hzz' (c := x1) (d := x2)
          (by unfold det at hcol1 ⊢; linear_combination -hcol1)
          (by unfold det at hcol2 ⊢; linear_combination -hcol2)
        exact hz1Det hcol
      exact Prod.ext hz_eq (Prod.ext hu_eq hv_eq)
    have himg : A4.image (fun p => (p.2.1, p.2.2)) ⊆ T ×ˢ T := by
      intro uv huv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp huv
      obtain ⟨_, huT, hvT⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨huT, hvT⟩
    have hnat : A4.card ≤ T.card ^ 2 := by
      calc
        A4.card = (A4.image fun p => (p.2.1, p.2.2)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (T ×ˢ T).card := Finset.card_le_card himg
        _ = T.card ^ 2 := by rw [Finset.card_product, sq]
    calc
      (A4.card : ℝ) ≤ (T.card : ℝ) ^ 2 := by exact_mod_cast hnat
      _ ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hTK_R 2
  have hA4_bound : (∑ p ∈ A4, p_rate ^ (T ∪ {p.2.1, p.2.2}).card) ≤
      p_rate ^ T.card * (K : ℝ) ^ 2 := by
    rw [hA4_eq]
    exact mul_le_mul_of_nonneg_left hA4_card (pow_nonneg hp0 _)
  rw [hsplit]
  calc
    _ ≤ p_rate ^ T.card * (480 * R ^ 2 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) ^ 2) +
          p_rate ^ T.card * (10 * (K : ℝ) * R * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) +
          p_rate ^ T.card * (10 * (K : ℝ) * R * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) +
          p_rate ^ T.card * (K : ℝ) ^ 2 := by
        exact add_le_add (add_le_add (add_le_add hA1_bound hA2_bound) hA3_bound) hA4_bound
    _ = p_rate ^ T.card * yovStepBound n K R := by
        unfold yovStepBound
        ring

theorem yov_moment_sum_le (n m K : ℕ) (x1 x2 : Point) (hn : 1 ≤ n)
    (hx1 : inGrid n x1) (hx2 : inGrid n x2) (hx12 : x1 ≠ x2)
    (T : Finset Point) (hT : T ⊆ offAxis (RawNibbleTarget.grid n) x1 x2)
    (hTK : T.card + 2 * m ≤ K) {p_rate R : ℝ}
    (hp0 : 0 ≤ p_rate) (hpR : p_rate ≤ R / (n : ℝ)) (hR0 : 0 ≤ R) :
    (∑ f : Fin m → yTriples n x1 x2, p_rate ^ (T ∪ witnessUnion (fun i => (f i).1)).card) ≤
      p_rate ^ T.card * (yovStepBound n K R) ^ m := by
  induction m generalizing T with
  | zero =>
    have hsub : Subsingleton (Fin 0 → yTriples n x1 x2) := inferInstance
    have hf0 : Fin 0 → yTriples n x1 x2 := Fin.elim0
    have heq : (∑ f : Fin 0 → yTriples n x1 x2,
        p_rate ^ (T ∪ witnessUnion (fun i => (f i).1)).card) =
        p_rate ^ (T ∪ witnessUnion (fun i => (hf0 i).1)).card :=
      Finset.sum_unique_nonempty _ _ (by simp)
    have hw0 : witnessUnion (fun i : Fin 0 => (hf0 i).1) = ∅ := by
      ext w
      simp [witnessUnion]
    rw [heq, hw0, Finset.union_empty, pow_zero, mul_one]
  | succ m' ih =>
    let S := ↥(yTriples n x1 x2)
    let e := (Fin.consEquiv (fun _ : Fin (m' + 1) => S)).symm
    have hreindex :
        (∑ f : Fin (m' + 1) → S,
          p_rate ^ (T ∪ witnessUnion (fun i => (f i).1)).card) =
        ∑ p : S, ∑ g : Fin m' → S,
          p_rate ^ (T ∪ witnessUnion (fun i => (Fin.cons (α := fun _ => S) p g i).1)).card := by
      have h1 : (∑ p : S, ∑ g : Fin m' → S,
          p_rate ^ (T ∪ witnessUnion (fun i => (Fin.cons (α := fun _ => S) p g i).1)).card) =
        ∑ x : S × (Fin m' → S),
          p_rate ^ (T ∪ witnessUnion (fun i =>
            (Fin.cons (α := fun _ => S) x.1 x.2 i).1)).card :=
        (Fintype.sum_prod_type (fun x : S × (Fin m' → S) =>
          p_rate ^ (T ∪ witnessUnion (fun i =>
            (Fin.cons (α := fun _ => S) x.1 x.2 i).1)).card)).symm
      rw [h1]
      exact Fintype.sum_equiv e _ _ fun f => by
        have hcons : Fin.cons (α := fun _ => S) (e f).1 (e f).2 = f := e.symm_apply_apply f
        rw [← hcons]
        rfl
    rw [hreindex, Finset.sum_comm]
    have hstep_g : ∀ g : Fin m' → S,
        (∑ p : S,
          p_rate ^ (T ∪ witnessUnion (fun i => (Fin.cons (α := fun _ => S) p g i).1)).card) ≤
          p_rate ^ (T ∪ witnessUnion (fun i => (g i).1)).card * yovStepBound n K R := by
      intro g
      let T' := T ∪ witnessUnion (fun i => (g i).1)
      have hT' : T' ⊆ offAxis (RawNibbleTarget.grid n) x1 x2 := by
        intro w hw
        rcases Finset.mem_union.mp hw with hwT | hwU
        · exact hT hwT
        · obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hwU
          have hmem := yTriple_witnesses_mem_offAxis (g i).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwi
          rcases hwi with rfl | rfl
          · exact hmem.1
          · exact hmem.2
      have hT'K : T'.card ≤ K := by
        calc
          T'.card ≤ T.card + (witnessUnion (fun i => (g i).1)).card := Finset.card_union_le _ _
          _ ≤ T.card + 2 * m' := Nat.add_le_add_left (witnessUnion_card_le _) _
          _ ≤ K := by omega
      have hpeel := yov_one_step_peeling n K x1 x2 hn hx1 hx2 hx12 T' hT' hT'K hp0 hpR hR0
      have hrewrite :
          (∑ p : S,
            p_rate ^ (T ∪ witnessUnion (fun i => (Fin.cons (α := fun _ => S) p g i).1)).card) =
          ∑ p ∈ yTriples n x1 x2, p_rate ^ (T' ∪ {p.2.1, p.2.2}).card := by
        rw [← Finset.sum_coe_sort (yTriples n x1 x2) (fun p => p_rate ^ (T' ∪ {p.2.1, p.2.2}).card)]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 2
        ext w
        simp only [T', witnessUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (hw | ⟨i, hwi⟩)
          · exact Or.inl (Or.inl hw)
          · refine Fin.cases ?_ ?_ i hwi
            · intro hw0
              exact Or.inr hw0
            · intro j hwj
              exact Or.inl (Or.inr ⟨j, hwj⟩)
        · rintro ((hw | ⟨j, hwj⟩) | hwp)
          · exact Or.inl hw
          · exact Or.inr ⟨j.succ, hwj⟩
          · exact Or.inr ⟨0, hwp⟩
      rw [hrewrite]
      exact hpeel
    calc
      ∑ g : Fin m' → S, ∑ p : S,
          p_rate ^ (T ∪ witnessUnion (fun i => (Fin.cons (α := fun _ => S) p g i).1)).card
        ≤ ∑ g : Fin m' → S,
            p_rate ^ (T ∪ witnessUnion (fun i => (g i).1)).card * yovStepBound n K R :=
          Finset.sum_le_sum fun g _ => hstep_g g
      _ = (∑ g : Fin m' → S,
            p_rate ^ (T ∪ witnessUnion (fun i => (g i).1)).card) * yovStepBound n K R := by
          rw [← Finset.sum_mul]
      _ ≤ (p_rate ^ T.card * yovStepBound n K R ^ m') * yovStepBound n K R :=
          mul_le_mul_of_nonneg_right (ih T hT (by omega)) (yovStepBound_nonneg n K R hn hR0)
      _ = p_rate ^ T.card * yovStepBound n K R ^ (m' + 1) := by rw [pow_succ]; ring

/-- Moment order for `Comp.yov`: `yovStepBound` is `o(n^(eta0/4))` while the threshold is
`n^(eta0/2)`, giving decay `n^(-(eta0/4))` per order. -/
noncomputable def yovOrder : ℕ := Nat.ceil ((20 : ℝ) / (eta0 / 4))

theorem yovOrder_mul_slack_ge : (20 : ℝ) ≤ (yovOrder : ℝ) * (eta0 / 4) := by
  unfold yovOrder
  exact (div_le_iff₀ (show (0 : ℝ) < eta0 / 4 by norm_num [eta0])).mp (Nat.le_ceil _)

theorem eventually_yovStepBound_le (K : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n in atTop, yovStepBound n K R ≤ (n : ℝ) ^ (eta0 / 4) := by
  obtain ⟨Cτ, hCτ_pos, hτ⟩ := tauSup_le_rpow (show (0 : ℝ) < eta0 / 32 by norm_num [eta0])
  let C1 : ℝ := Cτ * (2 : ℝ) ^ (eta0 / 32)
  let C2 : ℝ := 1 + (eta0 / 32)⁻¹
  let Ctot : ℝ := 480 * R ^ 2 * C1 * C2 ^ 2 + 20 * (K : ℝ) * R * C1 * C2 + (K : ℝ) ^ 2
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp [C2, eta0]; positivity
  have hCtot_nn : 0 ≤ Ctot := by dsimp [Ctot]; positivity
  have hlim : Tendsto (fun n : ℕ => Ctot * (n : ℝ) ^ (-(eta0 / 8))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_natCast_rpow_neg_atTop (show (0 : ℝ) < eta0 / 8 by norm_num [eta0])).const_mul Ctot
  have hsmall := (hlim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  filter_upwards [eventually_ge_atTop (1 : ℕ), hsmall] with n hn1 hle1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hN : 1 ≤ 2 * n * n := by nlinarith
  have htau : (tauMax (2 * n * n) : ℝ) ≤ C1 * (n : ℝ) ^ (eta0 / 16) := by
    have h0 := hτ (2 * n * n) hN
    have hmul : ((2 * n * n : ℕ) : ℝ) ^ (eta0 / 32) =
        (2 : ℝ) ^ (eta0 / 32) * (n : ℝ) ^ (eta0 / 16) := by
      have hcast : ((2 * n * n : ℕ) : ℝ) = (2 : ℝ) * ((n : ℝ) ^ (2 : ℝ)) := by
        push_cast
        rw [Real.rpow_two]
        ring
      rw [hcast, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le]
      congr 2
      ring
    calc
      (tauMax (2 * n * n) : ℝ) ≤ Cτ * ((2 * n * n : ℕ) : ℝ) ^ (eta0 / 32) := h0
      _ = C1 * (n : ℝ) ^ (eta0 / 16) := by rw [hmul]; dsimp [C1]; ring
  have hlog : 1 + Real.log (n : ℝ) ≤ C2 * (n : ℝ) ^ (eta0 / 32) := by
    have h1 := Real.log_le_rpow_div hn_pos.le (show (0 : ℝ) < eta0 / 32 by norm_num [eta0])
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 32) :=
      Real.one_le_rpow hnR (by norm_num [eta0])
    have h2 : Real.log (n : ℝ) ≤ (eta0 / 32)⁻¹ * (n : ℝ) ^ (eta0 / 32) := by
      simpa only [div_eq_mul_inv, mul_comm] using h1
    dsimp [C2]
    linarith
  have hlog_nn : 0 ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hnR]
  have hlog_sq : (1 + Real.log (n : ℝ)) ^ 2 ≤ C2 ^ 2 * (n : ℝ) ^ (eta0 / 16) := by
    have h1 : (1 + Real.log (n : ℝ)) ^ 2 ≤ (C2 * (n : ℝ) ^ (eta0 / 32)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog 2
    have h2 : (C2 * (n : ℝ) ^ (eta0 / 32)) ^ 2 = C2 ^ 2 * (n : ℝ) ^ (eta0 / 16) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (eta0 / 32)) 2, ← Real.rpow_mul hn_pos.le]
      congr 2
      ring
    exact h1.trans_eq h2
  have hp1_le : (n : ℝ) ^ (eta0 / 16) * (n : ℝ) ^ (eta0 / 16) = (n : ℝ) ^ (eta0 / 8) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring
  have hp2_le : (n : ℝ) ^ (eta0 / 16) * (n : ℝ) ^ (eta0 / 32) ≤ (n : ℝ) ^ (eta0 / 8) := by
    rw [← Real.rpow_add hn_pos]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
  have hp3_le : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 8) :=
    Real.one_le_rpow hnR (by norm_num [eta0])
  have hterm1 :
      480 * R ^ 2 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 ≤
        480 * R ^ 2 * C1 * C2 ^ 2 * (n : ℝ) ^ (eta0 / 8) := by
    have hm := mul_le_mul htau hlog_sq (by positivity) (by positivity)
    calc
      480 * R ^ 2 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) ^ 2
        = (480 * R ^ 2) * ((tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) ^ 2) := by ring
      _ ≤ (480 * R ^ 2) * ((C1 * (n : ℝ) ^ (eta0 / 16)) * (C2 ^ 2 * (n : ℝ) ^ (eta0 / 16))) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 480 * R ^ 2 * C1 * C2 ^ 2 * ((n : ℝ) ^ (eta0 / 16) * (n : ℝ) ^ (eta0 / 16)) := by ring
      _ = 480 * R ^ 2 * C1 * C2 ^ 2 * (n : ℝ) ^ (eta0 / 8) := by rw [hp1_le]
  have hterm2 :
      20 * (K : ℝ) * R * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ)) ≤
        20 * (K : ℝ) * R * C1 * C2 * (n : ℝ) ^ (eta0 / 8) := by
    have hm := mul_le_mul htau hlog hlog_nn (by positivity)
    calc
      20 * (K : ℝ) * R * (tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))
        = (20 * (K : ℝ) * R) * ((tauMax (2 * n * n) : ℝ) * (1 + Real.log (n : ℝ))) := by ring
      _ ≤ (20 * (K : ℝ) * R) * ((C1 * (n : ℝ) ^ (eta0 / 16)) * (C2 * (n : ℝ) ^ (eta0 / 32))) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 20 * (K : ℝ) * R * C1 * C2 * ((n : ℝ) ^ (eta0 / 16) * (n : ℝ) ^ (eta0 / 32)) := by ring
      _ ≤ 20 * (K : ℝ) * R * C1 * C2 * (n : ℝ) ^ (eta0 / 8) :=
          mul_le_mul_of_nonneg_left hp2_le (by dsimp [C1, C2]; positivity)
  have hterm3 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * (n : ℝ) ^ (eta0 / 8) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp3_le (sq_nonneg (K : ℝ))
  have hsum : yovStepBound n K R ≤ Ctot * (n : ℝ) ^ (eta0 / 8) := by
    unfold yovStepBound
    dsimp [Ctot]
    linarith [hterm1, hterm2, hterm3]
  have hmul_pow : Ctot * (n : ℝ) ^ (eta0 / 8) ≤ (n : ℝ) ^ (eta0 / 4) := by
    have hcancel : (n : ℝ) ^ (-(eta0 / 8)) * (n : ℝ) ^ (eta0 / 4) = (n : ℝ) ^ (eta0 / 8) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      ring
    calc
      Ctot * (n : ℝ) ^ (eta0 / 8)
        = Ctot * ((n : ℝ) ^ (-(eta0 / 8)) * (n : ℝ) ^ (eta0 / 4)) := by rw [hcancel]
      _ = (Ctot * (n : ℝ) ^ (-(eta0 / 8))) * (n : ℝ) ^ (eta0 / 4) := by ring
      _ ≤ 1 * (n : ℝ) ^ (eta0 / 4) := mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = (n : ℝ) ^ (eta0 / 4) := one_mul _
  exact hsum.trans hmul_pow

/-- **Single-pair conditional higher-moment tail bound for `Comp.yov` (reachable variant).**
Takes `active` with backward monotonicity, reachable `hcap`, and `hoverlap` for arbitrary
sets of size `≤ 2 * yovOrder` (note no target-round `G2`/`G4` is required!). -/
theorem yov_single_pair_tail_conditional_reachable :
    ∀ᶠ n in atTop, ∀ (q : ℕ) (active : ℕ → State → Prop)
      (pq : Point × Point) (hpq : pq ∈ g2Checks n) (hne : pq.1 ≠ pq.2)
      (E_bound : ℕ → ℝ) (C_E : ℝ),
      (∀ r s bits, active (r + 1) (transition (sc₀ n) r s bits) → active r s) →
      (∀ r < q, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
        ∀ w : (sc₀ n).grid, sampling (sc₀ n) r s w.val ≤ 1 / 2) →
      (∀ takeSet openSet : Finset Point,
        takeSet ⊆ RawNibbleTarget.grid n → openSet ⊆ RawNibbleTarget.grid n →
        takeSet.card ≤ 2 * yovOrder → openSet.card ≤ 2 * yovOrder →
        ∀ r < q, ∀ s, Reachable (sc₀ n) r 0 initial s → active r s →
          roundOverlapCost (sc₀ n) r s takeSet openSet ≤ E_bound r) →
      (∑ r ∈ Finset.range q, E_bound r) ≤ C_E →
      expectationFrom (sc₀ n) (fun out =>
          if active q out ∧ (n : ℝ) ^ (eta0 / 2) < ((rawOverlap (sc₀ n) out pq.1 pq.2).card : ℝ)
          then (1 : ℝ) else 0) q 0 initial ≤
        Real.exp C_E * (n : ℝ) ^ (-20 : ℝ) := by
  obtain ⟨c_short, hc_pos, _, hShort⟩ := eventually_certifiedSchedule_shortSurvival_lower
  have hstep_le := eventually_yovStepBound_le (2 * yovOrder) (R := c_short⁻¹ * B0)
    (mul_nonneg (inv_pos.mpr hc_pos).le B0_nonneg)
  filter_upwards [eventually_ge_atTop (1 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    hShort, hstep_le] with n hn1 hsetup hshort_low hstep_bound
  intro q active pq hpq hne E_bound C_E hactive_mono hcap hoverlap hE_sum
  obtain ⟨_, _, hinc, hshort_nn⟩ := hsetup
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hside_eq : (sc₀ n).side = n := certifiedSchedule_side_eq' cutoff0 eta0 n
  have hside_pos : 0 < (sc₀ n).side := by rw [hside_eq]; omega
  have hshort_pos : ∀ r < q, ∀ v, 0 < (sc₀ n).shortSurvival r v :=
    fun r _ v => lt_of_lt_of_le hc_pos (hshort_low r v)
  have hshortCap : ∀ r < q, ∀ u : Point, (c_short⁻¹)⁻¹ ≤ (sc₀ n).shortSurvival r u := by
    intro r _ u
    rw [inv_inv]
    exact hshort_low r u
  have hx1_mem : pq.1 ∈ RawNibbleTarget.grid n := (Finset.mem_product.mp hpq).1
  have hx2_mem : pq.2 ∈ RawNibbleTarget.grid n := (Finset.mem_product.mp hpq).2
  have hx1_in : inGrid n pq.1 := (RawNibbleTarget.mem_grid_iff n pq.1).mp hx1_mem
  have hx2_in : inGrid n pq.2 := (RawNibbleTarget.mem_grid_iff n pq.2).mp hx2_mem
  let S_tr := yTriples n pq.1 pq.2
  let thresh : ℝ := (n : ℝ) ^ (eta0 / 2)
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos hn_pos _
  have hpoint : ∀ out : State, Reachable (sc₀ n) q 0 initial out →
      (if active q out ∧ thresh < ((rawOverlap (sc₀ n) out pq.1 pq.2).card : ℝ)
       then (1 : ℝ) else 0) ≤
      (∑ f : Fin yovOrder → S_tr,
        if active q out ∧ witnessUnion (fun i => (f i).1) ⊆ out.raw then (1 : ℝ) else 0) /
        thresh ^ yovOrder := by
    intro out hreach
    have hsum_nn : 0 ≤ ∑ f : Fin yovOrder → S_tr,
        if active q out ∧ witnessUnion (fun i => (f i).1) ⊆ out.raw then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun f _ => by split_ifs <;> norm_num
    by_cases hcond : active q out ∧ thresh < ((rawOverlap (sc₀ n) out pq.1 pq.2).card : ℝ)
    · rw [ite_eq_left hcond]
      have hdom := rawOverlap_card_le_yTriples_sum hreach (x1 := pq.1) (x2 := pq.2)
      have hpow_le : thresh ^ yovOrder ≤
          (∑ p ∈ S_tr, if p.2.1 ∈ out.raw ∧ p.2.2 ∈ out.raw then (1 : ℝ) else 0) ^ yovOrder :=
        pow_le_pow_left₀ hthresh_pos.le (hcond.2.le.trans hdom) yovOrder
      have hpow_eq :
          (∑ p ∈ S_tr, if p.2.1 ∈ out.raw ∧ p.2.2 ∈ out.raw then (1 : ℝ) else 0) ^ yovOrder =
            ∑ f : Fin yovOrder → S_tr,
              if active q out ∧ witnessUnion (fun i => (f i).1) ⊆ out.raw then (1 : ℝ) else 0 := by
        rw [← Finset.sum_coe_sort S_tr
          (fun p => if p.2.1 ∈ out.raw ∧ p.2.2 ∈ out.raw then (1 : ℝ) else 0),
          Fintype.sum_pow]
        refine Finset.sum_congr rfl fun f _ => ?_
        have hprod_eq :
            (∏ i : Fin yovOrder,
              if (f i).1.2.1 ∈ out.raw ∧ (f i).1.2.2 ∈ out.raw then (1 : ℝ) else 0) =
            if active q out ∧ witnessUnion (fun i => (f i).1) ⊆ out.raw then (1 : ℝ) else 0 := by
          have hall : (∀ i : Fin yovOrder, (f i).1.2.1 ∈ out.raw ∧ (f i).1.2.2 ∈ out.raw) ↔
              (active q out ∧ witnessUnion (fun i => (f i).1) ⊆ out.raw) := by
            simp only [hcond.1, true_and, witnessUnion, Finset.biUnion_subset_iff_forall_subset,
              Finset.mem_univ, forall_true_left, Finset.insert_subset_iff,
              Finset.singleton_subset_iff]
          by_cases hAll : ∀ i : Fin yovOrder, (f i).1.2.1 ∈ out.raw ∧ (f i).1.2.2 ∈ out.raw
          · have hrhs : active q out ∧ witnessUnion (fun i => (f i).1) ⊆ out.raw := hall.mp hAll
            rw [ite_eq_left hrhs]
            exact Finset.prod_eq_one fun i _ => ite_eq_left (hAll i)
          · have hrhs : ¬ (active q out ∧ witnessUnion (fun i => (f i).1) ⊆ out.raw) :=
              fun h => hAll (hall.mpr h)
            rw [ite_eq_right hrhs]
            have hex : ∃ i₀ : Fin yovOrder, ¬ ((f i₀).1.2.1 ∈ out.raw ∧ (f i₀).1.2.2 ∈ out.raw) := by
              simpa [not_forall] using hAll
            obtain ⟨i₀, hi₀⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
        exact hprod_eq
      rw [← hpow_eq, one_le_div (pow_pos hthresh_pos yovOrder)]
      exact hpow_le
    · rw [ite_eq_right hcond]
      exact div_nonneg hsum_nn (pow_nonneg hthresh_pos.le _)
  have hexp_le := expectationFrom_le_of_reachable (sc₀ n) _ _ q 0 initial
    (fun r _ _ => hinc r) (fun r _ _ v => hshort_nn r v) (fun _ => zero_le_one) hpoint
  have hdiv_eq :
      expectationFrom (sc₀ n) (fun out =>
          (∑ f : Fin yovOrder → S_tr,
            if active q out ∧ witnessUnion (fun i => (f i).1) ⊆ out.raw then (1 : ℝ) else 0) /
          thresh ^ yovOrder) q 0 initial =
        (∑ f : Fin yovOrder → S_tr, expectationFrom (sc₀ n) (fun out =>
            if active q out ∧ witnessUnion (fun i => (f i).1) ⊆ out.raw then (1 : ℝ) else 0)
            q 0 initial) / thresh ^ yovOrder := by
    simp_rw [div_eq_mul_inv, mul_comm _ ((thresh ^ yovOrder)⁻¹)]
    rw [expectationFrom_const_mul, expectationFrom_sum]
  rw [hdiv_eq] at hexp_le
  let p_rate : ℝ := c_short⁻¹ * (∑ r ∈ Finset.range q, (sc₀ n).increment r) / ((sc₀ n).side : ℝ)
  have hdom_each : ∀ f : Fin yovOrder → S_tr,
      expectationFrom (sc₀ n) (fun out =>
          if active q out ∧ witnessUnion (fun i => (f i).1) ⊆ out.raw then (1 : ℝ) else 0)
          q 0 initial ≤
        p_rate ^ (witnessUnion (fun i => (f i).1)).card * Real.exp C_E := by
    intro f
    let T := witnessUnion (fun i => (f i).1)
    have hT_grid : T ⊆ RawNibbleTarget.grid n := witnessUnion_subset_grid f
    have hT_card : T.card ≤ 2 * yovOrder := witnessUnion_card_le _
    have hdom := dominance_raw_set_le_reachable (sc₀ n) q T ∅ active c_short⁻¹ E_bound
      (Finset.disjoint_empty_right T) (inv_pos.mpr hc_pos) hside_pos
      (fun r _ => hinc r) hshort_pos (fun r hr u _ => hshortCap r hr u)
      hactive_mono hcap (fun roundOf _ r hr s hreach hact => by
        refine hoverlap (takeAt T roundOf r) (openAt T ∅ roundOf (r + 1))
          (Finset.Subset.trans (Finset.filter_subset _ _) hT_grid) ?_
          ((Finset.card_filter_le _ _).trans hT_card) ?_ r hr s hreach hact
        · intro w hw
          simp only [openAt, takeAfter, Finset.mem_union, Finset.notMem_empty, or_false,
            Finset.mem_filter] at hw
          exact hT_grid hw.1
        · calc
            (openAt T ∅ roundOf (r + 1)).card
              ≤ T.card := by
                  have hsub : openAt T ∅ roundOf (r + 1) ⊆ T := by
                    intro w hw
                    simp only [openAt, takeAfter, Finset.mem_union, Finset.notMem_empty, or_false,
                      Finset.mem_filter] at hw
                    exact hw.1
                  exact Finset.card_le_card hsub
            _ ≤ 2 * yovOrder := hT_card)
    have hE : Real.exp (∑ j ∈ Finset.range q, E_bound j) ≤ Real.exp C_E :=
      Real.exp_le_exp.mpr hE_sum
    have hsimp :
        (fun out : State =>
          if active q out ∧ T ⊆ out.raw ∧ ∀ x ∈ (∅ : Finset Point),
              OpenFlipWitness.IsOpen (out.raw : Set Point) x
          then ∏ x ∈ (∅ : Finset Point), (out.longSurvival x)⁻¹ else 0) =
        (fun out : State => if active q out ∧ T ⊆ out.raw then (1 : ℝ) else 0) := by
      funext out
      simp
    rw [hsimp] at hdom
    have hpow_nn : 0 ≤ (c_short⁻¹ * (∑ r ∈ Finset.range q, (sc₀ n).increment r) /
        ((sc₀ n).side : ℝ)) ^ T.card :=
      pow_nonneg (div_nonneg (mul_nonneg (inv_pos.mpr hc_pos).le
        (Finset.sum_nonneg fun r _ => hinc r)) (Nat.cast_nonneg _)) _
    exact hdom.trans (mul_le_mul_of_nonneg_left hE hpow_nn)
  have hp_nn : 0 ≤ p_rate := by
    dsimp [p_rate]
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.range q, (sc₀ n).increment r :=
      Finset.sum_nonneg fun r _ => hinc r
    positivity
  have hp_le : p_rate ≤ (c_short⁻¹ * B0) / (n : ℝ) := by
    dsimp [p_rate]
    rw [show ((sc₀ n).side : ℝ) = (n : ℝ) by exact_mod_cast hside_eq]
    have hpref : (∑ r ∈ Finset.range q, (sc₀ n).increment r) ≤ B0 :=
      certifiedSchedule_prefix_increment_le_B0 n q hn1
    have hmul : c_short⁻¹ * (∑ r ∈ Finset.range q, (sc₀ n).increment r) ≤ c_short⁻¹ * B0 :=
      mul_le_mul_of_nonneg_left hpref (inv_pos.mpr hc_pos).le
    exact div_le_div_of_nonneg_right hmul hn_pos.le
  have hmom := yov_moment_sum_le n yovOrder (2 * yovOrder) pq.1 pq.2 hn1 hx1_in hx2_in hne
    ∅ (Finset.empty_subset _) (by simp) hp_nn hp_le
    (mul_nonneg (inv_pos.mpr hc_pos).le B0_nonneg)
  simp only [Finset.empty_union, Finset.card_empty, pow_zero, one_mul] at hmom
  have hsum_mom :
      (∑ f : Fin yovOrder → S_tr, expectationFrom (sc₀ n) (fun out =>
          if active q out ∧ witnessUnion (fun i => (f i).1) ⊆ out.raw then (1 : ℝ) else 0)
          q 0 initial) ≤
        Real.exp C_E * (yovStepBound n (2 * yovOrder) (c_short⁻¹ * B0)) ^ yovOrder := by
    calc
      _ ≤ ∑ f : Fin yovOrder → S_tr,
            p_rate ^ (witnessUnion (fun i => (f i).1)).card * Real.exp C_E :=
          Finset.sum_le_sum fun f _ => hdom_each f
      _ = Real.exp C_E * ∑ f : Fin yovOrder → S_tr,
            p_rate ^ (witnessUnion (fun i => (f i).1)).card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => mul_comm _ _
      _ ≤ Real.exp C_E * (yovStepBound n (2 * yovOrder) (c_short⁻¹ * B0)) ^ yovOrder :=
          mul_le_mul_of_nonneg_left hmom (Real.exp_nonneg _)
  have hpow_step :
      (yovStepBound n (2 * yovOrder) (c_short⁻¹ * B0)) ^ yovOrder ≤
        ((n : ℝ) ^ (eta0 / 4)) ^ yovOrder :=
    pow_le_pow_left₀ (yovStepBound_nonneg n (2 * yovOrder) (c_short⁻¹ * B0) hn1
      (mul_nonneg (inv_pos.mpr hc_pos).le B0_nonneg)) hstep_bound _
  have hratio_pow : ((n : ℝ) ^ (eta0 / 4)) ^ yovOrder / thresh ^ yovOrder ≤ (n : ℝ) ^ (-20 : ℝ) := by
    rw [← div_pow]
    have hbase : (n : ℝ) ^ (eta0 / 4) / thresh = (n : ℝ) ^ (-(eta0 / 4)) := by
      dsimp [thresh]
      rw [← Real.rpow_sub hn_pos]
      congr 1
      ring
    rw [hbase, ← Real.rpow_natCast ((n : ℝ) ^ (-(eta0 / 4))) yovOrder,
      ← Real.rpow_mul hn_pos.le]
    have hexp_le : -(eta0 / 4) * (yovOrder : ℝ) ≤ (-20 : ℝ) := by
      linarith [yovOrder_mul_slack_ge]
    exact Real.rpow_le_rpow_of_exponent_le hnR hexp_le
  refine hexp_le.trans ?_
  calc
    (∑ f : Fin yovOrder → S_tr, expectationFrom (sc₀ n) (fun out =>
        if active q out ∧ witnessUnion (fun i => (f i).1) ⊆ out.raw then (1 : ℝ) else 0)
        q 0 initial) / thresh ^ yovOrder
      ≤ (Real.exp C_E * (yovStepBound n (2 * yovOrder) (c_short⁻¹ * B0)) ^ yovOrder) /
          thresh ^ yovOrder :=
        div_le_div_of_nonneg_right hsum_mom (pow_nonneg hthresh_pos.le _)
    _ ≤ Real.exp C_E * (((n : ℝ) ^ (eta0 / 4)) ^ yovOrder / thresh ^ yovOrder) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hpow_step (pow_nonneg hthresh_pos.le _))
          (Real.exp_nonneg _)
    _ ≤ Real.exp C_E * (n : ℝ) ^ (-20 : ℝ) :=
        mul_le_mul_of_nonneg_left hratio_pow (Real.exp_nonneg _)

end YovClosure

end NibbleYovG2LineClosure
