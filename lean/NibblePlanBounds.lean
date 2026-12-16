import NibblePlanSubdivision
import NibblePhiBounds

/-! Concrete schedule instantiation from `NibblePlanSubdivision` and `NibbleClockWeights`,
discharging the parameter bounds (`hSetup`, `Δρ ≤ n^{-η/5}`, `R ≤ O(n^{η/5})`,
clock budget `Λ_t ≤ ∑ Δ_s`, and `C_0⁻¹ ≤ shortSurvival`). -/

open GridLineSupports RawNibbleProcess NibbleClockWeights NibblePlanSubdivision NibblePhiBounds
open Filter
open scoped BigOperators Topology

namespace NibblePlanBounds

noncomputable def subdividedStages (stages : List Stage) (η : ℝ) (n : ℕ) : List Stage :=
  rounds ((n : ℝ) ^ (η / 5)) stages

noncomputable def subdividedPlan (stages : List Stage) (cutoff : ℕ) (η : ℝ) (n : ℕ) : Plan :=
  makePlan n cutoff (subdividedStages stages η n)

noncomputable def subdividedSchedule (stages : List Stage) (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    Schedule :=
  schedule (subdividedPlan stages cutoff η n)

theorem subdividedSchedule_side (stages : List Stage) (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    (subdividedSchedule stages cutoff η n).side = n :=
  rfl

theorem subdividedSchedule_grid (stages : List Stage) (cutoff : ℕ) (η : ℝ) (n : ℕ) :
    (subdividedSchedule stages cutoff η n).grid = RawNibbleTarget.grid n :=
  rfl

theorem subdividedSchedule_increment_nonneg (stages : List Stage) (cutoff : ℕ) (η : ℝ)
    (hstage : ∀ s ∈ stages, 0 ≤ s.density) (n t : ℕ) :
    0 ≤ (subdividedSchedule stages cutoff η n).increment t :=
  makePlan_increment_nonneg n cutoff (subdividedStages stages η n)
    (all_round_densities_nonneg _ stages hstage) t

theorem subdividedSchedule_shortSurvival_pos (stages : List Stage) (cutoff : ℕ) (η : ℝ)
    (n t : ℕ) (v : Point) :
    0 < (subdividedSchedule stages cutoff η n).shortSurvival t v :=
  shortWeight_pos _ t v

theorem subdividedSchedule_shortSurvival_nonneg (stages : List Stage) (cutoff : ℕ) (η : ℝ)
    (n t : ℕ) (v : Point) :
    0 ≤ (subdividedSchedule stages cutoff η n).shortSurvival t v :=
  (subdividedSchedule_shortSurvival_pos stages cutoff η n t v).le

theorem subdividedSchedule_shortSurvival_le_one (stages : List Stage) (cutoff : ℕ) (η : ℝ)
    (n t : ℕ) (v : Point) :
    (subdividedSchedule stages cutoff η n).shortSurvival t v ≤ 1 :=
  shortWeight_le_one _ t v

/-- The upper increment bound follows directly from rounding the number of pieces up. -/
theorem subdividedSchedule_increment_le (stages : List Stage) (cutoff : ℕ)
    (η : ℝ) (n t : ℕ) (hn : 0 < n) :
    (subdividedSchedule stages cutoff η n).increment t ≤ (n : ℝ) ^ (-η / 5) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hscale_pos : 0 < (n : ℝ) ^ (η / 5) := Real.rpow_pos_of_pos hn_pos _
  change (makePlan n cutoff (subdividedStages stages η n)).increment t ≤ (n : ℝ) ^ (-η / 5)
  unfold makePlan
  dsimp only
  cases hget : (subdividedStages stages η n)[t]? with
  | none =>
    simp only [Option.getD_none]
    exact Real.rpow_nonneg hn_pos.le _
  | some r =>
    simp only [Option.getD_some]
    obtain ⟨s, _, hpieces, _, hdens⟩ := mem_rounds _ stages (List.mem_of_getElem? hget)
    rw [hdens]
    rw [show (-η / 5 : ℝ) = -(η / 5) by ring, Real.rpow_neg hn_pos.le, ← one_div]
    have hm : (0 : ℝ) < (pieces ((n : ℝ) ^ (η / 5)) s.density : ℝ) := by
      exact_mod_cast hpieces
    apply (div_le_div_iff₀ hm hscale_pos).mpr
    simpa only [one_mul, pieces] using Nat.le_ceil (s.density * (n : ℝ) ^ (η / 5))

theorem subdividedSchedule_round_count_le (stages : List Stage) {η : ℝ} (n : ℕ)
    (hstage : ∀ s ∈ stages, 0 ≤ s.density) :
    ((subdividedStages stages η n).length : ℝ) ≤
      (n : ℝ) ^ (η / 5) * (stages.map Stage.density).sum + stages.length :=
  (round_count_bounds ((n : ℝ) ^ (η / 5)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    stages hstage).2

theorem sum_prefix_le (rs : List Stage) (f : Stage → ℝ)
    (hzero : f ⟨∅, 0⟩ = 0) (hf : ∀ r ∈ rs, 0 ≤ f r) (t : ℕ) :
    (∑ j ∈ Finset.range t, f (rs[j]?.getD ⟨∅, 0⟩)) ≤ (rs.map f).sum := by
  induction t generalizing rs with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact hf r hr
  | succ t ih =>
    cases rs with
    | nil => simp [hzero]
    | cons r tail =>
      rw [Finset.sum_range_succ']
      simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ,
        List.map_cons, List.sum_cons]
      have htail := ih tail (fun x hx => hf x (List.mem_cons_of_mem r hx))
      linarith

theorem subdividedSchedule_clock_le (stages : List Stage) (cutoff : ℕ) {η : ℝ} (n t : ℕ)
    (hn : 1 ≤ n) (hstage : ∀ s ∈ stages, 0 ≤ s.density) :
    (∑ j ∈ Finset.range t, (subdividedSchedule stages cutoff η n).increment j) ≤
      (stages.map Stage.density).sum := by
  let rs := subdividedStages stages η n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hscale_pos : 0 < (n : ℝ) ^ (η / 5) := Real.rpow_pos_of_pos hn_pos _
  have hrs_nn : ∀ r ∈ rs, 0 ≤ r.density := all_round_densities_nonneg _ stages hstage
  have hle_rs : (∑ j ∈ Finset.range t, (subdividedSchedule stages cutoff η n).increment j) ≤
      (rs.map Stage.density).sum := sum_prefix_le rs Stage.density rfl hrs_nn t
  have href := refinement_preserves_sum ((n : ℝ) ^ (η / 5)) hscale_pos stages hstage (fun _ => (1 : ℝ))
  simp only [mul_one] at href
  exact hle_rs.trans_eq href

/-- For any prefix, the planned line load is at most the full original stage load. -/
theorem subdividedPlan_load_le (stages : List Stage) (cutoff : ℕ) (η : ℝ) (n t : ℕ)
    (v d : Point) (hn : 0 < n) (hstage : ∀ s ∈ stages, 0 ≤ s.density) :
    load (subdividedPlan stages cutoff η n) v d t ≤
      (stages.map (fun r => r.density *
        ((lineVertices (RawNibbleTarget.grid n ∩ r.rectangle) v d).card : ℝ) / n)).sum := by
  let weight (rect : Finset Point) : ℝ :=
    ((lineVertices (RawNibbleTarget.grid n ∩ rect) v d).card : ℝ) / n
  let rs := subdividedStages stages η n
  have hrs := all_round_densities_nonneg ((n : ℝ) ^ (η / 5)) stages hstage
  have hprefix := sum_prefix_le rs (fun r => r.density * weight r.rectangle) (zero_mul _)
    (fun r hr => mul_nonneg (hrs r hr) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) t
  have hscale : 0 < (n : ℝ) ^ (η / 5) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hfull := refinement_preserves_sum _ hscale stages hstage weight
  simpa only [load, subdividedPlan, makePlan, weight, mul_div_assoc] using hprefix.trans_eq hfull

theorem subdividedPlan_point_load_le (stages : List Stage) (cutoff : ℕ) (η : ℝ) (n t : ℕ)
    (v : Point) (hn : 0 < n) (hstage : ∀ s ∈ stages, 0 ≤ s.density) :
    let plan := subdividedPlan stages cutoff η n
    (∑ j ∈ Finset.range t, if v ∈ plan.rectangle j then plan.increment j else 0) ≤
      (stages.map (fun r => if v ∈ r.rectangle then r.density else 0)).sum := by
  let weight (rect : Finset Point) : ℝ := if v ∈ rect then 1 else 0
  let rs := subdividedStages stages η n
  have hrs := all_round_densities_nonneg ((n : ℝ) ^ (η / 5)) stages hstage
  have hprefix := sum_prefix_le rs (fun r => r.density * weight r.rectangle) (zero_mul _)
    (fun r hr => mul_nonneg (hrs r hr) (by unfold weight; split <;> norm_num)) t
  have hscale : 0 < (n : ℝ) ^ (η / 5) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hfull := refinement_preserves_sum _ hscale stages hstage weight
  have he (r : Stage) : r.density * weight r.rectangle = if v ∈ r.rectangle then r.density else 0 := by
    unfold weight
    split <;> simp
  calc
    _ = ∑ j ∈ Finset.range t, (rs[j]?.getD ⟨∅, 0⟩).density *
          weight (rs[j]?.getD ⟨∅, 0⟩).rectangle := by
      refine Finset.sum_congr rfl fun j _ => ?_
      let r := rs[j]?.getD ⟨∅, 0⟩
      change (if v ∈ r.rectangle then r.density else 0) = r.density * weight r.rectangle
      by_cases hh : v ∈ r.rectangle <;> simp [weight, hh]
    _ ≤ (stages.map (fun r => r.density * weight r.rectangle)).sum := hprefix.trans_eq hfull
    _ = _ := by simp only [he]

theorem subdividedSchedule_shortSurvival_lower (stages : List Stage) (cutoff : ℕ) {η : ℝ}
    (n t : ℕ) (v : Point) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hstage : ∀ s ∈ stages, 0 ≤ s.density)
    (hgap : ∀ d ∈ shortDirections cutoff, load (subdividedPlan stages cutoff η n) v d t ≤ 2 - 2 * c) :
    c ^ ((2 * cutoff + 1) ^ 2) ≤ (subdividedSchedule stages cutoff η n).shortSurvival t v := by
  have hcard : (shortDirections cutoff).card ≤ (2 * cutoff + 1) ^ 2 := shortDirections_card_le cutoff
  have hge := shortWeight_ge_pow_gap (subdividedPlan stages cutoff η n) t v hc
    (fun j _ => subdividedSchedule_increment_nonneg stages cutoff η hstage n j) hgap
  exact (pow_le_pow_of_le_one hc.le hc1 hcard).trans hge

/-- Immediately discharges `hSetup` in `NibbleAsymptoticAssembly.eventually_target_of_estimates`. -/
theorem subdividedSchedule_setup (stages : List Stage) (cutoff : ℕ) (η : ℝ)
    (hstage : ∀ s ∈ stages, 0 ≤ s.density) :
    ∀ᶠ n : ℕ in atTop,
      (subdividedSchedule stages cutoff η n).side = n ∧
      (subdividedSchedule stages cutoff η n).grid = RawNibbleTarget.grid n ∧
      (∀ t, 0 ≤ (subdividedSchedule stages cutoff η n).increment t) ∧
      (∀ t v, 0 ≤ (subdividedSchedule stages cutoff η n).shortSurvival t v) := by
  refine Eventually.of_forall fun n => ?_
  exact ⟨rfl, rfl,
    subdividedSchedule_increment_nonneg stages cutoff η hstage n,
    subdividedSchedule_shortSurvival_nonneg stages cutoff η n⟩

end NibblePlanBounds
