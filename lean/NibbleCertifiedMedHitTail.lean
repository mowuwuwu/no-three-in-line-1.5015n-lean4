import NibbleConcreteG3G4Closure

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights
open NibbleDirectionSupports NibbleMedInputs NibbleMedSupermartingale NibbleGammaEventOne
open NibbleCertifiedLineLoad NibbleConcreteG1G2G3G4Defs NibbleConcreteG3G4Closure
open NibbleConcreteInstantiation
open scoped BigOperators Classical

namespace NibbleCertifiedMedHitTail

attribute [local irreducible] certifiedPlan

theorem medium_window_card_le (A cutoff : ℕ) :
    (((shortDirections A).filter fun d => cutoff < directionSize d).card : ℝ) ≤ 4 * (A : ℝ) ^ 2 := by
  calc
    _ = ∑ _d ∈ (shortDirections A).filter (fun d => cutoff < directionSize d), (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ Finset.Ioc cutoff A, 4 * (a : ℝ) * 1 :=
      med_shell_sum_le A cutoff (fun _ => 1) (fun _ _ => zero_le_one)
    _ ≤ ∑ _a ∈ Finset.Ioc cutoff A, 4 * (A : ℝ) := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Ioc.mp ha).2) (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      have h : ((A - cutoff : ℕ) : ℝ) ≤ A := by exact_mod_cast Nat.sub_le A cutoff
      calc
        _ ≤ (A : ℝ) * (4 * (A : ℝ)) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring

/-- The exponent margin also accommodates the outer G3 coefficient on the
medium exposure, including its multiplication of the Chernoff excess. -/
theorem g4_exponent_coefficient_with_outer_medium_factor :
    let K : ℝ := 1 + eta0 / 100
    K * (249 / 250 + K * (eta0 / 25) + eta0 / 100 +
      (K ^ 3 - 1) * (249 / 250) * (eta0 / 4)) + eta0 / 50 + eta0 / 50 ≤
      249 / 250 + eta0 / 10 := by
  norm_num [eta0]

/-- A count of order `n^κ` cancels the `n^-κ` floor before taking the
stage-mass sum. The count can be the number of actually occupied directions. -/
theorem occupied_floor_sum_le {n κ C F : ℝ} (hn : 0 < n) (hC : 0 ≤ C)
    (q : ℕ) (count : ℕ → ℕ) (increment floor : ℕ → ℝ)
    (hi : ∀ r < q, 0 ≤ increment r) (hf : ∀ r < q, 0 ≤ floor r)
    (hc : ∀ r < q, (count r : ℝ) ≤ C * n ^ κ)
    (hFloor : ∀ r < q, floor r ≤ F * n ^ (-κ)) :
    (∑ r ∈ Finset.range q, (count r : ℝ) * (increment r * floor r)) ≤
      C * F * ∑ r ∈ Finset.range q, increment r := by
  have hscale : n ^ κ * n ^ (-κ) = 1 := by
    rw [← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hrq := Finset.mem_range.mp hr
  have h := mul_le_mul (hc r hrq) (hFloor r hrq) (hf r hrq)
    (mul_nonneg hC (Real.rpow_nonneg hn.le _))
  have he : (C * n ^ κ) * (F * n ^ (-κ)) = C * F := by
    calc
      _ = C * F * (n ^ κ * n ^ (-κ)) := by ring
      _ = _ := by rw [hscale, mul_one]
  rw [he] at h
  calc
    _ = ((count r : ℝ) * floor r) * increment r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (hi r hrq)

private theorem medium_hit_count_tail_aux (plan : Plan) (A cutoff q : ℕ) (v : Point)
    (active : ℕ → State → Prop) (k floor : ℕ → ℝ) (K threshold C : ℝ)
    (hload : (∑ d ∈ (shortDirections A).filter (fun d => cutoff < directionSize d), load plan v d q) ≤ C)
    (hK : 0 ≤ K) (hk : ∀ r, 0 ≤ k r) (hkK : ∀ r < q, k r ≤ K)
    (hf : ∀ r, 0 ≤ floor r)
    (hinc : ∀ r, 0 ≤ plan.increment r)
    (hActive : ∀ r s bits,
      active (r + 1) (transition (schedule plan) r s bits) → active r s)
    (hG3 : ∀ r < q, ∀ s, Reachable (schedule plan) r 0 initial s →
      active r s →
      ∀ d ∈ (shortDirections A).filter (fun d => cutoff < directionSize d),
        (lineVertices plan.grid v d ∩ s.raw).card ≤ 1 →
        hittingWeight (schedule plan) r s (lineVertices plan.grid v d) ≤
          k r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) / plan.side + floor r) :
    let D := (shortDirections A).filter (fun d => cutoff < directionSize d)
    expectationFrom (schedule plan) (fun s =>
      if active q s ∧ threshold ≤ ((D.filter fun d => (lineSupport plan.grid v d ∩ s.raw).Nonempty).card : ℝ)
      then 1 else 0) q 0 initial ≤
      Real.exp (-threshold + (Real.exp 1 - 1) *
        (K * C +
          (D.card : ℝ) * ∑ r ∈ Finset.range q, plan.increment r * floor r)) := by
  intro D
  have hfirst := g3_first_hit_history plan q v D active k floor hinc hG3
  have hdisj : (↑D : Set Point).PairwiseDisjoint (lineSupport plan.grid v) := by
    intro d hd e he hde
    exact lineSupport_pairwiseDisjoint A plan.grid v
      (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp he).1 hde
  have hshort (r : ℕ) (w : Point) : 0 ≤ (schedule plan).shortSurvival r w :=
    (shortWeight_pos plan r w).le
  have htail := stopped_hitSum_tail_le (schedule plan) q active D (lineSupport plan.grid v)
    (fun _ => 1) (g3HitCap plan v k floor) threshold hinc
    hshort (fun _ _ => zero_le_one)
    (fun r d _ => g3HitCap_nonneg plan v k floor r d (hinc r) (hk r) (hf r)) hdisj hActive hfirst
  simp only [one_mul, hitInd, Finset.sum_boole] at htail
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  apply add_le_add_right
  simp_rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (Real.one_le_exp (by norm_num)))
  calc
    _ = ∑ d ∈ D, ∑ r ∈ Finset.range q, g3HitCap plan v k floor r d := Finset.sum_comm
    _ ≤ ∑ d ∈ D, (K * load plan v d q + ∑ r ∈ Finset.range q, plan.increment r * floor r) :=
      Finset.sum_le_sum fun d _ => g3HitCap_sum_le plan q v d k floor K (fun r _ => hinc r) hkK
    _ = K * (∑ d ∈ D, load plan v d q) +
        (D.card : ℝ) * ∑ r ∈ Finset.range q, plan.increment r * floor r := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hload hK) _

/-- On the actual medium window, the first-hit count uses the sum of
line loads and the cumulative floor. Short directions can be added by
their fixed deterministic count. -/
theorem medium_hit_count_tail_le (n q : ℕ) (hn : 1 ≤ n) (v : Point)
    (active : ℕ → State → Prop) (k floor : ℕ → ℝ) (K threshold : ℝ)
    (hK : 0 ≤ K) (hk : ∀ r, 0 ≤ k r) (hkK : ∀ r < q, k r ≤ K)
    (hf : ∀ r, 0 ≤ floor r)
    (hinc : ∀ r, 0 ≤ (certifiedPlan cutoff0 eta0 n).increment r)
    (hActive : ∀ r s bits,
      active (r + 1) (transition (schedule (certifiedPlan cutoff0 eta0 n)) r s bits) → active r s)
    (hG3 : ∀ r < q, ∀ s, Reachable (schedule (certifiedPlan cutoff0 eta0 n)) r 0 initial s →
      active r s →
      let plan := certifiedPlan cutoff0 eta0 n
      ∀ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        (lineVertices plan.grid v d ∩ s.raw).card ≤ 1 →
        hittingWeight (schedule plan) r s (lineVertices plan.grid v d) ≤
          k r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) / plan.side + floor r) :
    let plan := certifiedPlan cutoff0 eta0 n
    let D := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
    expectationFrom (schedule plan) (fun s =>
      if active q s ∧ threshold ≤ ((D.filter fun d => (lineSupport plan.grid v d ∩ s.raw).Nonempty).card : ℝ)
      then 1 else 0) q 0 initial ≤
      Real.exp (-threshold + (Real.exp 1 - 1) *
        (K * (8 * densityBound0 * (aStar0 n : ℝ)) +
          (D.card : ℝ) * ∑ r ∈ Finset.range q, plan.increment r * floor r)) := by
  exact medium_hit_count_tail_aux (certifiedPlan cutoff0 eta0 n) (aStar0 n) cutoff0 q v
    active k floor K threshold (8 * densityBound0 * (aStar0 n : ℝ)) (med_load_sum_le hn q v)
    hK hk hkK hf hinc hActive hG3

end NibbleCertifiedMedHitTail
