import NibbleMedInputs
import NibbleLogCompensatorBound

/-! The compensator's medium-line load is dominated by the load remaining
after the first hit on each off-center line trace. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights
open NibbleDirectionSupports NibbleMedSupermartingale NibbleMedInputs
open NibbleLogCompensatorBound NibbleReachableExpectation SubPoissonMomentClosures NibbleGammaEventOne
open scoped BigOperators Classical

namespace NibbleMedFirstHitLoad

/-- Line load at rounds after round `i` and before horizon `q`. -/
noncomputable def futureLoad (plan : Plan) (q i : ℕ) (v d : Point) : ℝ :=
  ∑ j ∈ Finset.range q, if i < j then lineLoadStep plan j v d else 0

theorem futureLoad_nonneg (plan : Plan) (q i : ℕ) (v d : Point)
    (hinc : ∀ j, 0 ≤ plan.increment j) : 0 ≤ futureLoad plan q i v d := by
  exact Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact lineLoadStep_nonneg plan j v d (hinc j)
    · rfl

theorem futureLoad_le_load (plan : Plan) (q i : ℕ) (v d : Point)
    (hinc : ∀ j, 0 ≤ plan.increment j) : futureLoad plan q i v d ≤ load plan v d q := by
  rw [← lineLoadStep_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · rfl
  · exact lineLoadStep_nonneg plan j v d (hinc j)

theorem lineLoadStep_mul_futureLoad_sum_le (plan : Plan) (q : ℕ) (v d : Point) :
    (∑ i ∈ Finset.range q, lineLoadStep plan i v d * futureLoad plan q i v d) ≤
      (1 / 2 : ℝ) * load plan v d q ^ 2 := by
  rw [← lineLoadStep_sum]
  simp_rw [futureLoad, Finset.mul_sum, mul_ite, mul_zero]
  exact sum_lt_mul_le_half_sq q (fun i => lineLoadStep plan i v d)

/-- The small exponential increment is at most `(1 + δ) x` on `[0, δ]`. -/
theorem exp_sub_one_le_scaled {x δ : ℝ} (hx : 0 ≤ x) (hxδ : x ≤ δ) (hδ : δ ≤ 1) :
    Real.exp x - 1 ≤ (1 + δ) * x := by
  have hsq := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx]; exact hxδ.trans hδ)
  have hrem := (le_abs_self (Real.exp x - 1 - x)).trans hsq
  have hmul := mul_le_mul_of_nonneg_left hxδ hx
  nlinarith only [hrem, hmul]

/-- One direction's first-hit tail exponent is controlled by the quadratic
load budget and a term linear in the floor. -/
theorem g3HitCap_exp_futureLoad_sum_le (plan : Plan) (q : ℕ) (v d : Point)
    (k floor : ℕ → ℝ) (θ δ K : ℝ)
    (hinc : ∀ r, 0 ≤ plan.increment r) (hθ : 0 ≤ θ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hK : 0 ≤ K) (hk : ∀ r < q, 0 ≤ k r ∧ k r ≤ K) (hf : ∀ r < q, 0 ≤ floor r)
    (hscale : θ * load plan v d q ≤ δ) :
    (∑ r ∈ Finset.range q, (Real.exp (θ * futureLoad plan q r v d) - 1) *
        g3HitCap plan v k floor r d) ≤
      ((1 + δ) * θ) * (K * (1 / 2 : ℝ) * load plan v d q ^ 2 +
        load plan v d q * ∑ r ∈ Finset.range q, plan.increment r * floor r) := by
  let μ := load plan v d q
  let c := (1 + δ) * θ
  have hc : 0 ≤ c := mul_nonneg (by linarith) hθ
  have hquad :
      (∑ r ∈ Finset.range q, futureLoad plan q r v d * g3HitCap plan v k floor r d) ≤
      K * (1 / 2 : ℝ) * μ ^ 2 + μ * ∑ r ∈ Finset.range q, plan.increment r * floor r := by
    calc
      _ ≤ ∑ r ∈ Finset.range q,
          (K * (lineLoadStep plan r v d * futureLoad plan q r v d) +
            μ * (plan.increment r * floor r)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrq := Finset.mem_range.mp hr
        have hw := futureLoad_nonneg plan q r v d hinc
        have hl := lineLoadStep_nonneg plan r v d (hinc r)
        have hm := mul_le_mul_of_nonneg_right (hk r hrq).2 (mul_nonneg hl hw)
        have hb := mul_le_mul_of_nonneg_right (futureLoad_le_load plan q r v d hinc)
          (mul_nonneg (hinc r) (hf r hrq))
        unfold g3HitCap
        dsimp only [μ]
        linarith only [hm, hb]
      _ = K * (∑ r ∈ Finset.range q, lineLoadStep plan r v d * futureLoad plan q r v d) +
          μ * ∑ r ∈ Finset.range q, plan.increment r * floor r := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
        rw [mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (lineLoadStep_mul_futureLoad_sum_le plan q v d) hK) le_rfl
  calc
    _ ≤ ∑ r ∈ Finset.range q, c * (futureLoad plan q r v d * g3HitCap plan v k floor r d) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hrq := Finset.mem_range.mp hr
      have hcap := g3HitCap_nonneg plan v k floor r d (hinc r) (hk r hrq).1 (hf r hrq)
      have hθw := mul_nonneg hθ (futureLoad_nonneg plan q r v d hinc)
      have hbound := (mul_le_mul_of_nonneg_left (futureLoad_le_load plan q r v d hinc) hθ).trans hscale
      have h := mul_le_mul_of_nonneg_right (exp_sub_one_le_scaled hθw hbound hδ1) hcap
      dsimp [c]
      linarith only [h]
    _ = c * ∑ r ∈ Finset.range q, futureLoad plan q r v d * g3HitCap plan v k floor r d := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hquad hc

/-- Sum the medium-direction exponent budget before the discrete Radon step. -/
theorem g3HitCap_exp_sum_le (plan : Plan) (q : ℕ) (v : Point) (D : Finset Point)
    (k floor : ℕ → ℝ) (θ δ K : ℝ)
    (hinc : ∀ r, 0 ≤ plan.increment r) (hθ : 0 ≤ θ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hK : 0 ≤ K) (hk : ∀ r < q, 0 ≤ k r ∧ k r ≤ K) (hf : ∀ r < q, 0 ≤ floor r)
    (hscale : ∀ d ∈ D, θ * load plan v d q ≤ δ) :
    (∑ r ∈ Finset.range q, ∑ d ∈ D, (Real.exp (θ * futureLoad plan q r v d) - 1) *
        g3HitCap plan v k floor r d) ≤
      ((1 + δ) * θ) * (K * (1 / 2 : ℝ) * (∑ d ∈ D, load plan v d q ^ 2) +
        (∑ d ∈ D, load plan v d q) * ∑ r ∈ Finset.range q, plan.increment r * floor r) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ d ∈ D, ((1 + δ) * θ) * (K * (1 / 2 : ℝ) * load plan v d q ^ 2 +
        load plan v d q * ∑ r ∈ Finset.range q, plan.increment r * floor r) :=
      Finset.sum_le_sum fun d hd => g3HitCap_exp_futureLoad_sum_le plan q v d k floor θ δ K
        hinc hθ hδ0 hδ1 hK hk hf (hscale d hd)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]

/-- Recover the raw points through round `r` from final arrival times. -/
def rawBy (s : State) (r : ℕ) : Finset Point := s.raw.filter fun x => s.arrival x ≤ r

theorem run_rawBy (sc : Schedule) (bits : ℕ → Point → Bool) {r q : ℕ} (hrq : r ≤ q) :
    rawBy (run sc bits q) r = (run sc bits r).raw := by
  ext x
  simpa only [rawBy, Finset.mem_filter] using (run_raw_iff_final_arrival sc bits hrq x).symm

/-- The cumulative load charged to a medium line while it has exactly one
off-center raw point. The terminal state stores each raw arrival time. -/
noncomputable def singleHitLoad (plan : Plan) (q : ℕ) (v d : Point) (out : State) : ℝ :=
  ∑ j ∈ Finset.range q, if (lineSupport plan.grid v d ∩ rawBy out j).card = 1
    then lineLoadStep plan j v d else 0

theorem singleHitLoad_le_hitTimeWeight (plan : Plan) (q : ℕ) (v d : Point) (out : State)
    (harrival : ∀ x ∈ out.raw, 1 ≤ out.arrival x) (hinc : ∀ j, 0 ≤ plan.increment j) :
    singleHitLoad plan q v d out ≤
      hitTimeWeight (lineSupport plan.grid v d) (fun i => futureLoad plan q i v d) out := by
  let L := lineSupport plan.grid v d
  have hsubset (j : ℕ) : L ∩ rawBy out j ⊆ L ∩ out.raw := fun x hx =>
    let hm := Finset.mem_inter.mp hx
    Finset.mem_inter.mpr ⟨hm.1, (Finset.mem_filter.mp hm.2).1⟩
  change (∑ j ∈ Finset.range q, if (L ∩ rawBy out j).card = 1
    then lineLoadStep plan j v d else 0) ≤
    hitTimeWeight L (fun i => futureLoad plan q i v d) out
  by_cases hhit : (L ∩ out.raw).Nonempty
  · unfold hitTimeWeight
    rw [ite_eq_left hhit]
    unfold futureLoad
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hone : (L ∩ rawBy out j).card = 1
    · have hne : (L ∩ rawBy out j).Nonempty := Finset.card_pos.mp (by rw [hone]; decide)
      obtain ⟨x, hx⟩ := hne
      have hx' := hsubset j hx
      have hmem := Finset.mem_filter.mp (Finset.mem_inter.mp hx).2
      have hmin_le : (L ∩ out.raw).inf' hhit out.arrival ≤ j :=
        (Finset.inf'_le out.arrival hx').trans hmem.2
      have hmin_pos : 1 ≤ (L ∩ out.raw).inf' hhit out.arrival :=
        Finset.le_inf' hhit _ fun y hy => harrival y (Finset.mem_inter.mp hy).2
      have hbefore : firstHitRound L out < j := by
        unfold firstHitRound
        rw [dite_eq_left hhit]
        omega
      rw [ite_eq_left hone, ite_eq_left hbefore]
    · rw [ite_eq_right hone]
      split_ifs
      · exact lineLoadStep_nonneg plan j v d (hinc j)
      · rfl
  · rw [hitTimeWeight, ite_eq_right hhit]
    have hzero (j : ℕ) : ¬ (L ∩ rawBy out j).card = 1 := by
      intro hone
      have hj : (L ∩ rawBy out j).Nonempty := Finset.card_pos.mp (by rw [hone]; decide)
      exact hhit (hj.mono (hsubset j))
    simp [hzero]

/-- The exact compensator load for medium directions satisfies the stopped
first-hit tail bound, conditional on the preceding harmonic line estimates. -/
theorem sMed_load_tail_le_of_G3 (plan : Plan) (q aStar : ℕ) (v : Point)
    (active : ℕ → State → Prop) (k floor : ℕ → ℝ) (θ threshold : ℝ)
    (hinc : ∀ r, 0 ≤ plan.increment r) (hθ : 0 ≤ θ)
    (hk : ∀ r, 0 ≤ k r) (hf : ∀ r, 0 ≤ floor r)
    (hactive : ∀ r s bits, active (r + 1) (transition (schedule plan) r s bits) → active r s)
    (hG3 : ∀ r < q, ∀ s, Reachable (schedule plan) r 0 initial s → active r s →
      ∀ d ∈ (shortDirections aStar).filter (fun d => plan.cutoff < directionSize d),
        (lineVertices plan.grid v d ∩ s.raw).card ≤ 1 →
        hittingWeight (schedule plan) r s (lineVertices plan.grid v d) ≤
          k r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) / plan.side + floor r) :
    let D := (shortDirections aStar).filter (fun d => plan.cutoff < directionSize d)
    expectationFrom (schedule plan) (fun out =>
      if active q out ∧ threshold ≤ ∑ d ∈ D, singleHitLoad plan q v d out
      then (1 : ℝ) else 0) q 0 initial ≤
    Real.exp (-(θ * threshold) + ∑ r ∈ Finset.range q, ∑ d ∈ D,
      (Real.exp (θ * futureLoad plan q r v d) - 1) * g3HitCap plan v k floor r d) := by
  intro D
  refine le_trans ?_ (sMed_tail_le (schedule plan) q active D (lineSupport plan.grid v)
    (fun r d => futureLoad plan q r v d) (g3HitCap plan v k floor) θ threshold hinc
    (fun r w => (shortWeight_pos plan r w).le) hθ
    (fun r d _ => futureLoad_nonneg plan q r v d hinc)
    (fun r d _ => g3HitCap_nonneg plan v k floor r d (hinc r) (hk r) (hf r))
    ((lineSupport_pairwiseDisjoint aStar plan.grid v).subset (Finset.filter_subset _ _))
    hactive (g3_first_hit_history plan q v D active k floor hinc hG3))
  apply expectationFrom_le_of_reachable (schedule plan) _ _ q 0 initial
    (fun r _ _ => hinc r) (fun r _ _ w => (shortWeight_pos plan r w).le) (fun _ => zero_le_one)
  intro out hout
  have harrival (x : Point) (hx : x ∈ out.raw) : 1 ≤ out.arrival x :=
    (reachable_arrival_bounds (schedule plan) q 0 initial out hout
      (fun _ h => (Finset.notMem_empty _ h).elim) x hx).1
  by_cases hh : active q out ∧ threshold ≤ ∑ d ∈ D, singleHitLoad plan q v d out
  · rw [ite_eq_left hh, ite_eq_left ⟨hh.1, hh.2.trans (Finset.sum_le_sum fun d _ =>
      singleHitLoad_le_hitTimeWeight plan q v d out harrival hinc)⟩]
  · rw [ite_eq_right hh]
    split_ifs <;> norm_num

end NibbleMedFirstHitLoad
