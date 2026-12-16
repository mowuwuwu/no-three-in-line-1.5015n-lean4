import NibbleMedSupermartingale
import NibbleGammaEventOne

/-! Bounds for the actual conditional Bernoulli inputs of the medium-line
first-hit supermartingales. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights
open NibbleDirectionSupports NibbleMedSupermartingale NibbleGammaEventOne
open SubPoissonMomentClosures
open scoped BigOperators Classical

namespace NibbleMedInputs

/-- A first-hit probability is bounded by the total sampling mass of the
eligible points on the line, including when the sampling cap is attained. -/
theorem round_hit_probability_le (sc : Schedule) (r : ℕ) (s : State) (L : Finset Point)
    (hinc : 0 ≤ sc.increment r) (hshort : ∀ v, 0 ≤ sc.shortSurvival r v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v) :
    (∑ bits : sc.grid → Bool, roundLaw sc r s bits *
      (if (L ∩ drawn sc r s (liftBits sc.grid bits)).Nonempty then (1 : ℝ) else 0)) ≤
      sc.increment r * hittingWeight sc r s L := by
  calc
    _ ≤ ∑ bits : sc.grid → Bool, roundLaw sc r s bits *
        ∑ v ∈ eligible sc r s L,
        (if v ∈ drawn sc r s (liftBits sc.grid bits) then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro bits _
      apply mul_le_mul_of_nonneg_left _ (roundLaw_nonneg sc r s bits hinc hshort hlong)
      have hnn (v : Point) :
          0 ≤ (if v ∈ drawn sc r s (liftBits sc.grid bits) then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      split_ifs with h
      · obtain ⟨v, hv⟩ := h
        obtain ⟨hvL, hvD⟩ := Finset.mem_inter.mp hv
        have hvC := (Finset.mem_filter.mp hvD).1
        simpa only [eligible, ite_eq_left hvD] using
          (Finset.single_le_sum (f := fun v =>
            if v ∈ drawn sc r s (liftBits sc.grid bits) then (1 : ℝ) else 0)
            (fun v _ => hnn v) (Finset.mem_inter.mpr ⟨hvC, hvL⟩ : v ∈ eligible sc r s L))
      · exact Finset.sum_nonneg fun v _ => hnn v
    _ = ∑ v ∈ eligible sc r s L, sampling sc r s v := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v hv => marginal sc r s v (Finset.mem_inter.mp hv).1
    _ ≤ _ := by
      rw [hittingWeight, Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have hvC := (Finset.mem_inter.mp hv).1
      simp only [sampling, ite_eq_left hvC, one_div]
      rw [← div_eq_mul_inv]
      exact min_le_right _ _

/-- The deterministic line-load increment used as the main term in G3. -/
noncomputable def lineLoadStep (plan : Plan) (r : ℕ) (v d : Point) : ℝ :=
  plan.increment r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) / plan.side

theorem lineLoadStep_nonneg (plan : Plan) (r : ℕ) (v d : Point)
    (hr : 0 ≤ plan.increment r) : 0 ≤ lineLoadStep plan r v d :=
  div_nonneg (mul_nonneg hr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem lineLoadStep_sum (plan : Plan) (q : ℕ) (v d : Point) :
    (∑ r ∈ Finset.range q, lineLoadStep plan r v d) = load plan v d q := rfl

/-- Before the first off-center hit, the full line contains at most its
center among the old raw points. This is the occupancy case covered by G3. -/
theorem line_raw_card_le_one_of_no_first_hit (F : Finset Point) (v d : Point) (s : State)
    (hfirst : ¬ (lineSupport F v d ∩ s.raw).Nonempty) :
    (lineVertices F v d ∩ s.raw).card ≤ 1 := by
  have hsubset : lineVertices F v d ∩ s.raw ⊆ {v} := by
    intro x hx
    obtain ⟨hxL, hxR⟩ := Finset.mem_inter.mp hx
    rw [Finset.mem_singleton]
    by_contra hxv
    have hxL' : x ∈ lineSupport F v d := by
      obtain ⟨hxF, hxdet⟩ := Finset.mem_filter.mp hxL
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hxF⟩, hxdet⟩
    exact hfirst ⟨x, Finset.mem_inter.mpr ⟨hxL', hxR⟩⟩
  simpa only [Finset.card_singleton] using Finset.card_le_card hsubset

theorem hittingWeight_le_of_subset (sc : Schedule) (r : ℕ) (s : State) {L M : Finset Point}
    (hLM : L ⊆ M) (hshort : ∀ v, 0 ≤ sc.shortSurvival r v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v) :
    hittingWeight sc r s L ≤ hittingWeight sc r s M := by
  unfold hittingWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v hv
    obtain ⟨hvOld, hvL⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨hvOld, hLM hvL⟩
  · intro v _ _
    exact div_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort v) (hlong v)))

/-- The two-sided G3 deviation with a maximum floor implies the affine
upper bound used for first-hit probabilities. -/
theorem harmonic_line_cap_of_g3 {H m ψ e f C : ℝ}
    (hm : 0 ≤ m) (hψ : 0 < ψ) (he : 0 ≤ e) (hf : 0 ≤ f) (hC : ψ⁻¹ ≤ C)
    (hG3 : |H - m / ψ| ≤ (e / ψ) * max m f) :
    H ≤ (C * (1 + e)) * m + C * e * f := by
  have hmax : max m f ≤ m + f := max_le (le_add_of_nonneg_right hf) (le_add_of_nonneg_left hm)
  calc
    H ≤ m / ψ + (e / ψ) * max m f := by
      linarith only [(le_abs_self (H - m / ψ)).trans hG3]
    _ ≤ m / ψ + (e / ψ) * (m + f) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hmax (div_nonneg he hψ.le))
    _ = (m + e * (m + f)) * ψ⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ ≤ (m + e * (m + f)) * C := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = _ := by ring

/-- The main and floor terms of the G3 hitting cap, before taking round sums. -/
noncomputable def g3HitCap (plan : Plan) (v : Point) (k floor : ℕ → ℝ) (r : ℕ)
    (d : Point) : ℝ := k r * lineLoadStep plan r v d + plan.increment r * floor r

theorem g3HitCap_nonneg (plan : Plan) (v : Point) (k floor : ℕ → ℝ) (r : ℕ) (d : Point)
    (hr : 0 ≤ plan.increment r) (hk : 0 ≤ k r) (hf : 0 ≤ floor r) :
    0 ≤ g3HitCap plan v k floor r d :=
  add_nonneg (mul_nonneg hk (lineLoadStep_nonneg plan r v d hr)) (mul_nonneg hr hf)

/-- Convert a harmonic line estimate in the form of G3 into a bound on
the first-hit probability for that line under the actual round law. -/
theorem round_line_hit_probability_le_g3HitCap (plan : Plan) (r : ℕ) (s : State) (v d : Point)
    (k floor : ℕ → ℝ) (hinc : 0 ≤ plan.increment r)
    (hlong : ∀ w, 0 ≤ s.longSurvival w)
    (hG3 : hittingWeight (schedule plan) r s (lineSupport plan.grid v d) ≤
      k r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) / plan.side + floor r) :
    (∑ bits : (schedule plan).grid → Bool, roundLaw (schedule plan) r s bits *
      (if (lineSupport plan.grid v d ∩
        drawn (schedule plan) r s (liftBits (schedule plan).grid bits)).Nonempty then (1 : ℝ) else 0)) ≤
      g3HitCap plan v k floor r d := by
  refine (round_hit_probability_le (schedule plan) r s (lineSupport plan.grid v d)
    hinc (fun w => (shortWeight_pos plan r w).le) hlong).trans ?_
  change plan.increment r * hittingWeight (schedule plan) r s (lineSupport plan.grid v d) ≤ _
  calc
    _ ≤ plan.increment r * (k r *
        ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) / plan.side + floor r) :=
      mul_le_mul_of_nonneg_left hG3 hinc
    _ = _ := by unfold g3HitCap lineLoadStep; ring

/-- A uniform main coefficient bounds the accumulated G3 hitting cap by the
discrete line load and the accumulated floor. -/
theorem g3HitCap_sum_le (plan : Plan) (q : ℕ) (v d : Point) (k floor : ℕ → ℝ) (K : ℝ)
    (hinc : ∀ r < q, 0 ≤ plan.increment r) (hk : ∀ r < q, k r ≤ K) :
    (∑ r ∈ Finset.range q, g3HitCap plan v k floor r d) ≤
      K * load plan v d q + ∑ r ∈ Finset.range q, plan.increment r * floor r := by
  have hmain : (∑ r ∈ Finset.range q, k r * lineLoadStep plan r v d) ≤
      K * load plan v d q := by
    rw [← lineLoadStep_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hrq := Finset.mem_range.mp hr
    exact mul_le_mul_of_nonneg_right (hk r hrq) (lineLoadStep_nonneg plan r v d (hinc r hrq))
  unfold g3HitCap
  rw [Finset.sum_add_distrib]
  exact add_le_add hmain le_rfl

/-- Restrict a round's harmonic cap to paths that are still active and lines
that have never been hit outside the center. -/
theorem g3_first_hit_history (plan : Plan) (q : ℕ) (v : Point) (D : Finset Point)
    (active : ℕ → State → Prop) (k floor : ℕ → ℝ)
    (hinc : ∀ r, 0 ≤ plan.increment r)
    (hG3 : ∀ r < q, ∀ s, Reachable (schedule plan) r 0 initial s → active r s →
      ∀ d ∈ D, (lineVertices plan.grid v d ∩ s.raw).card ≤ 1 →
        hittingWeight (schedule plan) r s (lineVertices plan.grid v d) ≤
          k r * ((lineVertices (plan.grid ∩ plan.rectangle r) v d).card : ℝ) / plan.side + floor r) :
    ∀ r < q, ∀ s, Reachable (schedule plan) r 0 initial s → active r s →
      ∀ d ∈ D, ¬ (lineSupport plan.grid v d ∩ s.raw).Nonempty →
        (∑ bits : (schedule plan).grid → Bool, roundLaw (schedule plan) r s bits *
          (if (lineSupport plan.grid v d ∩
            drawn (schedule plan) r s (liftBits (schedule plan).grid bits)).Nonempty
          then (1 : ℝ) else 0)) ≤ g3HitCap plan v k floor r d := by
  intro r hr s hs ha d hd hfirst
  have hlong := reachable_longSurvival_nonneg (schedule plan) r 0 initial s hs (fun _ => zero_le_one)
  apply round_line_hit_probability_le_g3HitCap plan r s v d k floor (hinc r) hlong
  have hsubset : lineSupport plan.grid v d ⊆ lineVertices plan.grid v d := by
    intro x hx
    obtain ⟨hxF, hxdet⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hxF, hxdet⟩
  exact (hittingWeight_le_of_subset (schedule plan) r s hsubset
    (fun w => (shortWeight_pos plan r w).le) hlong).trans
    (hG3 r hr s hs ha d hd (line_raw_card_le_one_of_no_first_hit plan.grid v d s hfirst))

end NibbleMedInputs
