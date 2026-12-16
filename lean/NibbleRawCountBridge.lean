import NibbleMainTheorem
import WeightedBernoulliChernoff
import NibblePlanSubdivision

/-! §4.6 Raw vertex count concentration (`|W_r|` around `E[|W_r| | F_{r-1}]`)
and deterministic multi-round accumulation from per-round relative lower bounds
to the `GridDensityTarget` raw-cardinality threshold. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw WeightedBernoulliChernoff
open scoped BigOperators Classical

namespace NibbleRawCountBridge

section TwoSidedUnweightedChernoff

private noncomputable def candInd (sc : Schedule) (t : ℕ) (s : State) (w : sc.grid) : ℝ :=
  if w.val ∈ candidates sc t s then 1 else 0

private noncomputable def negCandInd (sc : Schedule) (t : ℕ) (s : State) (w : sc.grid) : ℝ :=
  if w.val ∈ candidates sc t s then -1 else 0

private theorem score_candInd_eq_drawn (sc : Schedule) (t : ℕ) (s : State)
    (bits : sc.grid → Bool) :
    score (candInd sc t s) bits = ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) := by
  let W := drawn sc t s (liftBits sc.grid bits)
  have hW : W ⊆ sc.grid := fun v hv =>
    ((mem_candidates_iff sc t s v).mp (Finset.mem_filter.mp hv).1).1
  calc
    score (candInd sc t s) bits
        = ∑ v : sc.grid, if v.val ∈ W then (1 : ℝ) else 0 := by
          unfold score candInd
          refine Finset.sum_congr rfl fun v _ => ?_
          have hlift := liftBits_at sc.grid bits v
          by_cases hC : v.val ∈ candidates sc t s <;> cases hv : bits v <;>
            simp [W, drawn, hlift, hC, hv, PrefixBernoulli.bit]
    _ = ∑ v ∈ sc.grid, if v ∈ W then (1 : ℝ) else 0 := by
          rw [Finset.univ_eq_attach, Finset.sum_attach sc.grid (fun v => if v ∈ W then (1 : ℝ) else 0)]
    _ = (W.card : ℝ) := by
          have hfilter : sc.grid.filter (· ∈ W) = W := by
            ext v
            simp only [Finset.mem_filter]
            exact ⟨And.right, fun hv => ⟨hW hv, hv⟩⟩
          rw [Finset.sum_boole, hfilter]

private theorem score_negCandInd_eq (sc : Schedule) (t : ℕ) (s : State)
    (bits : sc.grid → Bool) :
    score (negCandInd sc t s) bits = -((drawn sc t s (liftBits sc.grid bits)).card : ℝ) := by
  rw [← score_candInd_eq_drawn sc t s bits]
  unfold score candInd negCandInd
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

private theorem sum_sampling_candInd_eq (sc : Schedule) (t : ℕ) (s : State) :
    (∑ w : sc.grid, sampling sc t s w.val * candInd sc t s w) =
      ∑ v ∈ candidates sc t s, sampling sc t s v := by
  unfold candInd
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [Finset.univ_eq_attach, Finset.sum_attach sc.grid
    (fun v => if v ∈ candidates sc t s then sampling sc t s v else 0), ← Finset.sum_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  exact ⟨And.right, fun hv => ⟨((mem_candidates_iff sc t s v).mp hv).1, hv⟩⟩

/-- Two-sided multiplicative Chernoff bound for `|(drawn sc t s (liftBits bits)).card - μ|`.
For `0 ≤ δ ≤ 1` and `μ = ∑ v ∈ candidates sc t s, sampling sc t s v`, the failure
probability is at most `2 * exp (-(δ^2 / 4) * μ)`. -/
theorem drawn_card_two_sided_tail_le (sc : Schedule) (t : ℕ) (s : State) {δ : ℝ}
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let μ := ∑ v ∈ candidates sc t s, sampling sc t s v
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if δ * μ ≤ |((drawn sc t s (liftBits sc.grid bits)).card : ℝ) - μ|
       then (1 : ℝ) else 0)) ≤
      2 * Real.exp (-(δ ^ 2 / 4) * μ) := by
  intro μ
  let p (w : sc.grid) := sampling sc t s w.val
  have hp0 : ∀ w, 0 ≤ p w := fun w => sampling_nonneg sc t s w.val hinc (hshort w.val) (hlong w.val)
  have hp1 : ∀ w, p w ≤ 1 := fun w => sampling_le_one sc t s w.val
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun v _ => sampling_nonneg sc t s v hinc (hshort v) (hlong v)
  let θ : ℝ := δ / 2
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : |θ| ≤ 1 := by
    rw [abs_of_nonneg hθ0]
    dsimp [θ]
    linarith
  have hnegθ1 : |-θ| ≤ 1 := by simpa [abs_neg] using hθ1
  have hExpUpper : Real.exp θ - 1 ≤ θ + θ ^ 2 := by
    have h := (le_abs_self (Real.exp θ - 1 - θ)).trans (Real.abs_exp_sub_one_sub_id_le hθ1)
    linarith
  have hExpLower : Real.exp (-θ) - 1 ≤ -θ + θ ^ 2 := by
    have h := (le_abs_self (Real.exp (-θ) - 1 - (-θ))).trans (Real.abs_exp_sub_one_sub_id_le hnegθ1)
    linarith
  have hUp :
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if (1 + δ) * μ ≤ ((drawn sc t s (liftBits sc.grid bits)).card : ℝ)
         then (1 : ℝ) else 0)) ≤ Real.exp (-(δ ^ 2 / 4) * μ) := by
    have htail := upper_tail p (candInd sc t s) θ ((1 + δ) * μ) hθ0 hp0 hp1
    have hsum_exp :
        ∑ w : sc.grid, p w * (Real.exp (θ * candInd sc t s w) - 1) ≤
          (θ + θ ^ 2) * μ := by
      calc
        ∑ w : sc.grid, p w * (Real.exp (θ * candInd sc t s w) - 1)
            = ∑ w : sc.grid, (Real.exp θ - 1) * (p w * candInd sc t s w) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              unfold candInd
              split_ifs <;> simp [mul_comm]
        _ = (Real.exp θ - 1) * ∑ w : sc.grid, p w * candInd sc t s w := by
              rw [← Finset.mul_sum]
        _ = (Real.exp θ - 1) * μ := by rw [sum_sampling_candInd_eq]
        _ ≤ (θ + θ ^ 2) * μ := mul_le_mul_of_nonneg_right hExpUpper hμ_nn
    have hexp_cmp : -θ * ((1 + δ) * μ) + ∑ w : sc.grid, p w * (Real.exp (θ * candInd sc t s w) - 1) ≤
        -(δ ^ 2 / 4) * μ := by
      have hid : -θ * ((1 + δ) * μ) + (θ + θ ^ 2) * μ = -(δ ^ 2 / 4) * μ := by
        dsimp [θ]; ring
      linarith
    calc
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
          (if (1 + δ) * μ ≤ ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) then (1 : ℝ) else 0))
          = ∑ bits : sc.grid → Bool, PrefixBernoulli.law p bits *
              (if (1 + δ) * μ ≤ score (candInd sc t s) bits then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun bits _ => ?_
            rw [score_candInd_eq_drawn]
            rfl
      _ ≤ Real.exp (-θ * ((1 + δ) * μ) + ∑ w : sc.grid, p w * (Real.exp (θ * candInd sc t s w) - 1)) := htail
      _ ≤ Real.exp (-(δ ^ 2 / 4) * μ) := Real.exp_le_exp.mpr hexp_cmp
  have hLow :
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) ≤ (1 - δ) * μ
         then (1 : ℝ) else 0)) ≤ Real.exp (-(δ ^ 2 / 4) * μ) := by
    have htail := upper_tail p (negCandInd sc t s) θ (-((1 - δ) * μ)) hθ0 hp0 hp1
    have hsum_exp :
        ∑ w : sc.grid, p w * (Real.exp (θ * negCandInd sc t s w) - 1) ≤
          (-θ + θ ^ 2) * μ := by
      calc
        ∑ w : sc.grid, p w * (Real.exp (θ * negCandInd sc t s w) - 1)
            = ∑ w : sc.grid, (Real.exp (-θ) - 1) * (p w * candInd sc t s w) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              unfold negCandInd candInd
              split_ifs <;> simp [mul_comm]
        _ = (Real.exp (-θ) - 1) * ∑ w : sc.grid, p w * candInd sc t s w := by
              rw [← Finset.mul_sum]
        _ = (Real.exp (-θ) - 1) * μ := by rw [sum_sampling_candInd_eq]
        _ ≤ (-θ + θ ^ 2) * μ := mul_le_mul_of_nonneg_right hExpLower hμ_nn
    have hexp_cmp : -θ * (-((1 - δ) * μ)) + ∑ w : sc.grid, p w * (Real.exp (θ * negCandInd sc t s w) - 1) ≤
        -(δ ^ 2 / 4) * μ := by
      have hid : -θ * (-((1 - δ) * μ)) + (-θ + θ ^ 2) * μ = -(δ ^ 2 / 4) * μ := by
        dsimp [θ]; ring
      linarith
    have hiff : ∀ bits : sc.grid → Bool,
        (((drawn sc t s (liftBits sc.grid bits)).card : ℝ) ≤ (1 - δ) * μ ↔
          -((1 - δ) * μ) ≤ score (negCandInd sc t s) bits) := by
      intro bits
      rw [score_negCandInd_eq]
      exact neg_le_neg_iff.symm
    calc
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
          (if ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) ≤ (1 - δ) * μ then (1 : ℝ) else 0))
          = ∑ bits : sc.grid → Bool, PrefixBernoulli.law p bits *
              (if -((1 - δ) * μ) ≤ score (negCandInd sc t s) bits then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun bits _ => ?_
            simp only [hiff]
            rfl
      _ ≤ Real.exp (-θ * (-((1 - δ) * μ)) + ∑ w : sc.grid, p w * (Real.exp (θ * negCandInd sc t s w) - 1)) := htail
      _ ≤ Real.exp (-(δ ^ 2 / 4) * μ) := Real.exp_le_exp.mpr hexp_cmp
  have hpoint : ∀ bits : sc.grid → Bool,
      (if δ * μ ≤ |((drawn sc t s (liftBits sc.grid bits)).card : ℝ) - μ| then (1 : ℝ) else 0) ≤
        (if (1 + δ) * μ ≤ ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) then (1 : ℝ) else 0) +
        (if ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) ≤ (1 - δ) * μ then (1 : ℝ) else 0) := by
    intro bits
    by_cases h : δ * μ ≤ |((drawn sc t s (liftBits sc.grid bits)).card : ℝ) - μ|
    · simp only [h, ↓reduceIte]
      rcases le_abs.mp h with h1 | h2
      · have hu : (1 + δ) * μ ≤ ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) := by linarith
        simp only [hu, ↓reduceIte]
        split_ifs <;> norm_num
      · have hl : ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) ≤ (1 - δ) * μ := by linarith
        simp only [hl, ↓reduceIte]
        split_ifs <;> norm_num
    · simp only [h, ↓reduceIte]
      split_ifs <;> norm_num
  have hsum_le :
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if δ * μ ≤ |((drawn sc t s (liftBits sc.grid bits)).card : ℝ) - μ| then (1 : ℝ) else 0)) ≤
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if (1 + δ) * μ ≤ ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) then (1 : ℝ) else 0)) +
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) ≤ (1 - δ) * μ then (1 : ℝ) else 0)) := by
    calc
      _ ≤ ∑ bits : sc.grid → Bool, roundLaw sc t s bits *
          ((if (1 + δ) * μ ≤ ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) then (1 : ℝ) else 0) +
           (if ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) ≤ (1 - δ) * μ then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun bits _ =>
          mul_le_mul_of_nonneg_left (hpoint bits) (roundLaw_nonneg sc t s bits hinc hshort hlong)
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib]
  linarith

end TwoSidedUnweightedChernoff

section MultiRoundRawAccumulation

/-- Exact decomposition of `out.raw` as disjoint union of per-round draws along a reachable path.
If each round adds at least `roundMin t`, then the total raw cardinality is at least `∑ t < R, roundMin t`. -/
theorem raw_card_ge_sum_of_reachable (sc : Schedule) (bits : ℕ → Point → Bool) (R : ℕ)
    (roundMin : ℕ → ℝ)
    (hstep : ∀ t < R, roundMin t ≤ ((drawn sc t (run sc bits t) (bits t)).card : ℝ)) :
    (∑ t ∈ Finset.range R, roundMin t) ≤ ((run sc bits R).raw.card : ℝ) := by
  induction R with
  | zero => simp [run, initial]
  | succ R ih =>
    have hdisj : Disjoint (run sc bits R).raw (drawn sc R (run sc bits R) (bits R)) :=
      (drawn_disjoint_raw sc R (run sc bits R) (bits R)).symm
    have hcard : (run sc bits (R + 1)).raw.card =
        (run sc bits R).raw.card + (drawn sc R (run sc bits R) (bits R)).card := by
      change ((run sc bits R).raw ∪ drawn sc R (run sc bits R) (bits R)).card = _
      exact Finset.card_union_of_disjoint hdisj
    rw [Finset.sum_range_succ, hcard, Nat.cast_add]
    exact add_le_add (ih fun t ht => hstep t (Nat.lt_succ_of_lt ht)) (hstep R (Nat.lt_succ_self R))

end MultiRoundRawAccumulation

end NibbleRawCountBridge