import DoobRoundFreedman

open BernoulliDoobExposure DoobRoundFreedman
open scoped BigOperators

namespace DoobWeightedVariation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lemma 4.0's weighted variance budget for any realized exposure path.
The costs are conditional on the respective revealed prefixes. -/
theorem stopped_variation_le (p : ι → ℝ) (revealed : ℕ → Finset ι) (next : ℕ → ι)
    (values : ℕ → ι → Bool) (tight good : (ι → Bool) → Prop)
    [DecidablePred tight] [DecidablePred good]
    (score : (ι → Bool) → ℝ) (base : ℕ → ℝ) (cost : ℕ → (ι → Bool) → ℝ)
    (N : ℕ) (M rare S : ℝ) (hM : 0 ≤ M) (hrare : 0 ≤ rare)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hfresh : ∀ t < N, next t ∉ revealed t) (hbase : ∀ t, 0 ≤ base t)
    (hcost : ∀ t x, 0 ≤ cost t x) (hsub : ∀ x, tight x → good x)
    (hflip : ∀ i x, |score (Function.update x i true) - score (Function.update x i false)| ≤ M)
    (htight : ∀ t < N, ∀ x, tight x →
      |score (Function.update x (next t) true) - score (Function.update x (next t) false)| ≤
        base t + cost t x)
    (hS : (∑ t ∈ Finset.range N, if activeBefore p revealed tight rare t (values t) then
      p (next t) * (base t + expectation p (revealed t) (values t) (fun x => if good x then cost t x else 0))
      else 0) ≤ S) :
    (∑ t ∈ Finset.range N, if activeBefore p revealed tight rare t (values t) then
      p (next t) * (1 - p (next t)) * gap p (revealed t) (values t) (next t) score ^ 2 else 0) ≤
      M * (S + (N : ℝ) * (M * rare)) := by
  let take := fun t => activeBefore p revealed tight rare t (values t)
  let c := fun t => base t + expectation p (revealed t) (values t) (fun x => if good x then cost t x else 0)
  have hstep (t : ℕ) (ht : t ∈ Finset.range N) :
      (if take t then p (next t) * (1 - p (next t)) * gap p (revealed t) (values t) (next t) score ^ 2 else 0) ≤
        M * ((if take t then p (next t) * c t else 0) + M * rare) := by
    by_cases htaken : take t = true
    · rw [if_pos htaken, if_pos htaken]
      let g := gap p (revealed t) (values t) (next t) score
      have hfr := hfresh t (Finset.mem_range.mp ht)
      have hg : |g| ≤ M := gap_le_of_flip_le p _ _ h0 h1 hfr score M (hflip (next t))
      have hgc : |g| ≤ c t + M * rare := by
        exact active_gap_bound p revealed tight good rare t (values t) htaken h0 h1 hfr score
          (cost t) (base t) M (hbase t) hM (hcost t) hsub (hflip (next t)) (htight t (Finset.mem_range.mp ht))
      calc
        _ ≤ p (next t) * g ^ 2 := by
          have hp : p (next t) * (1 - p (next t)) ≤ p (next t) := by
            nlinarith only [sq_nonneg (p (next t))]
          exact mul_le_mul_of_nonneg_right hp (sq_nonneg g)
        _ = p (next t) * (|g| * |g|) := by rw [← pow_two, sq_abs]
        _ ≤ p (next t) * (M * |g|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (abs_nonneg g)) (h0 _)
        _ ≤ M * (p (next t) * c t + M * rare) := by
          have hpc := mul_le_mul_of_nonneg_left hgc (h0 (next t))
          have hsmall := mul_le_mul_of_nonneg_right (h1 (next t)) (mul_nonneg hM hrare)
          have hx : p (next t) * |g| ≤ p (next t) * c t + M * rare := by
            linarith only [hpc, hsmall]
          convert mul_le_mul_of_nonneg_left hx hM using 1 <;> ring
    · rw [if_neg htaken, if_neg htaken]
      positivity
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hS _) hM

end DoobWeightedVariation
