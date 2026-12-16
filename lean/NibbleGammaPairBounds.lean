import NibbleGammaSystem

/-! The conditional means for Events 2 and 3 are controlled by the same
strictly off-diagonal inverse-survival sum. Only the sampled coordinate is
restricted to the current rectangle. -/

open GridLineSupports RawNibbleProcess NibbleGammaSystem
open scoped BigOperators

namespace NibbleGammaPairBounds

private theorem inverse_nonneg (sc : Schedule) (t : ℕ) (s : State) (v : Point)
    (hs : 0 ≤ sc.shortSurvival t v) (hl : 0 ≤ s.longSurvival v) :
    0 ≤ 1 / ((sc.side : ℝ) * compensator sc t s v) :=
  div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs hl))

theorem sampling_le_increment_mul_inverse (sc : Schedule) (t : ℕ) (s : State) (v : Point)
    (hinc : 0 ≤ sc.increment t) (hs : 0 ≤ sc.shortSurvival t v) (hl : 0 ≤ s.longSurvival v) :
    sampling sc t s v ≤ sc.increment t * (1 / ((sc.side : ℝ) * compensator sc t s v)) := by
  classical
  unfold sampling
  split_ifs
  · simpa only [mul_one_div] using min_le_right (1 : ℝ)
      (sc.increment t / ((sc.side : ℝ) * compensator sc t s v))
  · exact mul_nonneg hinc (inverse_nonneg sc t s v hs hl)

noncomputable def offDiagPairMass (sc : Schedule) (t : ℕ) (s : State)
    (v : Point) (rect : Finset Point) : ℝ :=
  ∑ z : sc.grid, (1 / ((sc.side : ℝ) * compensator sc t s z.val)) * event3Weight sc t s v rect z

theorem event3_mean_le (sc : Schedule) (t : ℕ) (s : State)
    (v : Point) (rect : Finset Point) (hinc : 0 ≤ sc.increment t)
    (hs : ∀ v, 0 ≤ sc.shortSurvival t v) (hl : ∀ v, 0 ≤ s.longSurvival v) :
    (∑ z : sc.grid, roundProbs sc t s z * event3Weight sc t s v rect z) ≤
      sc.increment t * offDiagPairMass sc t s v rect := by
  unfold offDiagPairMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (sampling_le_increment_mul_inverse sc t s z hinc (hs z) (hl z))
    (event3Weight_nonneg sc t s v rect hs hl z)

theorem event2_weight_le (sc : Schedule) (t : ℕ) (s : State) (v : Point)
    (z : sc.grid) (hinc : 0 ≤ sc.increment t)
    (hs : ∀ v, 0 ≤ sc.shortSurvival t v) (hl : ∀ v, 0 ≤ s.longSurvival v) :
    event2Weight sc t s v z ≤ sc.increment t * event3Weight sc t s v (sc.rectangle t) z := by
  classical
  unfold event2Weight event3Weight
  rw [openInRectangle_current]
  split_ifs
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => sampling_le_increment_mul_inverse sc t s w hinc (hs w) (hl w)
  · simp

theorem event2_mean_le (sc : Schedule) (t : ℕ) (s : State) (v : Point)
    (hinc : 0 ≤ sc.increment t) (hs : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hl : ∀ v, 0 ≤ s.longSurvival v) :
    (∑ z : sc.grid, roundProbs sc t s z * event2Weight sc t s v z) ≤
      sc.increment t ^ 2 * offDiagPairMass sc t s v (sc.rectangle t) := by
  calc
    _ ≤ ∑ z : sc.grid, roundProbs sc t s z *
        (sc.increment t * event3Weight sc t s v (sc.rectangle t) z) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (event2_weight_le sc t s v z hinc hs hl) (roundProbs_nonneg sc t s hinc hs hl z)
    _ = sc.increment t * (∑ z : sc.grid,
        roundProbs sc t s z * event3Weight sc t s v (sc.rectangle t) z) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _
    _ ≤ _ := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (event3_mean_le sc t s v (sc.rectangle t) hinc hs hl) hinc

end NibbleGammaPairBounds
