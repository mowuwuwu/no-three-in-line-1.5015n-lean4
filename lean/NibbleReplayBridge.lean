import NibbleReplayHistory
import NibbleGlobalStop
import NibbleSamplingScale
import NibbleGammaPairBounds
import NibbleMartingaleAssembly

/-! Bridge connecting:
1. `NibbleReplayHistory` (`allPrefixesGood`, `decode`, `replay_eq`) with
   `NibbleGlobalStop.initial_terminal_good_ge_one_sub_budget` so terminal events
   can access full prefix history `(∀ t ≤ R, good t (run sc (decode out) t))`.
2. `NibbleSamplingScale` (`(G4)` compensator lower bound) with
   `NibbleGammaPairBounds` and `NibbleGammaSystem` Events 2 & 3 Chernoff tails. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw RawNibbleOutputHistory
open NibbleReplayHistory NibbleGlobalStop NibbleSamplingScale
open NibbleGammaSystem NibbleGammaPairBounds NibbleMartingaleAssembly WeightedBernoulliChernoff
open scoped BigOperators Classical

namespace NibbleReplayBridge

section ReplayStoppingBridge

theorem allPrefixesGood_zero (sc : Schedule) (good : ℕ → State → Prop) :
    allPrefixesGood sc good 0 initial ↔ good 0 initial := by
  unfold allPrefixesGood
  constructor
  · intro h
    simpa only [run] using h 0 le_rfl
  · intro h t ht
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    simpa only [run] using h

theorem allPrefixesGood_mono (sc : Schedule) (good : ℕ → State → Prop)
    {q1 q2 : ℕ} (hq : q1 ≤ q2) (bits : ℕ → Point → Bool)
    (h : allPrefixesGood sc good q2 (run sc bits q2)) :
    allPrefixesGood sc good q1 (run sc bits q1) := by
  rw [allPrefixesGood_iff] at h ⊢
  intro t ht
  exact h t (ht.trans hq)

/-- If `good` holds at `(0, initial)` and has conditional step-failure probability `≤ failure t`
on reachable `(t, s)` with `good t s`, then the terminal probability of `allPrefixesGood`
(reconstructed from `decode out`) is at least `1 - ∑ t ∈ range R, failure t`. -/
theorem expectationFrom_allPrefixesGood_ge (sc : Schedule) (good : ℕ → State → Prop)
    (failure : ℕ → ℝ) (hε : ∀ t, 0 ≤ failure t)
    (hinc : ∀ t, 0 ≤ sc.increment t) (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (hstep : ∀ t s, Reachable sc t 0 initial s → good t s →
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if good (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) ≤ failure t)
    (R : ℕ) (hgood0 : good 0 initial) :
    1 - ∑ t ∈ Finset.range R, failure t ≤
      expectationFrom sc (fun out => if good R out then (1 : ℝ) else 0) R 0 initial := by
  have hbase := initial_terminal_good_ge_one_sub_budget sc good failure hε hinc hshort hstep R hgood0
  rwa [budget_zero_eq_sum_range] at hbase

end ReplayStoppingBridge

section G4SamplingAndGammaPairClosures

/-- Under `(G4)` (`n ^ (-α - η/10) ≤ Z(v)` on candidates), every grid coordinate's
round sampling probability is bounded by `n ^ (-(11 * η / 10))`. -/
theorem G4_sampling_cap (sc : Schedule) (t : ℕ) (s : State) {α η : ℝ}
    (hn : 1 ≤ (sc.side : ℝ)) (hη : 0 < η) (hα : α ≤ 1 - η)
    (hδ : sc.increment t ≤ (sc.side : ℝ) ^ (-η / 5))
    (hG4 : ∀ v ∈ candidates sc t s, (sc.side : ℝ) ^ (-α - η / 10) ≤ compensator sc t s v) :
    ∀ w : sc.grid, sampling sc t s w.val ≤ (sc.side : ℝ) ^ (-(11 * η / 10)) := by
  intro w
  by_cases hw : w.val ∈ candidates sc t s
  · exact (sampling_unclipped_and_le sc t s w.val hw hn hη hα hδ (hG4 w.val hw)).2
  · have hzero : sampling sc t s w.val = 0 := by
      unfold sampling
      simp [hw]
    rw [hzero]
    exact Real.rpow_nonneg (zero_le_one.trans hn) _

/-- Under `(G4)` (`n ^ (-α - η/10) ≤ Z(v)`), the inverse compensator `1 / (n Z(v))`
is bounded by `n ^ (-(9 * η / 10))`. -/
theorem G4_inv_compensator_le (sc : Schedule) (t : ℕ) (s : State) (v : Point) {α η : ℝ}
    (hn : 1 ≤ (sc.side : ℝ)) (hη : 0 < η) (hα : α ≤ 1 - η)
    (hδ : sc.increment t ≤ (sc.side : ℝ) ^ (-η / 5))
    (hZ : (sc.side : ℝ) ^ (-α - η / 10) ≤ compensator sc t s v) :
    1 / ((sc.side : ℝ) * compensator sc t s v) ≤ (sc.side : ℝ) ^ (-(9 * η / 10)) :=
  (scale_bounds hn hη hα hδ hZ).1

/-- Event 2 weighted Chernoff tail bound instantiated via `NibbleGammaPairBounds.event2_mean_le`
from an upper bound `offDiagPairMass sc t s x (sc.rectangle t) ≤ M_pair`. -/
theorem event2_tail_of_pairMass (sc : Schedule) (t : ℕ) (s : State) (x : Point)
    (wMax M_pair threshold : ℝ)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ v, 0 ≤ sc.shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hmax : ∀ w' : sc.grid, event2Weight sc t s x w' ≤ wMax)
    (hw : 0 < wMax) (hM_pos : 0 < M_pair)
    (hinc_pos : 0 < sc.increment t)
    (hpair : offDiagPairMass sc t s x (sc.rectangle t) ≤ M_pair)
    (hthresh : sc.increment t ^ 2 * M_pair ≤ threshold) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if threshold ≤ score (event2Weight sc t s x) bits then (1 : ℝ) else 0)) ≤
      (Real.exp 1 * (sc.increment t ^ 2 * M_pair) / threshold) ^ (threshold / wMax) := by
  have hμ₀ : 0 < sc.increment t ^ 2 * M_pair := mul_pos (sq_pos_of_pos hinc_pos) hM_pos
  have hmean : ∑ w' : sc.grid, roundProbs sc t s w' * event2Weight sc t s x w' ≤
      sc.increment t ^ 2 * M_pair := by
    refine (event2_mean_le sc t s x hinc hshort hlong).trans ?_
    exact mul_le_mul_of_nonneg_left hpair (sq_nonneg _)
  exact event2_tail_le sc t s x wMax (sc.increment t ^ 2 * M_pair) threshold
    hinc hshort hlong hmax hw hμ₀ hthresh hmean

/-- Event 3 weighted Chernoff tail bound instantiated via `NibbleGammaPairBounds.event3_mean_le`
from an upper bound `offDiagPairMass sc t s v R_s ≤ M_pair`. -/
theorem event3_tail_of_pairMass (sc : Schedule) (t : ℕ) (s : State) (v : Point)
    (R_s : Finset Point) (wMax M_pair threshold : ℝ)
    (hinc : 0 ≤ sc.increment t) (hshort : ∀ w, 0 ≤ sc.shortSurvival t w)
    (hlong : ∀ w, 0 ≤ s.longSurvival w)
    (hmax : ∀ z' : sc.grid, event3Weight sc t s v R_s z' ≤ wMax)
    (hw : 0 < wMax) (hM_pos : 0 < M_pair)
    (hinc_pos : 0 < sc.increment t)
    (hpair : offDiagPairMass sc t s v R_s ≤ M_pair)
    (hthresh : sc.increment t * M_pair ≤ threshold) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if threshold ≤ score (event3Weight sc t s v R_s) bits then (1 : ℝ) else 0)) ≤
      (Real.exp 1 * (sc.increment t * M_pair) / threshold) ^ (threshold / wMax) := by
  have hμ₀ : 0 < sc.increment t * M_pair := mul_pos hinc_pos hM_pos
  have hmean : ∑ z' : sc.grid, roundProbs sc t s z' * event3Weight sc t s v R_s z' ≤
      sc.increment t * M_pair := by
    refine (event3_mean_le sc t s v R_s hinc hshort hlong).trans ?_
    exact mul_le_mul_of_nonneg_left hpair hinc
  exact event3_tail_le sc t s v R_s wMax (sc.increment t * M_pair) threshold
    hinc hshort hlong hmax hw hμ₀ hthresh hmean

end G4SamplingAndGammaPairClosures

end NibbleReplayBridge
