import RawNibbleLaw

/-! Monotonicity of finite nibble expectations on the positive-probability support. -/

open RawNibbleProcess RawNibbleLaw
open scoped BigOperators

namespace NibbleReachableExpectation

theorem expectationFrom_le_of_reachable (sc : Schedule) (f g : State → ℝ) (n t : ℕ) (s : State)
    (hinc : ∀ r, t ≤ r → r < t + n → 0 ≤ sc.increment r)
    (hshort : ∀ r, t ≤ r → r < t + n → ∀ v, 0 ≤ sc.shortSurvival r v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hfg : ∀ out, Reachable sc n t s out → f out ≤ g out) :
    expectationFrom sc f n t s ≤ expectationFrom sc g n t s := by
  induction n generalizing t s with
  | zero => exact hfg s rfl
  | succ n ih =>
    unfold expectationFrom
    refine Finset.sum_le_sum fun bits _ => ?_
    have hlaw : 0 ≤ roundLaw sc t s bits :=
      roundLaw_nonneg sc t s bits (hinc t (le_refl t) (by omega))
        (hshort t (le_refl t) (by omega)) hlong
    by_cases hpos : roundLaw sc t s bits = 0
    · simp [hpos]
    · have hlt : 0 < roundLaw sc t s bits := lt_of_le_of_ne hlaw (Ne.symm hpos)
      refine mul_le_mul_of_nonneg_left (ih (t + 1) (transition sc t s bits)
        (fun r hr1 hr2 => hinc r (by omega) (by omega))
        (fun r hr1 hr2 => hshort r (by omega) (by omega))
        (transition_longSurvival_nonneg sc t s hlong bits) ?_) hlaw
      intro out hout
      exact hfg out ⟨bits, hlt, hout⟩

end NibbleReachableExpectation
