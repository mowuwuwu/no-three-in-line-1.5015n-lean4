import NibbleGammaSystem
import DoobWeightedVariation

open RawNibbleProcess RawNibbleLaw NibbleGammaSystem BernoulliDoobExposure
open scoped BigOperators

namespace NibbleBitExposure

/-- Round-start states carry the invariant required for the Bernoulli law. -/
structure ExposureState (sc : Schedule) where
  state : State
  nonneg : ∀ v, 0 ≤ state.longSurvival v
  bits : sc.grid → Bool
  value : ℝ
  variation : ℝ

def initialExposure (sc : Schedule) : ExposureState sc :=
  ⟨initial, fun _ => zero_le_one, fun _ => false, 0, 0⟩

def revealed {sc : Schedule} {k : ℕ} (order : Fin k ≃ sc.grid) (t : ℕ) : Finset sc.grid :=
  Finset.univ.filter fun i => (order.symm i).val < t % k

def coordinate {sc : Schedule} {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k) (t : ℕ) : sc.grid :=
  order ⟨t % k, Nat.mod_lt t hk⟩

theorem coordinate_fresh {sc : Schedule} {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k) (t : ℕ) :
    coordinate order hk t ∉ revealed order t := by
  simp [revealed, coordinate]

noncomputable def bitLaw (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid)
    (t : ℕ) (st : ExposureState sc) : (sc.grid → Bool) → ℝ :=
  PrefixBernoulli.kernel (roundProbs sc (t / k) st.state) (revealed order t) st.bits

noncomputable def bitAdvance (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (t : ℕ) (st : ExposureState sc) (sample : sc.grid → Bool) : ExposureState sc :=
  let i := coordinate order hk t
  let p := roundProbs sc (t / k) st.state
  let g := gap p (revealed order t) st.bits i (score (t / k) st.state)
  let take := active t st
  let bits := Function.update st.bits i (sample i)
  let nextState : { s : State // ∀ v, 0 ≤ s.longSurvival v } :=
    if t % k + 1 = k then
      ⟨transition sc (t / k) st.state bits, transition_longSurvival_nonneg sc _ st.state st.nonneg bits⟩
    else ⟨st.state, st.nonneg⟩
  ⟨nextState.val, nextState.property, bits,
    st.value + BernoulliVariance.increment take (p i) g (sample i),
    st.variation + (if take then p i * (1 - p i) * g ^ 2 else 0)⟩

/-- The actual adaptive sampling law, exposed one coordinate at a time.
The variance is the sum of conditional one-bit variances. -/
theorem bitExposure_bounded (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (N : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (hflip : ∀ r s i x, |score r s (Function.update x i true) -
      score r s (Function.update x i false)| ≤ M) :
    FiniteFreedman.BoundedProcess (bitLaw sc order) (bitAdvance sc order hk active score)
      (fun _ st => st.value) (fun _ st => st.variation) N M := by
  let p (t : ℕ) (st : ExposureState sc) := roundProbs sc (t / k) st.state
  refine FiniteFreedman.boundedProcess_prefixBernoulli p (fun t _ => revealed order t)
    (fun _ st => st.bits) (fun t _ => coordinate order hk t) active
    (fun t st => gap (p t st) (revealed order t) st.bits (coordinate order hk t) (score (t / k) st.state))
    (bitAdvance sc order hk active score) (fun _ st => st.value) (fun _ st => st.variation) N M hM
    (fun t _ st => roundProbs_nonneg sc (t / k) st.state (hinc _) (hshort _) st.nonneg)
    (fun t _ st => roundProbs_le_one sc (t / k) st.state)
    (fun t _ _ => coordinate_fresh order hk t) ?_ ?_ ?_
  · intro t _ st
    exact gap_le_of_flip_le (p t st) _ _
      (roundProbs_nonneg sc (t / k) st.state (hinc _) (hshort _) st.nonneg)
      (roundProbs_le_one sc (t / k) st.state) (coordinate_fresh order hk t)
      _ M (hflip _ _ _)
  · intro t _ st x
    rfl
  · intro t _ st x
    rfl

end NibbleBitExposure
