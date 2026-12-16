import BernoulliDoobExposure
import FiniteFreedman
import StoppedPrefix

/-! The Bernoulli exposure process for one round of Lemma 4.0, with an
arbitrary predictable activity flag and a globally bounded one-bit score. -/

open PrefixBernoulli BernoulliDoobExposure
open scoped BigOperators

namespace DoobRoundFreedman

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
def zeroFill (revealed : Finset ι) (values : ι → Bool) (i : ι) : Bool :=
  if i ∈ revealed then values i else false

def badProbability (p : ι → ℝ) (revealed : Finset ι) (values : ι → Bool)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] : ℝ :=
  expectation p revealed values (fun x => if tight x then 0 else 1)

def trigger (p : ι → ℝ) (revealed : Finset ι) (values : ι → Bool)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] (threshold : ℝ) : Prop :=
  ¬ tight (zeroFill revealed values) ∨ threshold < badProbability p revealed values tight

/-- Recheck the first-stop condition using only the bits known at each
earlier time. The current bit has not been exposed at time `t`. -/
noncomputable def activeBefore (p : ι → ℝ) (revealed : ℕ → Finset ι)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] (threshold : ℝ)
    (t : ℕ) (values : ι → Bool) : Bool := by
  classical
  exact decide (∀ k ∈ Finset.range (t + 1), ¬ trigger p (revealed k) values tight threshold)

theorem activeBefore_iff (p : ι → ℝ) (revealed : ℕ → Finset ι)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] (threshold : ℝ)
    (values : ι → Bool) {t N : ℕ} (ht : t < N) :
    activeBefore p revealed tight threshold t values = true ↔
      t < StoppedPrefix.stopIndex N (fun k => trigger p (revealed k) values tight threshold) := by
  classical
  simp only [activeBefore, decide_eq_true_eq]
  let test k := trigger p (revealed k) values tight threshold
  change (∀ k ∈ Finset.range (t + 1), ¬ test k) ↔
    t < StoppedPrefix.stopIndex N test
  constructor
  · intro h
    rcases StoppedPrefix.stopIndex_spec N test with hN | hhit
    · rwa [hN]
    · by_contra! hk
      exact h _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hhit.2
  · intro h k hk
    exact StoppedPrefix.before_stop
      ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans_lt h)

theorem activeBefore_predictable (p : ι → ℝ) (revealed : ℕ → Finset ι)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] (threshold : ℝ)
    (hmono : Monotone revealed) (t : ℕ) {a b : ι → Bool}
    (hab : ∀ i ∈ revealed t, a i = b i) :
    activeBefore p revealed tight threshold t a = activeBefore p revealed tight threshold t b := by
  classical
  have htrigger (k : ℕ) (hk : k ∈ Finset.range (t + 1)) :
      trigger p (revealed k) a tight threshold ↔ trigger p (revealed k) b tight threshold := by
    have hab' i (hi : i ∈ revealed k) := hab i (hmono (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hi)
    have hmask : zeroFill (revealed k) a = zeroFill (revealed k) b := by
      funext i
      by_cases hi : i ∈ revealed k
      · simp [zeroFill, hi, hab' i hi]
      · simp [zeroFill, hi]
    unfold trigger badProbability
    rw [hmask, expectation_congr p _ hab']
  have htest : (∀ k ∈ Finset.range (t + 1), ¬ trigger p (revealed k) a tight threshold) ↔
      (∀ k ∈ Finset.range (t + 1), ¬ trigger p (revealed k) b tight threshold) :=
    ⟨fun h k hk => mt (htrigger k hk).mpr (h k hk),
      fun h k hk => mt (htrigger k hk).mp (h k hk)⟩
  have heq : (activeBefore p revealed tight threshold t a = true) ↔
      (activeBefore p revealed tight threshold t b = true) := by
    simpa only [activeBefore, decide_eq_true_eq] using htest
  cases ha : activeBefore p revealed tight threshold t a <;>
    cases hb : activeBefore p revealed tight threshold t b <;> simp_all

theorem badProbability_le_of_active (p : ι → ℝ) (revealed : ℕ → Finset ι)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] (threshold : ℝ)
    (t : ℕ) (a : ι → Bool) (ha : activeBefore p revealed tight threshold t a = true) :
    badProbability p (revealed t) a tight ≤ threshold := by
  classical
  simp only [activeBefore, decide_eq_true_eq] at ha
  exact le_of_not_gt fun hbad => ha t (Finset.mem_range.mpr (Nat.lt_succ_self t)) (Or.inr hbad)

/-- The predictable correction in Lemma 4.0(3) on an exposure that is taken. -/
theorem active_gap_bound (p : ι → ℝ) (revealed : ℕ → Finset ι)
    (tight good : (ι → Bool) → Prop) [DecidablePred tight] [DecidablePred good]
    (threshold : ℝ) (t : ℕ) (a : ι → Bool)
    (ha : activeBefore p revealed tight threshold t a = true)
    (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) {i : ι} (hi : i ∉ revealed t)
    (score cost : (ι → Bool) → ℝ) (base M : ℝ)
    (hbase : 0 ≤ base) (hM : 0 ≤ M) (hcost : ∀ x, 0 ≤ cost x) (hsub : ∀ x, tight x → good x)
    (hflip : ∀ x, |score (Function.update x i true) - score (Function.update x i false)| ≤ M)
    (htight : ∀ x, tight x →
      |score (Function.update x i true) - score (Function.update x i false)| ≤ base + cost x) :
    |gap p (revealed t) a i score| ≤
      base + expectation p (revealed t) a (fun x => if good x then cost x else 0) + M * threshold :=
  (gap_le_with_bad_event p (revealed t) a h0 h1 hi score cost good tight
    base M hbase hcost hsub hflip htight).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (badProbability_le_of_active p revealed tight threshold t a ha) hM) _)

structure State (ι : Type*) where
  values : ι → Bool
  total : ℝ
  variation : ℝ

def initial : State ι := ⟨fun _ => false, 0, 0⟩

def branchWeight (p : ι → ℝ) (revealed : ℕ → Finset ι)
    (t : ℕ) (s : State ι) (x : ι → Bool) : ℝ :=
  kernel p (revealed t) s.values x

def advance (p : ι → ℝ) (revealed : ℕ → Finset ι) (next : ℕ → ι)
    (active : ℕ → (ι → Bool) → Bool) (score : (ι → Bool) → ℝ)
    (t : ℕ) (s : State ι) (sample : ι → Bool) : State ι :=
  let i := next t
  let gapAtState := gap p (revealed t) s.values i score
  let take := active t s.values
  ⟨Function.update s.values i (sample i),
    s.total + BernoulliVariance.increment take (p i) gapAtState (sample i),
    s.variation + (if take then p i * (1 - p i) * gapAtState ^ 2 else 0)⟩

/-- A fresh bit is the only random input to each increment. Past assignments
determine the activity flag, the one-bit coefficient and the variance increment. -/
theorem bounded_exposure_process (p : ι → ℝ) (revealed : ℕ → Finset ι) (next : ℕ → ι)
    (active : ℕ → (ι → Bool) → Bool) (score : (ι → Bool) → ℝ)
    (N : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hfresh : ∀ t < N, next t ∉ revealed t)
    (hflip : ∀ i x, |score (Function.update x i true) - score (Function.update x i false)| ≤ M) :
    FiniteFreedman.BoundedProcess (branchWeight p revealed) (advance p revealed next active score)
      (fun _ s => s.total) (fun _ s => s.variation) N M := by
  have hgap (t : ℕ) (ht : t < N) (s : State ι) :
      |gap p (revealed t) s.values (next t) score| ≤ M :=
    gap_le_of_flip_le p (revealed t) s.values h0 h1 (hfresh t ht) score M (hflip (next t))
  refine FiniteFreedman.boundedProcess_prefixBernoulli (State := State ι) (Coordinate := ι)
    (fun _ _ => p) (fun t _ => revealed t) (fun _ s => s.values)
    (fun t _ => next t) (fun t s => active t s.values)
    (fun t s => gap p (revealed t) s.values (next t) score)
    (advance p revealed next active score) (fun _ s => s.total) (fun _ s => s.variation)
    N M hM (fun _ _ _ => h0) (fun _ _ _ => h1)
    (fun t ht _ => hfresh t ht) hgap ?_ ?_
  · intro t ht s x
    rfl
  · intro t ht s x
    rfl

/-- Two-sided first crossing within a single round. The event includes a
predictable-variation cap, which can later be supplied by the path budget. -/
theorem two_sided_exposure_bound (p : ι → ℝ) (revealed : ℕ → Finset ι) (next : ℕ → ι)
    (active : ℕ → (ι → Bool) → Bool) (score : (ι → Bool) → ℝ)
    (N : ℕ) {M boundary V : ℝ} (hM : 0 < M) (hboundary : 0 < boundary) (hV : 0 < V)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hfresh : ∀ t < N, next t ∉ revealed t)
    (hflip : ∀ i x, |score (Function.update x i true) - score (Function.update x i false)| ≤ M) :
    FiniteFreedman.hittingProbability (branchWeight p revealed) (advance p revealed next active score)
      (fun _ s => boundary ≤ |s.total| ∧ s.variation ≤ V) N 0 initial ≤
      2 * Real.exp (-(min (boundary ^ 2 / V) (boundary / M)) / 4) := by
  have hhit :
      (fun (_ : ℕ) (s : State ι) => boundary ≤ |s.total| ∧ s.variation ≤ V) =
      (fun _ s => (boundary ≤ s.total ∧ s.variation ≤ V) ∨
        (boundary ≤ -s.total ∧ s.variation ≤ V)) := by
    funext t s
    apply propext
    by_cases hs : 0 ≤ s.total
    · rw [abs_of_nonneg hs]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · exact ⟨by linarith [h.1], h.2⟩
    · rw [abs_of_nonpos (le_of_not_ge hs)]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exact ⟨by linarith [h.1], h.2⟩
        · exact h
  rw [hhit]
  exact FiniteFreedman.freedman_two_sided
    (bounded_exposure_process p revealed next active score N M hM.le h0 h1 hfresh hflip)
    rfl rfl hboundary hV hM

/-- Freedman's bound for the specific predictable stopping rule from the
manuscript, with the two stop tests evaluated on the pre-exposure state. -/
theorem two_sided_stopped_bound (p : ι → ℝ) (revealed : ℕ → Finset ι) (next : ℕ → ι)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] (threshold : ℝ) (score : (ι → Bool) → ℝ)
    (N : ℕ) {M boundary V : ℝ} (hM : 0 < M) (hboundary : 0 < boundary) (hV : 0 < V)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hfresh : ∀ t < N, next t ∉ revealed t)
    (hflip : ∀ i x, |score (Function.update x i true) - score (Function.update x i false)| ≤ M) :
    FiniteFreedman.hittingProbability (branchWeight p revealed)
      (advance p revealed next (activeBefore p revealed tight threshold) score)
      (fun _ s => boundary ≤ |s.total| ∧ s.variation ≤ V) N 0 initial ≤
      2 * Real.exp (-(min (boundary ^ 2 / V) (boundary / M)) / 4) :=
  two_sided_exposure_bound p revealed next _ score N hM hboundary hV h0 h1 hfresh hflip

end DoobRoundFreedman
