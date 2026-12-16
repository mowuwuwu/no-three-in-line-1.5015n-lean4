import RawNibbleProcess

/-! Finite transition weights for the §3.2 raw nibble. The law of a round
depends on the old state, including the old compensator. -/

open GridLineSupports RawNibbleProcess
open scoped BigOperators

namespace RawNibbleLaw

def liftBits (F : Finset Point) (bits : F → Bool) (w : Point) : Bool :=
  if h : w ∈ F then bits ⟨w, h⟩ else false

theorem liftBits_at (F : Finset Point) (bits : F → Bool) (w : F) :
    liftBits F bits w.val = bits w := by
  simp [liftBits, w.property]

noncomputable def transition (sc : Schedule) (t : ℕ) (s : State)
    (bits : sc.grid → Bool) : State :=
  advance sc t s (liftBits sc.grid bits)

noncomputable def expectationFrom (sc : Schedule) (terminal : State → ℝ) : ℕ → ℕ → State → ℝ
  | 0, _, s => terminal s
  | n + 1, t, s => ∑ bits : sc.grid → Bool,
    roundLaw sc t s bits * expectationFrom sc terminal n (t + 1) (transition sc t s bits)

/-- The iterated finite law has total mass one for arbitrary state-dependent
transition probabilities given by the schedule. -/
theorem expectationFrom_one (sc : Schedule) (n t : ℕ) (s : State) :
    expectationFrom sc (fun _ => 1) n t s = 1 := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    simp only [expectationFrom, ih, mul_one]
    exact roundLaw_sum sc t s

theorem transition_longSurvival_nonneg (sc : Schedule) (t : ℕ) (s : State)
    (h : ∀ v, 0 ≤ s.longSurvival v) (bits : sc.grid → Bool) (v : Point) :
    0 ≤ (transition sc t s bits).longSurvival v := by
  change 0 ≤ s.longSurvival v * _
  exact mul_nonneg (h v) (Finset.prod_nonneg fun w _ =>
    sub_nonneg.mpr (sampling_le_one sc t s w))

theorem expectationFrom_nonneg (sc : Schedule) (terminal : State → ℝ)
    (hterm : ∀ s, 0 ≤ terminal s) (hinc : ∀ t, 0 ≤ sc.increment t)
    (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (n t : ℕ) (s : State) (hs : ∀ v, 0 ≤ s.longSurvival v) :
    0 ≤ expectationFrom sc terminal n t s := by
  induction n generalizing t s with
  | zero => exact hterm s
  | succ n ih =>
    unfold expectationFrom
    exact Finset.sum_nonneg fun bits _ =>
      mul_nonneg (roundLaw_nonneg sc t s bits (hinc t) (hshort t) hs)
        (ih (t + 1) (transition sc t s bits) (transition_longSurvival_nonneg sc t s hs bits))

/-- A possible terminal state uses only branches of positive round weight. -/
def Reachable (sc : Schedule) : ℕ → ℕ → State → State → Prop
  | 0, _, s, out => out = s
  | n + 1, t, s, out => ∃ bits, 0 < roundLaw sc t s bits ∧
    Reachable sc n (t + 1) (transition sc t s bits) out

theorem reachable_raw_subset_grid (sc : Schedule) (n t : ℕ) (s out : State)
    (hs : s.raw ⊆ sc.grid) (hr : Reachable sc n t s out) :
    out.raw ⊆ sc.grid := by
  classical
  induction n generalizing t s with
  | zero =>
    change out = s at hr
    rwa [hr]
  | succ n ih =>
    obtain ⟨bits, _, hr⟩ := hr
    apply ih (t + 1) (transition sc t s bits) _ hr
    intro v hv
    change v ∈ s.raw ∪ drawn sc t s (liftBits sc.grid bits) at hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hs hv
    · exact ((mem_candidates_iff sc t s v).mp (Finset.mem_filter.mp hv).1).1

theorem reachable_of_positive_expectation (sc : Schedule) (terminal : State → ℝ)
    (hinc : ∀ t, 0 ≤ sc.increment t) (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (n t : ℕ) (s : State) (hs : ∀ v, 0 ≤ s.longSurvival v)
    (hexpect : 0 < expectationFrom sc terminal n t s) :
    ∃ out, Reachable sc n t s out ∧ 0 < terminal out := by
  induction n generalizing t s with
  | zero => exact ⟨s, rfl, hexpect⟩
  | succ n ih =>
    have hsome : ∃ bits : sc.grid → Bool, 0 < roundLaw sc t s bits *
        expectationFrom sc terminal n (t + 1) (transition sc t s bits) := by
      by_contra! hn
      exact (not_lt_of_ge (Finset.sum_nonpos fun bits _ => hn bits)) hexpect
    obtain ⟨bits, hprod⟩ := hsome
    have hweight := roundLaw_nonneg sc t s bits (hinc t) (hshort t) hs
    have hchild := pos_of_mul_pos_right hprod hweight
    obtain ⟨out, hreach, hterm⟩ := ih (t + 1) (transition sc t s bits)
      (transition_longSurvival_nonneg sc t s hs bits) hchild
    exact ⟨out, ⟨bits, pos_of_mul_pos_left hprod hchild.le, hreach⟩, hterm⟩

/-- Membership of an eligible vertex has the prescribed marginal probability.
This is the expectation used when estimating the round cardinality. -/
theorem marginal (sc : Schedule) (t : ℕ) (s : State) (v : Point)
    (hv : v ∈ candidates sc t s) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      (if v ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0)) = sampling sc t s v := by
  classical
  let w : sc.grid := ⟨v, ((mem_candidates_iff sc t s v).mp hv).1⟩
  have hbit (bits : sc.grid → Bool) :
      (if v ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0) =
        PrefixBernoulli.bit (bits w) := by
    have hdraw : v ∈ drawn sc t s (liftBits sc.grid bits) ↔ bits w = true := by
      simp [drawn, hv, show liftBits sc.grid bits v = bits w from liftBits_at sc.grid bits w]
    simp [hdraw, PrefixBernoulli.bit]
  simp only [hbit]
  have h := PrefixBernoulli.kernel_single
    (fun w : sc.grid => sampling sc t s w.val) ∅ (fun _ => false) w
  simpa [roundLaw, PrefixBernoulli.kernel, PrefixBernoulli.coordinate, PrefixBernoulli.mean,
    PrefixBernoulli.law, w] using h

theorem expectedDrawCount (sc : Schedule) (t : ℕ) (s : State) :
    (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
      ((drawn sc t s (liftBits sc.grid bits)).card : ℝ)) =
      ∑ v ∈ candidates sc t s, sampling sc t s v := by
  classical
  have hcard (bits : sc.grid → Bool) :
      ((drawn sc t s (liftBits sc.grid bits)).card : ℝ) =
        ∑ v ∈ candidates sc t s, if v ∈ drawn sc t s (liftBits sc.grid bits) then (1 : ℝ) else 0 := by
    have hfilter : (candidates sc t s).filter
        (fun v => v ∈ drawn sc t s (liftBits sc.grid bits)) = drawn sc t s (liftBits sc.grid bits) := by
      ext v
      simp [drawn, and_assoc]
    rw [Finset.sum_boole, hfilter]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v hv => marginal sc t s v hv

end RawNibbleLaw
