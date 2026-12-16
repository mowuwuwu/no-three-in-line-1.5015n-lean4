import RawNibbleLaw
import FiniteFreedman

/-! First-failure accounting for the actual finite-round law. Once the
conditional failure budgets for G1–G4 have been proved on reachable good
states, this lemma accumulates them up to the first failure. -/

open RawNibbleProcess RawNibbleLaw
open scoped BigOperators

namespace NibbleGlobalStop

open scoped Classical

theorem reachable_step (sc : Schedule) (k t : ℕ) (s u : State)
    (hu : Reachable sc k t s u) (bits : sc.grid → Bool) (hbits : 0 < roundLaw sc (t + k) u bits) :
    Reachable sc (k + 1) t s (transition sc (t + k) u bits) := by
  induction k generalizing t s with
  | zero =>
    change u = s at hu
    subst u
    exact ⟨bits, by simpa using hbits, rfl⟩
  | succ k ih =>
    obtain ⟨head, hhead, htail⟩ := hu
    refine ⟨head, hhead, ?_⟩
    have ht : t + (k + 1) = (t + 1) + k := by omega
    rw [ht]
    apply ih
    · exact htail
    · simpa only [← ht] using hbits

def budget (failure : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, t => failure t + budget failure n (t + 1)

theorem budget_nonneg (failure : ℕ → ℝ) (hε : ∀ t, 0 ≤ failure t) (n t : ℕ) :
    0 ≤ budget failure n t := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (hε t) (ih (t + 1))

private theorem hitting_eq_one_of_hit {State Branch : Type*} [Fintype Branch]
    (weight : ℕ → State → Branch → ℝ) (next : ℕ → State → Branch → State)
    (hit : ℕ → State → Prop) (n t : ℕ) (s : State) (hs : hit t s) :
    FiniteFreedman.hittingProbability weight next hit n t s = 1 := by
  classical
  cases n with
  | zero => simp [FiniteFreedman.hittingProbability_zero, hs]
  | succ n => simp [FiniteFreedman.hittingProbability_succ, hs]

set_option maxHeartbeats 1200000 in
/-- Sum the conditional one-round failure bounds. Hypotheses involving
invariants are restricted to states reachable with positive weight. -/
theorem first_failure_le_budget (sc : Schedule) (good : ℕ → State → Prop)
    (failure : ℕ → ℝ) (hε : ∀ t, 0 ≤ failure t)
    (hinc : ∀ t, 0 ≤ sc.increment t) (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (hstep : ∀ t s, Reachable sc t 0 initial s → good t s →
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if good (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) ≤ failure t)
    (n t : ℕ) (s : State) (hreach : Reachable sc t 0 initial s)
    (hs : ∀ v, 0 ≤ s.longSurvival v) (hgood : good t s) :
    FiniteFreedman.hittingProbability (roundLaw sc) (transition sc)
      (fun j u => ¬ good j u) n t s ≤ budget failure n t := by
  classical
  induction n generalizing t s with
  | zero => simp [FiniteFreedman.hittingProbability_zero, budget, hgood]
  | succ n ih =>
    rw [FiniteFreedman.hittingProbability_succ, if_neg (not_not_intro hgood), budget]
    let tail := budget failure n (t + 1)
    have htail : 0 ≤ tail := budget_nonneg failure hε n (t + 1)
    calc
      _ ≤ ∑ bits : sc.grid → Bool, roundLaw sc t s bits *
          ((if good (t + 1) (transition sc t s bits) then (0 : ℝ) else 1) + tail) := by
        apply Finset.sum_le_sum
        intro bits _
        have hnonneg := roundLaw_nonneg sc t s bits (hinc t) (hshort t) hs
        by_cases hz : roundLaw sc t s bits = 0
        · simp [hz]
        · apply mul_le_mul_of_nonneg_left _ hnonneg
          by_cases hnext : good (t + 1) (transition sc t s bits)
          · have hpos := lt_of_le_of_ne hnonneg (Ne.symm hz)
            have hreach' : Reachable sc (t + 1) 0 initial (transition sc t s bits) := by
              simpa using reachable_step sc t 0 initial s hreach bits (by simpa using hpos)
            simpa [hnext, tail] using ih (t + 1) (transition sc t s bits) hreach'
              (transition_longSurvival_nonneg sc t s hs bits) hnext
          · change FiniteFreedman.hittingProbability (roundLaw sc) (transition sc)
              (fun j u => ¬good j u) n (t + 1) (transition sc t s bits) ≤ _
            rw [hitting_eq_one_of_hit _ _ (fun j u => ¬good j u) _ _ _ hnext, if_neg hnext]
            exact le_add_of_nonneg_right htail
      _ = (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
            (if good (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) + tail := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, roundLaw_sum, one_mul]
      _ ≤ _ := add_le_add (hstep t s hreach hgood) le_rfl

theorem terminal_good_add_hitting_ge_one (sc : Schedule) (good : ℕ → State → Prop)
    (hinc : ∀ t, 0 ≤ sc.increment t) (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (n t : ℕ) (s : State) (hs : ∀ v, 0 ≤ s.longSurvival v) :
    1 ≤ expectationFrom sc (fun out => if good (t + n) out then (1 : ℝ) else 0) n t s +
      FiniteFreedman.hittingProbability (roundLaw sc) (transition sc)
        (fun j u => ¬ good j u) n t s := by
  induction n generalizing t s with
  | zero =>
    by_cases h : good t s <;> simp [expectationFrom, FiniteFreedman.hittingProbability_zero, h]
  | succ n ih =>
    let terminal : State → ℝ := fun out => if good (t + (n + 1)) out then 1 else 0
    change 1 ≤ expectationFrom sc terminal (n + 1) t s + _
    by_cases h : good t s
    · rw [FiniteFreedman.hittingProbability_succ, if_neg (not_not_intro h)]
      simp only [expectationFrom, FiniteFreedman.mean, ← Finset.sum_add_distrib, ← mul_add]
      calc
        1 = ∑ b : sc.grid → Bool, roundLaw sc t s b * 1 := by simp [roundLaw_sum]
        _ ≤ _ := Finset.sum_le_sum fun bits _ => by
          apply mul_le_mul_of_nonneg_left _ (roundLaw_nonneg sc t s bits (hinc t) (hshort t) hs)
          have ht : t + (n + 1) = (t + 1) + n := by omega
          simpa only [terminal, ht] using ih (t + 1) (transition sc t s bits)
            (transition_longSurvival_nonneg sc t s hs bits)
    · rw [hitting_eq_one_of_hit _ _ (fun j u => ¬good j u) _ _ _ h]
      apply le_add_of_nonneg_left
      refine expectationFrom_nonneg sc terminal ?_ hinc hshort _ _ _ hs
      intro out
      unfold terminal
      split <;> norm_num

theorem initial_terminal_good_ge_one_sub_budget (sc : Schedule) (good : ℕ → State → Prop)
    (failure : ℕ → ℝ) (hε : ∀ t, 0 ≤ failure t)
    (hinc : ∀ t, 0 ≤ sc.increment t) (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (hstep : ∀ t s, Reachable sc t 0 initial s → good t s →
      (∑ bits : sc.grid → Bool, roundLaw sc t s bits *
        (if good (t + 1) (transition sc t s bits) then (0 : ℝ) else 1)) ≤ failure t)
    (R : ℕ) (hgood : good 0 initial) :
    1 - budget failure R 0 ≤
      expectationFrom sc (fun out => if good R out then (1 : ℝ) else 0) R 0 initial := by
  have hinit : ∀ v, 0 ≤ initial.longSurvival v := fun _ => zero_le_one
  have hreach : Reachable sc 0 0 initial initial := rfl
  have hhit := first_failure_le_budget sc good failure hε hinc hshort hstep R 0 initial hreach
    hinit hgood
  have hterm := terminal_good_add_hitting_ge_one sc good hinc hshort R 0 initial hinit
  rw [Nat.zero_add] at hterm
  linarith

end NibbleGlobalStop
