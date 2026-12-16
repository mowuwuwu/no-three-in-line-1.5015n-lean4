import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs

open scoped BigOperators

namespace StoppedPrefix

/-- With zero-based coordinate indices, this is the input before inspecting
coordinate `k`, with every unexposed bit replaced by zero. -/
def exposed (bits : ℕ → Bool) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun j => bits j = true)

theorem exposed_mono (bits : ℕ → Bool) : Monotone (exposed bits) := by
  intro i j hij x hx
  have hx' := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hx'.1).trans_le hij), hx'.2⟩

theorem not_mem_exposed (bits : ℕ → Bool) (k : ℕ) : k ∉ exposed bits k := by
  simp [exposed]

theorem exposed_succ (bits : ℕ → Bool) (k : ℕ) :
    exposed bits (k + 1) = if bits k = true then insert k (exposed bits k) else exposed bits k := by
  unfold exposed
  rw [Finset.range_add_one, Finset.filter_insert]

/-- A trigger is tested against the prefix and its conditional bad probability,
before the current coordinate is exposed. -/
def Trigger (bits : ℕ → Bool) (tight : Finset ℕ → Prop)
    (badProbability : ℕ → Finset ℕ → ℝ) (threshold : ℝ) (k : ℕ) : Prop :=
  ¬ tight (exposed bits k) ∨ threshold < badProbability k (exposed bits k)

/-- The first trigger among coordinates 0 through N - 1, with sentinel N. -/
noncomputable def stopIndex (N : ℕ) (trigger : ℕ → Prop) : ℕ := by
  classical
  exact Nat.find (show ∃ k, k = N ∨ (k < N ∧ trigger k) from ⟨N, Or.inl rfl⟩)

theorem stopIndex_spec (N : ℕ) (trigger : ℕ → Prop) :
    stopIndex N trigger = N ∨
    (stopIndex N trigger < N ∧ trigger (stopIndex N trigger)) := by
  classical
  exact Nat.find_spec (show ∃ k, k = N ∨ (k < N ∧ trigger k) from ⟨N, Or.inl rfl⟩)

theorem stopIndex_le (N : ℕ) (trigger : ℕ → Prop) : stopIndex N trigger ≤ N := by
  rcases stopIndex_spec N trigger with h | h
  · exact h.le
  · exact h.1.le

theorem before_stop {N k : ℕ} {trigger : ℕ → Prop}
    (hk : k < stopIndex N trigger) : ¬ trigger k := by
  classical
  have h := Nat.find_min
    (show ∃ j, j = N ∨ (j < N ∧ trigger j) from ⟨N, Or.inl rfl⟩) hk
  exact fun htrigger => h (Or.inr ⟨hk.trans_le (stopIndex_le N trigger), htrigger⟩)

theorem stopIndex_eq_zero_of_trigger {N : ℕ} {trigger : ℕ → Prop}
    (htrigger : trigger 0) : stopIndex N trigger = 0 := by
  by_contra h
  exact before_stop (Nat.pos_of_ne_zero h) htrigger

theorem stopIndex_eq_end_iff (N : ℕ) (trigger : ℕ → Prop) :
    stopIndex N trigger = N ↔ ∀ k < N, ¬ trigger k := by
  constructor
  · intro h k hk
    exact before_stop (h ▸ hk)
  · intro h
    rcases stopIndex_spec N trigger with heq | htrigger
    · exact heq
    · exact (h _ htrigger.1 htrigger.2).elim

/-- The full exposed set belongs to the good event. Every prefix actually
used in an increment is tightened-good, has conditional bad probability
under the threshold, and belongs to that common exposed set. -/
theorem common_exposed_good
    (N : ℕ) (bits : ℕ → Bool) (tight good : Finset ℕ → Prop)
    (badProbability : ℕ → Finset ℕ → ℝ) (threshold : ℝ)
    (hdown : ∀ {s t}, s ⊆ t → good t → good s)
    (hgood : ∃ s, good s)
    (hsub : ∀ s, tight s → good s)
    (hadd : ∀ s k, tight s → k ∉ s → good (insert k s)) :
    let sigma := stopIndex N (Trigger bits tight badProbability threshold)
    good (exposed bits sigma) ∧
      ∀ k < sigma, tight (exposed bits k) ∧
        badProbability k (exposed bits k) ≤ threshold ∧
        exposed bits k ⊆ exposed bits sigma := by
  classical
  dsimp only
  let sigma := stopIndex N (Trigger bits tight badProbability threshold)
  change good (exposed bits sigma) ∧ ∀ k < sigma, _
  have hbefore k (hk : k < sigma) :
      tight (exposed bits k) ∧ badProbability k (exposed bits k) ≤ threshold := by
    have h := before_stop hk
    simp only [Trigger, not_or, not_not, not_lt] at h
    exact h
  refine ⟨?_, fun k hk => ⟨(hbefore k hk).1, (hbefore k hk).2, exposed_mono bits hk.le⟩⟩
  cases hsigma : sigma with
  | zero =>
    obtain ⟨s, hs⟩ := hgood
    rw [show exposed bits 0 = ∅ by simp [exposed]]
    exact hdown (Finset.empty_subset s) hs
  | succ k =>
    have ht := (hbefore k (hsigma ▸ Nat.lt_succ_self k)).1
    rw [exposed_succ]
    split_ifs
    · exact hadd _ _ ht (not_mem_exposed bits k)
    · exact hsub _ ht


/-- A total-mass-one finite law and bad mass below one give a tightened-good
realization, including when the observed path stops at its first coordinate. -/
theorem tight_nonempty_of_badMass_lt_one {State : Type*}
    (states : Finset State) (mass : State → ℝ) (input : State → Finset ℕ)
    (tight : Finset ℕ → Prop) [DecidablePred tight]
    (hnorm : ∑ s ∈ states, mass s = 1)
    (hbad : ∑ s ∈ states.filter (fun s => ¬ tight (input s)), mass s < 1) :
    ∃ s ∈ states, tight (input s) := by
  by_contra! hnone
  have hfilter : states.filter (fun s => ¬ tight (input s)) = states := by
    ext s
    simp only [Finset.mem_filter]
    exact ⟨And.left, fun hs => ⟨hs, hnone s hs⟩⟩
  rw [hfilter, hnorm] at hbad
  exact (lt_irrefl _ hbad)

/-- The common-prefix theorem with nonemptiness proved from the probability
bound in Lemma 4.0. The finite sample space can be the full Bernoulli cube. -/
theorem common_exposed_good_of_badMass_lt_one {State : Type*}
    (states : Finset State) (mass : State → ℝ) (input : State → Finset ℕ)
    (N : ℕ) (bits : ℕ → Bool) (tight good : Finset ℕ → Prop) [DecidablePred tight]
    (badProbability : ℕ → Finset ℕ → ℝ) (threshold : ℝ)
    (hnorm : ∑ s ∈ states, mass s = 1)
    (hbad : ∑ s ∈ states.filter (fun s => ¬ tight (input s)), mass s < 1)
    (hdown : ∀ {s t}, s ⊆ t → good t → good s)
    (hsub : ∀ s, tight s → good s)
    (hadd : ∀ s k, tight s → k ∉ s → good (insert k s)) :
    let sigma := stopIndex N (Trigger bits tight badProbability threshold)
    good (exposed bits sigma) ∧
      ∀ k < sigma, tight (exposed bits k) ∧
        badProbability k (exposed bits k) ≤ threshold ∧
        exposed bits k ⊆ exposed bits sigma := by
  obtain ⟨s, _, hs⟩ := tight_nonempty_of_badMass_lt_one states mass input tight hnorm hbad
  exact common_exposed_good N bits tight good badProbability threshold hdown
    ⟨input s, hsub _ hs⟩ hsub hadd

end StoppedPrefix
