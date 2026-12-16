import NibbleAggregateClosure

open RawNibbleProcess RawNibbleLaw Filter
open CertificateScheduleSetup NibbleConcreteG1G2G3G4Defs NibbleReachableExpectation
open NibbleAggregateClosure
open scoped BigOperators Classical Topology

namespace NibbleFirstFailureUnion

attribute [local irreducible] certifiedSchedule

private theorem expectation_sum {ι : Type*} (I : Finset ι) (sc : Schedule)
    (f : ι → State → ℝ) (t : ℕ) :
    expectationFrom sc (fun s => ∑ i ∈ I, f i s) t 0 initial =
      ∑ i ∈ I, expectationFrom sc (f i) t 0 initial := by
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, zero_mul] using
      SubPoissonMomentClosures.expectationFrom_const_mul sc 0 (fun _ => 1) t 0 initial
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi, expectationFrom_add, ih]

/-- The probability of the first failure of one component, stopped on
the common good prefix of all components. -/
noncomputable def componentMass {ι : Type*} (I : Finset ι) (P : ι → ℕ → State → Prop)
    (n t : ℕ) (i : ι) : ℝ :=
  stoppedFailureMass (certifiedSchedule cutoff0 eta0 n) (fun q u => ∀ j ∈ I, P j q u) (P i) t

theorem stoppedFailureMass_le_finset {ι : Type*} (I : Finset ι) (P : ℕ → State → Prop)
    (tests : ι → ℕ → State → Prop)
    (sc : Schedule) (t : ℕ) (hi : ∀ j, 0 ≤ sc.increment j) (hs : ∀ j v, 0 ≤ sc.shortSurvival j v) :
    let Q (q : ℕ) (s : State) := ∀ i ∈ I, tests i q s
    stoppedFailureMass sc P Q t ≤ ∑ i ∈ I, stoppedFailureMass sc P (tests i) t := by
  intro Q
  unfold stoppedFailureMass
  let f (i : ι) (s : State) : ℝ := if GoodPrefix sc P t s ∧ ¬ tests i (t + 1) s then 1 else 0
  rw [← expectation_sum I sc f (t + 1)]
  apply expectationFrom_le_of_reachable sc _ _ (t + 1) 0 initial (fun j _ _ => hi j)
    (fun j _ _ => hs j) (fun _ => zero_le_one)
  intro s _
  by_cases h : GoodPrefix sc P t s ∧ ¬ Q (t + 1) s
  · have hex : ∃ i ∈ I, ¬ tests i (t + 1) s := by
      by_contra hnone
      apply h.2
      intro i hi'
      by_contra hPi
      exact hnone ⟨i, hi', hPi⟩
    obtain ⟨i, hI, hPi⟩ := hex
    rw [ite_eq_left h, ← show f i s = 1 by simp [f, h.1, hPi]]
    exact Finset.single_le_sum (f := fun j => f j s)
      (fun j _ => by unfold f; split <;> norm_num) hI
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg (fun j _ => by unfold f; split <;> norm_num)

theorem failureMass_le_components {ι : Type*} (I : Finset ι) (P : ι → ℕ → State → Prop)
    (n t : ℕ) (hi : ∀ j, 0 ≤ (certifiedSchedule cutoff0 eta0 n).increment j)
    (hs : ∀ j v, 0 ≤ (certifiedSchedule cutoff0 eta0 n).shortSurvival j v) :
    failureMass n (fun q s => ∀ i ∈ I, P i q s) t ≤ ∑ i ∈ I, componentMass I P n t i := by
  unfold failureMass componentMass
  exact stoppedFailureMass_le_finset I (fun q s => ∀ i ∈ I, P i q s) P
    (certifiedSchedule cutoff0 eta0 n) t hi hs

theorem eventually_sum_failureMass_le {ι : Type*} (I : Finset ι)
    (P : ℕ → ι → ℕ → State → Prop) (b : ι → ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, ∀ i ∈ I,
      (∑ t ∈ Finset.range (NibbleConcreteInstantiation.certifiedRounds eta0 n),
        componentMass I (P n) n t i) ≤ b i n) :
    ∀ᶠ n in atTop, (∑ t ∈ Finset.range (NibbleConcreteInstantiation.certifiedRounds eta0 n),
      failureMass n (fun q s => ∀ i ∈ I, P n i q s) t) ≤ ∑ i ∈ I, b i n := by
  filter_upwards [hb, NibbleConcreteInstantiation.certifiedSchedule_setup cutoff0 eta0] with n hb hs
  refine (Finset.sum_le_sum fun t _ => failureMass_le_components I (P n) n t hs.2.2.1 hs.2.2.2).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum hb

end NibbleFirstFailureUnion
