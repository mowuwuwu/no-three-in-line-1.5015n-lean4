import NibbleP1Assembly
import NibbleP0MassBridge
import NibbleCertifiedG4LongP1Closure

/-! Union of all fourteen first-failure bounds. This file is independent of
the construction of the P0 martingale: both its bound and its limit remain
explicit inputs until that construction is imported by the final wrapper.
The four geometric estimates share one and the same wavefront assumption. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000

open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibbleAggregateClosure NibbleAggregatePlanClosure NibbleFirstFailureUnion
open NibbleCertifiedActiveCountClosure NibbleCertifiedG4LongP1Closure
open NibbleCqClosure NibbleG3shortAssembly NibbleG3Assembly NibbleQlongAssembly
open NibbleDlongAssembly NibbleP1Assembly NibbleP0MassBridge
open CertificateConcretePrefixAlpha Filter
open scoped BigOperators Classical Topology

namespace NibbleBadAssembly

attribute [local irreducible] certifiedSchedule

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

/-- Intersect finitely many eventual estimates without expanding a concrete
index set or choosing separate thresholds by hand. -/
theorem eventually_uniform_finset {ι : Type*} (I : Finset ι) (Q : ι → ℕ → Prop)
    (h : ∀ i, ∀ᶠ n in atTop, Q i n) :
    ∀ᶠ n in atTop, ∀ i ∈ I, Q i n := by
  induction I using Finset.induction_on with
  | empty => exact Eventually.of_forall (by simp)
  | insert i I hi ih =>
    filter_upwards [h i, ih] with n hn hI j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hn
    · exact hI j hj'

theorem tends_to_zero_finset {ι : Type*} (I : Finset ι) (b : ι → ℕ → ℝ)
    (h : ∀ i, Tendsto (b i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ I, b i n) atTop (𝓝 0) := by
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    simpa only [add_zero] using (h i).add ih

/-- The precise all-rounds numerical interface needed from the P0 path proof. -/
def CountBound (b : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∑ t ∈ Finset.range (R₀ n),
      stoppedFailureMass (certifiedSchedule cutoff0 eta0 n) (P n) (p0Count n) t) ≤ b n

/-- No geometric hypothesis is needed for this reduction. -/
theorem p0_sum_reduction {b : ℕ → ℝ} (h : CountBound b) :
    ∀ᶠ n : ℕ in atTop,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.p0) ≤
        b n + ∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g4 := by
  unfold CountBound at h
  filter_upwards [h, p0_componentMass_le_p0Count_add_g4] with n hc hr
  have hsum := Finset.sum_le_sum (s := Finset.range (R₀ n)) (fun t _ => hr t)
  rw [Finset.sum_add_distrib] at hsum
  exact hsum.trans (add_le_add hc le_rfl)

/-- The two existential remainder constants are chosen from previously
proved estimates; they are not additional numerical assumptions. -/
noncomputable def componentBound (H : SourceWavefrontBounds) (b : ℕ → ℝ) :
    Comp → ℕ → ℝ
  | .g1a => fun n => bG2 n + bG1aRem (g1a_componentMass_sum_le H).choose n
  | .g1b => bG1b
  | .dmed => bDmed
  | .g2 => bG2
  | .g2line => fun n => bG2 n + bG2LineRem (g2line_componentMass_sum_le H).choose n
  | .g3 => bG3
  | .g3short => bG3short
  | .g4 => bG4
  | .yov => bYov
  | .dlong => bDlong
  | .qlong => bQlong
  | .cq => bCq
  | .p0 => fun n => b n + bG4 n
  | .p1 => bP1

theorem componentBound_tendsto_zero (H : SourceWavefrontBounds) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (i : Comp) :
    Tendsto (componentBound H b i) atTop (𝓝 0) := by
  cases i with
  | g1a =>
    have he := (g1a_componentMass_sum_le H).choose_spec.1
    simpa only [componentBound, add_zero] using
      bG2_tendsto_zero.add (bG1aRem_tendsto_zero _ he)
  | g1b => exact bG1b_tendsto_zero
  | dmed => exact bDmed_tendsto_zero
  | g2 => exact bG2_tendsto_zero
  | g2line =>
    have he := (g2line_componentMass_sum_le H).choose_spec.1
    simpa only [componentBound, add_zero] using
      bG2_tendsto_zero.add (bG2LineRem_tendsto_zero _ he)
  | g3 => exact bG3_tendsto_zero
  | g3short => exact bG3short_tendsto_zero
  | g4 => exact bG4_tendsto_zero
  | yov => exact bYov_tendsto_zero
  | dlong => exact bDlong_tendsto_zero
  | qlong => exact bQlong_tendsto_zero
  | cq => exact bCq_tendsto_zero
  | p0 => simpa only [componentBound, add_zero] using hb.add bG4_tendsto_zero
  | p1 => exact bP1_tendsto_zero

theorem component_sum_le (H : SourceWavefrontBounds) {b : ℕ → ℝ}
    (h : CountBound b) (i : Comp) :
    ∀ᶠ n : ℕ in atTop,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t i) ≤
        componentBound H b i n := by
  cases i with
  | g1a => exact (g1a_componentMass_sum_le H).choose_spec.2
  | g1b => exact g1b_componentMass_sum_le
  | dmed => exact dmed_componentMass_sum_le
  | g2 => exact g2_componentMass_sum_le H
  | g2line => exact (g2line_componentMass_sum_le H).choose_spec.2
  | g3 => exact g3_componentMass_sum_le
  | g3short => exact g3short_componentMass_sum_le
  | g4 => exact g4_componentMass_sum_le H
  | yov => exact yov_componentMass_sum_le
  | dlong => exact dlong_componentMass_sum_le
  | qlong => exact qlong_componentMass_sum_le
  | cq => exact cq_componentMass_sum_le
  | p0 =>
    filter_upwards [p0_sum_reduction h, g4_componentMass_sum_le H] with n hr hg
    exact hr.trans (add_le_add le_rfl hg)
  | p1 => exact p1_componentMass_sum_le

noncomputable def bBad (H : SourceWavefrontBounds) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ compSet, componentBound H b i n

theorem bBad_tendsto_zero (H : SourceWavefrontBounds) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto (bBad H b) atTop (𝓝 0) :=
  tends_to_zero_finset compSet (componentBound H b) (componentBound_tendsto_zero H hb)

theorem all_component_sums_le (H : SourceWavefrontBounds) {b : ℕ → ℝ}
    (h : CountBound b) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ compSet,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t i) ≤
        componentBound H b i n :=
  eventually_uniform_finset compSet
    (fun i n => (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t i) ≤
        componentBound H b i n) (component_sum_le H h)

theorem all_component_mass_sum_le (H : SourceWavefrontBounds) {b : ℕ → ℝ}
    (h : CountBound b) :
    ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ compSet, ∑ t ∈ Finset.range (R₀ n),
        componentMass compSet (compPred n) n t i) ≤ bBad H b n := by
  filter_upwards [all_component_sums_le H h] with n hn
  exact Finset.sum_le_sum hn

theorem hBad (H : SourceWavefrontBounds) {b : ℕ → ℝ} (h : CountBound b) :
    ∀ᶠ n : ℕ in atTop, (∑ t ∈ Finset.range (R₀ n), failureMass n (P n) t) ≤
      bBad H b n :=
  eventually_sum_failureMass_le compSet compPred (componentBound H b)
    (all_component_sums_le H h)

/-- Conditional until the P0 count estimate and the source certificate
are discharged. The final deletion and size argument is the existing one. -/
theorem target_of_count_bound (H : SourceWavefrontBounds) {b : ℕ → ℝ}
    (h : CountBound b) (hb : Tendsto b atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, GridDensityTarget.target n :=
  certified_target_of_active_counts P (bBad H b) errOf Cw_nonneg
    (bBad_tendsto_zero H hb) errOf_tendsto_zero (hBad H h) hCounts_of_P hWeights_of_P

end NibbleBadAssembly
