import NibbleP1Closure
import NibbleG3Assembly
import NibbleDlongAssembly

/-! Unconditional all-rounds first-failure mass closure for `Comp.p1`:
    - `bP1 (n : ℕ) : ℝ`
    - `p1_componentMass_sum_le`
    - `bP1_tendsto_zero` -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 200000

open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibbleFirstFailureUnion NibbleCertifiedActiveCountClosure
open NibbleP1Closure NibbleG3shortAssembly NibbleG3Assembly
open NibbleQlongAssembly NibbleDlongAssembly
open Filter
open scoped BigOperators Classical Topology

namespace NibbleP1Assembly

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

/-- Explicit vanishing upper bound on `∑ t < R₀ n, componentMass … Comp.p1`,
given by the sum of the six unconditionally closed component bounds. -/
noncomputable def bP1 (n : ℕ) : ℝ :=
  bG3short n + bG3 n + bG1b n + bDmed n + bDlong n + bQlong n

/-- Unconditional all-rounds first-failure mass bound for `Comp.p1`. -/
theorem p1_componentMass_sum_le :
    ∀ᶠ n : ℕ in atTop,
      ∑ t ∈ Finset.range (R₀ n),
        componentMass compSet (compPred n) n t Comp.p1 ≤ bP1 n := by
  filter_upwards [p1_componentMass_le, g3short_componentMass_sum_le,
    g3_componentMass_sum_le, g1b_componentMass_sum_le,
    dmed_componentMass_sum_le, dlong_componentMass_sum_le,
    qlong_componentMass_sum_le] with n hp1 hg3s hg3 hg1b hdmed hdlong hqlong
  calc
    ∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.p1
      ≤ ∑ t ∈ Finset.range (R₀ n),
          (componentMass compSet (compPred n) n t Comp.g3short +
           componentMass compSet (compPred n) n t Comp.g3 +
           componentMass compSet (compPred n) n t Comp.g1b +
           componentMass compSet (compPred n) n t Comp.dmed +
           componentMass compSet (compPred n) n t Comp.dlong +
           componentMass compSet (compPred n) n t Comp.qlong) :=
        Finset.sum_le_sum fun t ht => hp1 t (Finset.mem_range.mp ht)
    _ = (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g3short) +
        (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g3) +
        (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g1b) +
        (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.dmed) +
        (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.dlong) +
        (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.qlong) := by
        repeat rw [Finset.sum_add_distrib]
    _ ≤ bP1 n := by
        unfold bP1
        linarith only [hg3s, hg3, hg1b, hdmed, hdlong, hqlong]

/-- The explicit upper bound `bP1 n` vanishes as `n → ∞`. -/
theorem bP1_tendsto_zero : Tendsto bP1 atTop (𝓝 0) := by
  have h1 := bG3short_tendsto_zero.add bG3_tendsto_zero
  have h2 := h1.add bG1b_tendsto_zero
  have h3 := h2.add bDmed_tendsto_zero
  have h4 := h3.add bDlong_tendsto_zero
  have h5 := h4.add bQlong_tendsto_zero
  have h6 : Tendsto (fun n => bG3short n + bG3 n + bG1b n + bDmed n + bDlong n + bQlong n)
      atTop (𝓝 0) := by
    simpa only [add_zero] using h5
  exact h6

end NibbleP1Assembly
