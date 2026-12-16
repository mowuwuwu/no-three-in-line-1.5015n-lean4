import NibbleP0AssemblyMass
import NibbleP0AssemblyPath

/-! The stopped path supplies the single-rectangle estimate. Only the final
    transfer from the pure counting predicate to full P0 uses wavefront bounds. -/

open RawNibbleProcess CertificateScheduleSetup NibbleConcreteInstantiation
open NibbleConcreteG1G2G3G4Defs NibbleAggregateClosure NibbleCertifiedActiveCountClosure
open NibbleFirstFailureUnion NibbleP0MassBridge Filter
open scoped BigOperators Classical Topology

namespace NibbleP0Assembly

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n
private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule certifiedRounds

theorem p0Count_stoppedFailureMass_sum_le :
    ∀ᶠ n : ℕ in atTop,
      (∑ t ∈ Finset.range (R₀ n), stoppedFailureMass (sc₀ n) (P n) (p0Count n) t) ≤
        bP0Count n :=
  p0Count_stoppedFailureMass_sum_le_of_path p0_stopped_with_exceptions

theorem p0_componentMass_sum_le_count_add_g4 :
    ∀ᶠ n : ℕ in atTop,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.p0) ≤
        bP0Count n + ∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.g4 :=
  p0_componentMass_sum_le_count_add_g4_of_path p0_stopped_with_exceptions

theorem p0_componentMass_sum_le
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds) :
    ∀ᶠ n : ℕ in atTop,
      (∑ t ∈ Finset.range (R₀ n), componentMass compSet (compPred n) n t Comp.p0) ≤ bP0 n :=
  p0_componentMass_sum_le_of_path p0_stopped_with_exceptions hBounds

end NibbleP0Assembly
