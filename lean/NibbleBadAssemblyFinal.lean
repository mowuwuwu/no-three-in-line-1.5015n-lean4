import NibbleBadAssembly
import NibbleP0Assembly

/-! Integration entry point. This file is checked only after the full
stopped P0 count bound has been compiled and audited. The wavefront input
is not asserted here; the score formulation is a sufficient criterion. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibbleAggregateClosure NibbleCertifiedActiveCountClosure NibbleP0Assembly
open CertificateConcretePrefixAlpha CertificatePrefixAlpha CertificateHybridVerifier
open CertificateLeafFullCoverage Filter
open scoped BigOperators Classical Topology

namespace NibbleBadAssembly

attribute [local irreducible] certifiedSchedule sourceLeaves

theorem countBound : CountBound bP0Count :=
  p0Count_stoppedFailureMass_sum_le

theorem hBad_of_source_bounds (H : SourceWavefrontBounds) :
    ∀ᶠ n : ℕ in atTop,
      (∑ t ∈ Finset.range (certifiedRounds eta0 n), failureMass n (P n) t) ≤
        bBad H bP0Count n :=
  hBad H countBound

/-- Sufficiently large grids, with the sole remaining geometric input explicit. -/
theorem target_of_source_bounds (H : SourceWavefrontBounds) :
    ∀ᶠ n : ℕ in atTop, GridDensityTarget.target n :=
  target_of_count_bound H countBound bP0Count_tendsto_zero

/-- The finite source score obligations imply the wavefront input. -/
theorem target_of_source_scores
    (h : ∀ leaf ∈ sourceLeaves, leafScore (leafBox leaf) (binsForLeaf leaf) ≤ 249 / 250) :
    ∀ᶠ n : ℕ in atTop, GridDensityTarget.target n :=
  target_of_source_bounds (sourceWavefrontBounds_of_scores h)

end NibbleBadAssembly
