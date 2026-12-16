import NibbleBadAssemblyFinal

open Filter CertificateConcretePrefixAlpha

namespace NoThreeInLine

/-- The external computation must justify exactly this hypothesis. -/
theorem conditional_target (geometry : SourceWavefrontBounds) :
    ∀ᶠ n : ℕ in atTop, GridDensityTarget.target n :=
  NibbleBadAssembly.target_of_source_bounds geometry

end NoThreeInLine
