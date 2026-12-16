import CertificatePrefixAlpha

open CertificateLeafCover CertificateLeafFullCoverage CertificateLeafPartition
open CertificateRectangleSchedule CertificateHybridVerifier CertificateBoundedAlpha CertificatePrefixAlpha

namespace CertificateConcretePrefixAlpha

attribute [local irreducible] orderedPieces sourceLeaves

def SourceWavefrontBounds : Prop :=
  ∀ leaf ∈ sourceLeaves, LeafWavefrontBound leaf

theorem sourceWavefrontBounds_of_scores
    (hscores : ∀ leaf ∈ sourceLeaves, leafScore (leafBox leaf) (binsForLeaf leaf) ≤ 249 / 250) :
    SourceWavefrontBounds := by
  intro leaf hm
  exact leafWavefrontBound_of_score (full_leaf_valid leaf (List.mem_append_left _ hm))
    (binsForLeaf_pos leaf) (hscores leaf hm)

/-- Reflection exchanges the two charts and preserves the Taylor upper endpoint. -/
theorem future_prefix_alpha_of_source_bounds (hbound : SourceWavefrontBounds)
    {s r : Fin (orderedPieces fullLeaves).length} (hsr : s ≤ r) {x y : ℝ}
    (hxy : ((orderedPieces fullLeaves).get r).leaf.Covers x y) :
    chartAlpha (prefixDensity fullLeaves s) (96 * x) (96 * y) ≤ 249 / 250 :=
  @future_prefix_alpha_of_leaf_bounds sourceLeaves full_leaf_valid hbound s r hsr x y hxy

theorem wavefrontAlpha_le_of_source_bounds (hbound : SourceWavefrontBounds)
    {x y : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    wavefrontAlpha x y ≤ 249 / 250 := by
  have hupper (u v : ℝ) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (huv : u ≤ v) :
      wavefrontAlpha u v ≤ 249 / 250 := by
    obtain ⟨leaf, hm, hc⟩ := source_leaves_cover_upper hu₀ hu₁ hv₀ hv₁ huv
    have hvalid := full_leaf_valid leaf (List.mem_append_left _ hm)
    have hbox := CertificateGridMask.dyadic_leaf_box_covers hvalid hc
    unfold wavefrontAlpha
    exact (CertificateActualChord.alpha_mono (CertificateWavefront.rational_enclosure hbox).2
      (96 * u) (96 * v)).trans (hbound leaf hm u v hc)
  rcases le_total x y with hxy | hyx
  · exact hupper x y hx₀ hx₁ hy₀ hy₁ hxy
  · rw [wavefrontAlpha_symm]
    exact hupper y x hy₀ hy₁ hx₀ hx₁ hyx

end CertificateConcretePrefixAlpha

