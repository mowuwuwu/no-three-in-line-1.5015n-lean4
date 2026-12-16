import CertificateGridMask
import CertificateSlopeQuadrature
import CertificateLeafPartition
import StaticDensityCertificate

/-! B01 bridge combining `CertificateLeafPartition.fullLeaves` (full `[0, 1)^2`
partition), `CertificateGridMask.dyadic_leaf_box_covers`, and
`CertificateSlopeQuadrature.alpha_le_score` with exact rational `ratScore ≤ 249 / 250`. -/

open Set Finset MeasureTheory
open CertificateWavefront CertificateGridMask CertificateSlopeQuadrature
open CertificateLeafCover CertificateLeafHalfOpen CertificateLeafPartition

namespace CertificateLeafAlphaBridge

/-- Exact rational verifier score matching `CertificateSlopeQuadrature.score`. -/
def ratScore (K : ℕ) (capG capH : ℕ → ℚ) : ℚ :=
  ((303963551 : ℚ) / 10 ^ 9) * (2 / (K : ℚ)) *
    (∑ k ∈ Finset.range K, ((capG k) ^ 2 + (capH k) ^ 2))

theorem ratScore_cast (K : ℕ) (capG capH : ℕ → ℚ) :
    (ratScore K capG capH : ℝ) =
      CertificateSlopeQuadrature.score K (fun k => (capG k : ℝ)) (fun k => (capH k : ℝ)) := by
  unfold ratScore CertificateSlopeQuadrature.score
  push_cast
  rfl

/-- Every `(x, y)` in a half-open leaf of `fullLeaves` is covered by its exact
dyadic `gridBox`. -/
theorem full_leaf_box_covers {leaf : Leaf} (hm : leaf ∈ fullLeaves) {x y : ℝ}
    (hxy : halfOpen leaf x y) :
    (gridBox (2 ^ leaf.depth) (leaf.x : ℤ) (leaf.y : ℤ)).Covers x y := by
  refine dyadic_leaf_box_covers (full_leaf_valid leaf hm) ?_
  exact ⟨hxy.1, hxy.2.1.le, hxy.2.2.1, hxy.2.2.2.le⟩

/-- Single-leaf soundness: if rational bin caps `capG, capH` bound `g, h` on all
`Ioo (edge K k) (edge K (k + 1))` and `ratScore K capG capH ≤ 249 / 250`,
then `alpha g h ≤ 249 / 250`. -/
theorem alpha_le_249_div_250_of_ratScore {K : ℕ} (hK : 0 < K)
    {g h : ℝ → ℝ} {capG capH : ℕ → ℚ}
    (hg : IntervalIntegrable (fun s => g s ^ 2) volume (-1) 1)
    (hh : IntervalIntegrable (fun s => h s ^ 2) volume (-1) 1)
    (hng : ∀ s, 0 ≤ g s) (hnh : ∀ s, 0 ≤ h s)
    (hcg : ∀ k < K, ∀ s ∈ Ioo (edge K k) (edge K (k + 1)), g s ≤ (capG k : ℝ))
    (hch : ∀ k < K, ∀ s ∈ Ioo (edge K k) (edge K (k + 1)), h s ≤ (capH k : ℝ))
    (hrat : ratScore K capG capH ≤ 249 / 250) :
    alpha g h ≤ (249 : ℝ) / 250 := by
  have h1 := alpha_le_score hK hg hh hng hnh hcg hch
  have h2 : (ratScore K capG capH : ℝ) ≤ (249 : ℝ) / 250 := by
    have hq : (ratScore K capG capH : ℝ) ≤ ((249 / 250 : ℚ) : ℝ) := by exact_mod_cast hrat
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hq
  rw [← ratScore_cast] at h1
  exact h1.trans h2

/-- Global `[0, 1)^2` soundness: if every leaf in `fullLeaves` has a certified
slope-bin rational score `≤ 249 / 250`, then `alpha (g x y) (h x y) ≤ 249 / 250`
for all `(x, y) ∈ [0, 1)^2`. -/
theorem full_square_alpha_le_of_leaf_certs
    (g h : ℝ → ℝ → ℝ → ℝ)
    (hg : ∀ x y, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 →
      IntervalIntegrable (fun s => g x y s ^ 2) volume (-1) 1)
    (hh : ∀ x y, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 →
      IntervalIntegrable (fun s => h x y s ^ 2) volume (-1) 1)
    (hng : ∀ x y s, 0 ≤ g x y s) (hnh : ∀ x y s, 0 ≤ h x y s)
    (hcerts : ∀ leaf ∈ fullLeaves,
      ∃ (K : ℕ) (capG capH : ℕ → ℚ), 0 < K ∧ ratScore K capG capH ≤ 249 / 250 ∧
        ∀ x y, halfOpen leaf x y →
          (∀ k < K, ∀ s ∈ Ioo (edge K k) (edge K (k + 1)), g x y s ≤ (capG k : ℝ)) ∧
          (∀ k < K, ∀ s ∈ Ioo (edge K k) (edge K (k + 1)), h x y s ≤ (capH k : ℝ))) :
    ∀ x y : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 →
      alpha (g x y) (h x y) ≤ (249 : ℝ) / 250 := by
  intro x y hx0 hx1 hy0 hy1
  obtain ⟨leaf, ⟨hm, hxy⟩, _⟩ := full_leaves_partition hx0 hx1 hy0 hy1
  obtain ⟨K, capG, capH, hK, hrat, hbounds⟩ := hcerts leaf hm
  obtain ⟨hcg, hch⟩ := hbounds x y hxy
  exact alpha_le_249_div_250_of_ratScore hK (hg x y hx0 hx1 hy0 hy1) (hh x y hx0 hx1 hy0 hy1)
    (hng x y) (hnh x y) hcg hch hrat

end CertificateLeafAlphaBridge
