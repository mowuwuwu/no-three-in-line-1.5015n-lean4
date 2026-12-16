import NibbleConcreteG1G2G3G4Defs

/-! Uniform positive quadratic cardinality lower bound for every active certified
    rectangle `(sc₀ n).rectangle q` (`q < R₀ n`), obtained purely from the finiteness
    and strict positive side widths of `stages fullLeaves` without unfolding `fullLeaves`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 300000

open GridLineSupports RawNibbleProcess
open CertificateLeafPartition CertificateRectangleSchedule CertificateScheduleSetup
open NibbleRectanglePlan NibblePlanSubdivision NibblePlanBounds
open NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open Filter
open scoped BigOperators Classical Topology

namespace NibbleP0RectangleBounds

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix

/-- Every rectangle stage in `stages leaves` has strictly positive rational width and height
    contained in `[0, 1]`. -/
theorem stage_bounds_of_mem_stages (leaves : List CertificateLeafCover.Leaf)
    {r : RectangleStage} (hr : r ∈ stages leaves) :
    (0 : ℝ) ≤ (r.left : ℝ) ∧ (r.left : ℝ) < (r.right : ℝ) ∧ (r.right : ℝ) ≤ 1 ∧
    (0 : ℝ) ≤ (r.bottom : ℝ) ∧ (r.bottom : ℝ) < (r.top : ℝ) ∧ (r.top : ℝ) ≤ 1 := by
  unfold stages at hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨_, hcol, hrow⟩ := mem_orderedPieces.mp hp
  obtain ⟨hcol_lt, hcol_clip⟩ := mem_axisCells.mp hcol
  obtain ⟨hrow_lt, hrow_clip⟩ := mem_axisCells.mp hrow
  have hL0 : ∀ d idx cell : ℕ, (0 : ℚ) ≤ clippedLeft d idx cell := fun d idx cell => by
    unfold clippedLeft
    exact le_max_of_le_right (div_nonneg (Nat.cast_nonneg _) (by norm_num))
  have hR1 : ∀ d idx cell : ℕ, cell < 96 → clippedRight d idx cell ≤ (1 : ℚ) := fun d idx cell hc => by
    unfold clippedRight
    refine min_le_of_right_le ?_
    have h1 : (cell : ℚ) + 1 ≤ 96 := by exact_mod_cast hc
    exact (div_le_one (by norm_num : (0 : ℚ) < 96)).mpr h1
  unfold rectangle
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hL0 p.leaf.depth p.leaf.x p.col
  · exact_mod_cast hcol_clip
  · exact_mod_cast hR1 p.leaf.depth p.leaf.x p.col hcol_lt
  · exact_mod_cast hL0 p.leaf.depth p.leaf.y p.row
  · exact_mod_cast hrow_clip
  · exact_mod_cast hR1 p.leaf.depth p.leaf.y p.row hrow_lt

/-- Number of grid coordinates `k ∈ range n` with `a ≤ k / n < b` is at least `(b - a) * n - 1`. -/
private theorem interval_coord_card_ge {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (b - a) * (n : ℝ) - 1 ≤
      (((Finset.range n).filter (fun k : ℕ => a ≤ (k : ℝ) / (n : ℝ) ∧ (k : ℝ) / (n : ℝ) < b)).card : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let L : ℕ := Nat.ceil (a * (n : ℝ))
  let U : ℕ := Nat.ceil (b * (n : ℝ))
  have hLU : L ≤ U := Nat.ceil_mono (mul_le_mul_of_nonneg_right hab hn_pos.le)
  have hUn : U ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hsub : Finset.Ico L U ⊆
      (Finset.range n).filter (fun k : ℕ => a ≤ (k : ℝ) / (n : ℝ) ∧ (k : ℝ) / (n : ℝ) < b) := by
    intro k hk
    obtain ⟨hkL, hkU⟩ := Finset.mem_Ico.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hkU hUn), ?_, ?_⟩
    · rw [le_div_iff₀ hn_pos]
      exact (Nat.le_ceil (a * (n : ℝ))).trans (by exact_mod_cast hkL)
    · rw [div_lt_iff₀ hn_pos]
      exact Nat.lt_ceil.mp hkU
  have hcard : (U - L : ℕ) ≤
      ((Finset.range n).filter (fun k : ℕ => a ≤ (k : ℝ) / (n : ℝ) ∧ (k : ℝ) / (n : ℝ) < b)).card := by
    simpa only [Nat.card_Ico] using Finset.card_le_card hsub
  have hcardR : ((U : ℝ) - (L : ℝ)) ≤
      (((Finset.range n).filter (fun k : ℕ => a ≤ (k : ℝ) / (n : ℝ) ∧ (k : ℝ) / (n : ℝ) < b)).card : ℝ) := by
    have h1 : ((U - L : ℕ) : ℝ) = (U : ℝ) - (L : ℝ) := Nat.cast_sub hLU
    rw [← h1]
    exact_mod_cast hcard
  have hU_ge : b * (n : ℝ) ≤ (U : ℝ) := Nat.le_ceil (b * (n : ℝ))
  have hL_le : (L : ℝ) < a * (n : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg ha0 hn_pos.le)
  linarith

/-- Lower bound on `(latticeStage n r).rectangle.card` for a single positive-area stage `r`. -/
theorem latticeStage_card_ge {n : ℕ} (hn : 0 < n) {r : RectangleStage}
    (ha0 : (0 : ℝ) ≤ r.left) (hab : (r.left : ℝ) < r.right) (hb1 : (r.right : ℝ) ≤ 1)
    (hc0 : (0 : ℝ) ≤ r.bottom) (hcd : (r.bottom : ℝ) < r.top) (hd1 : (r.top : ℝ) ≤ 1)
    (hx_big : 2 ≤ ((r.right : ℝ) - r.left) * (n : ℝ))
    (hy_big : 2 ≤ ((r.top : ℝ) - r.bottom) * (n : ℝ)) :
    (((r.right : ℝ) - r.left) * ((r.top : ℝ) - r.bottom) / 4) * (n : ℝ) ^ 2 ≤
      (((latticeStage n r).rectangle).card : ℝ) := by
  let X := (Finset.range n).filter (fun k : ℕ => (r.left : ℝ) ≤ (k : ℝ) / (n : ℝ) ∧ (k : ℝ) / (n : ℝ) < (r.right : ℝ))
  let Y := (Finset.range n).filter (fun k : ℕ => (r.bottom : ℝ) ≤ (k : ℝ) / (n : ℝ) ∧ (k : ℝ) / (n : ℝ) < (r.top : ℝ))
  have hmap : (X ×ˢ Y).image (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) ⊆ (latticeStage n r).rectangle := by
    intro v hv
    obtain ⟨⟨kx, ky⟩, hmem, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hkx, hky⟩ := Finset.mem_product.mp hmem
    obtain ⟨hkx_r, hkx_lo, hkx_hi⟩ := Finset.mem_filter.mp hkx
    obtain ⟨hky_r, hky_lo, hky_hi⟩ := Finset.mem_filter.mp hky
    rw [mem_latticeStage]
    refine ⟨?_, ?_⟩
    · rw [RawNibbleTarget.mem_grid_iff]
      have hxlt : kx < n := Finset.mem_range.mp hkx_r
      have hylt : ky < n := Finset.mem_range.mp hky_r
      exact ⟨Int.natCast_nonneg kx, Int.ofNat_lt.mpr hxlt, Int.natCast_nonneg ky, Int.ofNat_lt.mpr hylt⟩
    · simp only [region, Set.mem_prod, Set.mem_Ico, Int.cast_natCast]
      exact ⟨⟨hkx_lo, hkx_hi⟩, ⟨hky_lo, hky_hi⟩⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) (↑(X ×ˢ Y) : Set (ℕ × ℕ)) := by
    intro a _ b _ h
    simp only [Prod.mk.injEq, Int.natCast_inj] at h
    exact Prod.ext h.1 h.2
  have hcard_nat : X.card * Y.card ≤ ((latticeStage n r).rectangle).card := by
    have h1 := Finset.card_le_card hmap
    rw [Finset.card_image_of_injOn hinj, Finset.card_product] at h1
    exact h1
  have hX : ((r.right : ℝ) - r.left) * (n : ℝ) / 2 ≤ (X.card : ℝ) := by
    have h := interval_coord_card_ge hn ha0 hab.le hb1
    linarith
  have hY : ((r.top : ℝ) - r.bottom) * (n : ℝ) / 2 ≤ (Y.card : ℝ) := by
    have h := interval_coord_card_ge hn hc0 hcd.le hd1
    linarith
  have hX_nn : 0 ≤ ((r.right : ℝ) - r.left) * (n : ℝ) / 2 := by nlinarith
  have hY_nn : 0 ≤ ((r.top : ℝ) - r.bottom) * (n : ℝ) / 2 := by nlinarith
  have hprod : (((r.right : ℝ) - r.left) * ((r.top : ℝ) - r.bottom) / 4) * (n : ℝ) ^ 2 ≤
      (X.card : ℝ) * (Y.card : ℝ) := by
    calc
      (((r.right : ℝ) - r.left) * ((r.top : ℝ) - r.bottom) / 4) * (n : ℝ) ^ 2
        = (((r.right : ℝ) - r.left) * (n : ℝ) / 2) * (((r.top : ℝ) - r.bottom) * (n : ℝ) / 2) := by ring
      _ ≤ (X.card : ℝ) * (Y.card : ℝ) :=
          mul_le_mul hX hY hY_nn (hX_nn.trans hX)
  exact hprod.trans (by exact_mod_cast hcard_nat)

/-- Auxiliary finite-list positive lower bound for widths and areas of a list of stages. -/
private theorem exists_min_positive_of_list (L : List RectangleStage)
    (hpos : ∀ r ∈ L, (0 : ℝ) < (r.right : ℝ) - r.left ∧ (0 : ℝ) < (r.top : ℝ) - r.bottom) :
    ∃ w : ℝ, 0 < w ∧ ∀ r ∈ L, w ≤ (r.right : ℝ) - r.left ∧ w ≤ (r.top : ℝ) - r.bottom := by
  induction L with
  | nil => exact ⟨1, zero_lt_one, fun _ h => (List.not_mem_nil h).elim⟩
  | cons a t ih =>
    obtain ⟨wt, hwt, htl⟩ := ih (fun r hr => hpos r (List.mem_cons_of_mem a hr))
    obtain ⟨ha1, ha2⟩ := hpos a (List.mem_cons_self ..)
    refine ⟨min wt (min ((a.right : ℝ) - a.left) ((a.top : ℝ) - a.bottom)),
      lt_min hwt (lt_min ha1 ha2), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hrt
    · exact ⟨(min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    · exact ⟨(min_le_left _ _).trans (htl r hrt).1,
        (min_le_left _ _).trans (htl r hrt).2⟩

/-- Generic uniform quadratic cardinality lower bound for any finite list of valid rectangle stages. -/
theorem eventually_rectangleSchedule_card_ge (ls : List RectangleStage) (cutoff : ℕ) (η : ℝ)
    (hbounds : ∀ r ∈ ls,
      (0 : ℝ) ≤ (r.left : ℝ) ∧ (r.left : ℝ) < (r.right : ℝ) ∧ (r.right : ℝ) ≤ 1 ∧
      (0 : ℝ) ≤ (r.bottom : ℝ) ∧ (r.bottom : ℝ) < (r.top : ℝ) ∧ (r.top : ℝ) ≤ 1) :
    ∃ cRect : ℝ, 0 < cRect ∧
      ∀ᶠ n : ℕ in atTop, ∀ q < (subdividedStages (ls.map (latticeStage n)) η n).length,
        cRect * (n : ℝ) ^ 2 ≤ (((rectangleSchedule ls cutoff η n).rectangle q).card : ℝ) := by
  obtain ⟨w, hw_pos, hw_le⟩ := exists_min_positive_of_list ls (fun r hr => by
    have hb := hbounds r hr
    exact ⟨sub_pos.mpr hb.2.1, sub_pos.mpr hb.2.2.2.2.1⟩)
  refine ⟨w ^ 2 / 4, by positivity, ?_⟩
  let N0 : ℕ := max 1 (Nat.ceil (2 / w))
  filter_upwards [eventually_ge_atTop N0] with n hn q hq
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) (le_trans (le_max_left 1 _) hn)
  have hwn : 2 ≤ w * (n : ℝ) := by
    have h1 : 2 / w ≤ (n : ℝ) :=
      (Nat.le_ceil (2 / w)).trans (by exact_mod_cast (le_trans (le_max_right 1 _) hn))
    have h2 := (div_le_iff₀ hw_pos).mp h1
    linarith
  let rs := subdividedStages (ls.map (latticeStage n)) η n
  obtain ⟨s, hs_map, _, hrect_eq, _⟩ :=
    mem_rounds ((n : ℝ) ^ (η / 5)) (ls.map (latticeStage n)) (List.getElem_mem hq)
  obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hs_map
  have hrect_q : (rectangleSchedule ls cutoff η n).rectangle q = (latticeStage n r).rectangle := by
    change (rs[q]?.getD ⟨∅, 0⟩).rectangle = (latticeStage n r).rectangle
    rw [List.getElem?_eq_getElem hq]
    exact hrect_eq
  rw [hrect_q]
  have hb := hbounds r hr_mem
  have hwr := hw_le r hr_mem
  have harea : w ^ 2 / 4 ≤ ((r.right : ℝ) - r.left) * ((r.top : ℝ) - r.bottom) / 4 := by
    rw [sq]
    exact div_le_div_of_nonneg_right (mul_le_mul hwr.1 hwr.2 hw_pos.le (hw_pos.le.trans hwr.1)) (by norm_num)
  have hcard := latticeStage_card_ge hn_pos hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    (hwn.trans (mul_le_mul_of_nonneg_right hwr.1 (Nat.cast_nonneg n)))
    (hwn.trans (mul_le_mul_of_nonneg_right hwr.2 (Nat.cast_nonneg n)))
  exact (mul_le_mul_of_nonneg_right harea (sq_nonneg (n : ℝ))).trans hcard

/-- **Uniform quadratic cardinality lower bound** for every active certified rectangle `q < R₀ n`. -/
theorem eventually_certifiedSchedule_rectangle_card_ge :
    ∃ cRect : ℝ, 0 < cRect ∧
      ∀ᶠ n : ℕ in atTop, ∀ q < R₀ n,
        cRect * (n : ℝ) ^ 2 ≤ (((sc₀ n).rectangle q).card : ℝ) :=
  eventually_rectangleSchedule_card_ge (stages fullLeaves) cutoff0 eta0
    (fun _ hr => stage_bounds_of_mem_stages fullLeaves hr)

/-- **Uniform linear lower bound on `μ = rectangle.card / n`** for every active round `q < R₀ n`. -/
theorem eventually_p0_mu_lower :
    ∃ cRect : ℝ, 0 < cRect ∧
      ∀ᶠ n : ℕ in atTop, ∀ q < R₀ n,
        cRect * (n : ℝ) ≤ (((sc₀ n).rectangle q).card : ℝ) / (n : ℝ) := by
  obtain ⟨cRect, hc_pos, hcard⟩ := eventually_certifiedSchedule_rectangle_card_ge
  refine ⟨cRect, hc_pos, ?_⟩
  filter_upwards [hcard, eventually_ge_atTop (1 : ℕ)] with n hc hn1 q hq
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [le_div_iff₀ hn_pos]
  calc
    cRect * (n : ℝ) * (n : ℝ) = cRect * (n : ℝ) ^ 2 := by ring
    _ ≤ (((sc₀ n).rectangle q).card : ℝ) := hc q hq

end NibbleP0RectangleBounds
