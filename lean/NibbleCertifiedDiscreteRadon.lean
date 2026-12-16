import NibbleCertifiedPlanMass
import CertificateConcretePrefixAlpha
import DiscreteRadonBridge
import NibbleConcreteG3HarmonicAndPlanClosure

/-! Bridges `CertificateConcretePrefixAlpha.future_prefix_alpha_of_source_bounds`
and `DiscreteRadonBridge.radon_discrete_to_continuous_sum` to bound the discrete
long-direction squared line loads `(1/2) * ∑_{aStar0 n < |d| ≤ n} load^2` on
`certifiedPlan cutoff0 eta0 n` up to any round `q` in or before the query
vertex's own parent stage.

Using an `ε`-shrink on the upper right coordinates of each half-open rectangle
simultaneously gives:
1. Exact equality between closed-box lattice counts and half-open stage counts.
2. Unconditional pairwise disjointness of the closed boxes for all slopes `s ∈ [-1, 1]`. -/

open GridLineSupports PrimitiveLineDivisors RawNibbleProcess NibbleClockWeights
open NibblePlanSubdivision NibblePlanBounds NibbleRectanglePlan NibbleCertifiedLineLoad
open CertificateLeafCover CertificateLeafPartition CertificateRectangleSchedule CertificateScheduleSetup
open CertificateWavefront CertificateChordTube CertificateGridMask CertificateSlopeQuadrature
open CertificateActualChord CertificateHybridVerifier CertificateBoundedAlpha CertificatePrefixAlpha
open CertificateConcretePrefixAlpha StaticDensityGridMass NibbleCertifiedPlanMass
open NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs NibbleMedDirectionBudget
open CoprimeSlopeEquidistribution RadonTotalVariation DiscreteRadonBridge MeasureTheory Set
open scoped BigOperators Classical

namespace NibbleCertifiedDiscreteRadon

def maxLeafDepth (leaves : List Leaf) : ℕ :=
  (leaves.map Leaf.depth).foldr max 0

theorem depth_le_maxLeafDepth {leaves : List Leaf} {l : Leaf} (hl : l ∈ leaves) :
    l.depth ≤ maxLeafDepth leaves := by
  unfold maxLeafDepth
  induction leaves with
  | nil => simp at hl
  | cons a tail ih =>
    rcases List.mem_cons.mp hl with rfl | htail
    · exact le_max_left _ _
    · exact (ih htail).trans (le_max_right _ _)

noncomputable def maxCertDepth : ℕ := maxLeafDepth fullLeaves

private theorem piece_depth_le (i : Fin (orderedPieces fullLeaves).length) :
    ((orderedPieces fullLeaves).get i).leaf.depth ≤ maxCertDepth :=
  depth_le_maxLeafDepth (mem_orderedPieces.mp (List.get_mem (orderedPieces fullLeaves) i)).1

attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix maxCertDepth

section ShrunkBoxes

noncomputable def shrinkEpsAt (D n : ℕ) : ℝ :=
  1 / (2 * 96 * (2 : ℝ) ^ D * (n : ℝ))

noncomputable def shrinkEps (n : ℕ) : ℝ :=
  shrinkEpsAt maxCertDepth n

theorem shrinkEpsAt_pos (D : ℕ) {n : ℕ} (hn : 0 < n) : 0 < shrinkEpsAt D n := by
  unfold shrinkEpsAt
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

theorem shrinkEps_pos {n : ℕ} (hn : 0 < n) : 0 < shrinkEps n :=
  shrinkEpsAt_pos maxCertDepth hn

noncomputable def boxX1 (p : Piece) : ℝ :=
  (clippedLeft p.leaf.depth p.leaf.x p.col : ℝ)

noncomputable def boxX2Raw (p : Piece) : ℝ :=
  (clippedRight p.leaf.depth p.leaf.x p.col : ℝ)

noncomputable def boxY1 (p : Piece) : ℝ :=
  (clippedLeft p.leaf.depth p.leaf.y p.row : ℝ)

noncomputable def boxY2Raw (p : Piece) : ℝ :=
  (clippedRight p.leaf.depth p.leaf.y p.row : ℝ)

noncomputable def boxX2 (D n : ℕ) (p : Piece) : ℝ :=
  boxX2Raw p - shrinkEpsAt D n

noncomputable def boxY2 (D n : ℕ) (p : Piece) : ℝ :=
  boxY2Raw p - shrinkEpsAt D n

noncomputable def pieceX1 (i : Fin (orderedPieces fullLeaves).length) : ℝ :=
  boxX1 ((orderedPieces fullLeaves).get i)

noncomputable def pieceX2Raw (i : Fin (orderedPieces fullLeaves).length) : ℝ :=
  boxX2Raw ((orderedPieces fullLeaves).get i)

noncomputable def pieceY1 (i : Fin (orderedPieces fullLeaves).length) : ℝ :=
  boxY1 ((orderedPieces fullLeaves).get i)

noncomputable def pieceY2Raw (i : Fin (orderedPieces fullLeaves).length) : ℝ :=
  boxY2Raw ((orderedPieces fullLeaves).get i)

noncomputable def pieceX2 (n : ℕ) (i : Fin (orderedPieces fullLeaves).length) : ℝ :=
  boxX2 maxCertDepth n ((orderedPieces fullLeaves).get i)

noncomputable def pieceY2 (n : ℕ) (i : Fin (orderedPieces fullLeaves).length) : ℝ :=
  boxY2 maxCertDepth n ((orderedPieces fullLeaves).get i)

noncomputable def pieceW (i : Fin (orderedPieces fullLeaves).length) : ℝ :=
  (rectangle ((orderedPieces fullLeaves).get i)).density

theorem pieceW_nonneg (i : Fin (orderedPieces fullLeaves).length) : 0 ≤ pieceW i := by
  unfold pieceW rectangle StaticDensityCertificate.density
  positivity

theorem pieceW_le_bound (i : Fin (orderedPieces fullLeaves).length) :
    pieceW i ≤ densityBound0 := by
  unfold pieceW densityBound0
  exact rectangle_density_le ((orderedPieces fullLeaves).get i)

private theorem piece_mem_valid (i : Fin (orderedPieces fullLeaves).length) :
    ((orderedPieces fullLeaves).get i).leaf ∈ fullLeaves ∧
      ((orderedPieces fullLeaves).get i).col ∈
        axisCells ((orderedPieces fullLeaves).get i).leaf.depth
          ((orderedPieces fullLeaves).get i).leaf.x ∧
      ((orderedPieces fullLeaves).get i).row ∈
        axisCells ((orderedPieces fullLeaves).get i).leaf.depth
          ((orderedPieces fullLeaves).get i).leaf.y :=
  mem_orderedPieces.mp (List.get_mem (orderedPieces fullLeaves) i)

private theorem rat_clipped_gap_ge_of (D : ℕ) {d idx c : ℕ} (hd : d ≤ D)
    (hlt : clippedLeft d idx c < clippedRight d idx c) :
    (1 : ℝ) / (96 * (2 : ℝ) ^ D) ≤ (clippedRight d idx c : ℝ) - (clippedLeft d idx c : ℝ) := by
  have hpos : (0 : ℚ) < clippedRight d idx c - clippedLeft d idx c := sub_pos.mpr hlt
  have hpow_le : (2 ^ d : ℕ) ∣ (2 ^ D : ℕ) := Nat.pow_dvd_pow 2 hd
  rcases hpow_le with ⟨m, hm⟩
  have hex_int : ∃ K : ℤ,
      (clippedRight d idx c - clippedLeft d idx c) * ((96 : ℚ) * (2 : ℚ) ^ D) = (K : ℚ) := by
    have h2d : (2 : ℚ) ^ D = (2 : ℚ) ^ d * (m : ℚ) := by exact_mod_cast hm
    have haxL : (axisLeft d idx) * ((96 : ℚ) * (2 : ℚ) ^ D) =
        ((idx : ℤ) * (96 * m : ℤ) : ℤ) := by
      unfold axisLeft
      rw [h2d]
      push_cast
      field_simp
    have haxR : (axisRight d idx) * ((96 : ℚ) * (2 : ℚ) ^ D) =
        (((idx + 1 : ℕ) : ℤ) * (96 * m : ℤ) : ℤ) := by
      unfold axisRight axisLeft
      rw [h2d]
      push_cast
      field_simp
    have hcellL : ((c : ℚ) / 96) * ((96 : ℚ) * (2 : ℚ) ^ D) =
        ((c : ℤ) * ((2 ^ D : ℕ) : ℤ) : ℤ) := by
      push_cast; field_simp
    have hcellR : (((c : ℚ) + 1) / 96) * ((96 : ℚ) * (2 : ℚ) ^ D) =
        (((c + 1 : ℕ) : ℤ) * ((2 ^ D : ℕ) : ℤ) : ℤ) := by
      push_cast; field_simp
    have hL_int : ∃ a : ℤ, clippedLeft d idx c * ((96 : ℚ) * (2 : ℚ) ^ D) = (a : ℚ) := by
      unfold clippedLeft
      rcases le_total (axisLeft d idx) ((c : ℚ) / 96) with h | h
      · exact ⟨(c : ℤ) * ((2 ^ D : ℕ) : ℤ), by rw [max_eq_right h]; exact hcellL⟩
      · exact ⟨(idx : ℤ) * (96 * m : ℤ), by rw [max_eq_left h]; exact haxL⟩
    have hR_int : ∃ b : ℤ, clippedRight d idx c * ((96 : ℚ) * (2 : ℚ) ^ D) = (b : ℚ) := by
      unfold clippedRight
      rcases le_total (axisRight d idx) (((c : ℚ) + 1) / 96) with h | h
      · exact ⟨((idx + 1 : ℕ) : ℤ) * (96 * m : ℤ), by rw [min_eq_left h]; exact haxR⟩
      · exact ⟨((c + 1 : ℕ) : ℤ) * ((2 ^ D : ℕ) : ℤ), by rw [min_eq_right h]; exact hcellR⟩
    rcases hL_int with ⟨a, ha⟩
    rcases hR_int with ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    rw [sub_mul, ha, hb]
    push_cast
    ring
  rcases hex_int with ⟨K, hK⟩
  have hK_pos : (0 : ℚ) < (K : ℚ) := by
    rw [← hK]
    exact mul_pos hpos (by positivity)
  have hK_ge1 : (1 : ℤ) ≤ K := by exact_mod_cast hK_pos
  have hQ : (1 : ℚ) / (96 * (2 : ℚ) ^ D) ≤ clippedRight d idx c - clippedLeft d idx c := by
    rw [div_le_iff₀ (by positivity)]
    rw [hK]
    exact_mod_cast hK_ge1
  have hR : ((1 : ℚ) / (96 * (2 : ℚ) ^ D) : ℝ) ≤
      ((clippedRight d idx c - clippedLeft d idx c : ℚ) : ℝ) := by exact_mod_cast hQ
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow,
    Rat.cast_sub] using hR

private theorem rat_upper_int_gap_of (D : ℕ) {d idx c n : ℕ} {w : ℤ} (hd : d ≤ D)
    (_hn : 0 < n) (heps : shrinkEpsAt D n * (n : ℝ) ≤ 1 / (96 * (2 : ℝ) ^ D))
    (hw : (w : ℝ) < (clippedRight d idx c : ℝ) * (n : ℝ)) :
    (w : ℝ) ≤ ((clippedRight d idx c : ℝ) - shrinkEpsAt D n) * (n : ℝ) := by
  have hpow_le : (2 ^ d : ℕ) ∣ (2 ^ D : ℕ) := Nat.pow_dvd_pow 2 hd
  rcases hpow_le with ⟨m, hm⟩
  have hden_pos : (0 : ℚ) < (96 : ℚ) * (2 : ℚ) ^ D := by positivity
  have h2d : (2 : ℚ) ^ D = (2 : ℚ) ^ d * (m : ℚ) := by exact_mod_cast hm
  have hR_int : ∃ b : ℤ, clippedRight d idx c * ((96 : ℚ) * (2 : ℚ) ^ D) = (b : ℚ) := by
    unfold clippedRight
    have haxR : (axisRight d idx) * ((96 : ℚ) * (2 : ℚ) ^ D) =
        (((idx + 1 : ℕ) : ℤ) * (96 * m : ℤ) : ℤ) := by
      unfold axisRight axisLeft
      rw [h2d]
      push_cast
      field_simp
    have hcellR : (((c : ℚ) + 1) / 96) * ((96 : ℚ) * (2 : ℚ) ^ D) =
        (((c + 1 : ℕ) : ℤ) * ((2 ^ D : ℕ) : ℤ) : ℤ) := by
      push_cast; field_simp
    rcases le_total (axisRight d idx) (((c : ℚ) + 1) / 96) with h | h
    · exact ⟨((idx + 1 : ℕ) : ℤ) * (96 * m : ℤ), by rw [min_eq_left h]; exact haxR⟩
    · exact ⟨((c + 1 : ℕ) : ℤ) * ((2 ^ D : ℕ) : ℤ), by rw [min_eq_right h]; exact hcellR⟩
  rcases hR_int with ⟨b, hb⟩
  have hwQ : (w : ℚ) < clippedRight d idx c * (n : ℚ) := by exact_mod_cast hw
  have hdiff_pos : (0 : ℚ) < ((b * (n : ℤ) - w * (96 * (2 ^ D : ℕ) : ℤ) : ℤ) : ℚ) := by
    have h1 : ((b * (n : ℤ) - w * (96 * (2 ^ D : ℕ) : ℤ) : ℤ) : ℚ) =
        (clippedRight d idx c * (n : ℚ) - (w : ℚ)) * ((96 : ℚ) * (2 : ℚ) ^ D) := by
      push_cast
      rw [← hb]
      ring
    rw [h1]
    exact mul_pos (sub_pos.mpr hwQ) hden_pos
  have hdiff_ge1 : (1 : ℤ) ≤ b * (n : ℤ) - w * (96 * (2 ^ D : ℕ) : ℤ) :=
    Int.add_one_le_of_lt (by exact_mod_cast hdiff_pos)
  have hgapQ : (1 : ℚ) / (96 * (2 : ℚ) ^ D) ≤ clippedRight d idx c * (n : ℚ) - (w : ℚ) := by
    rw [div_le_iff₀ hden_pos]
    have h2 : (clippedRight d idx c * (n : ℚ) - (w : ℚ)) * ((96 : ℚ) * (2 : ℚ) ^ D) =
        ((b * (n : ℤ) - w * (96 * (2 ^ D : ℕ) : ℤ) : ℤ) : ℚ) := by
      push_cast
      rw [← hb]
      ring
    rw [h2]
    exact_mod_cast hdiff_ge1
  have hgapR : (1 : ℝ) / (96 * (2 : ℝ) ^ D) ≤
      (clippedRight d idx c : ℝ) * (n : ℝ) - (w : ℝ) := by
    have hR : ((1 : ℚ) / (96 * (2 : ℚ) ^ D) : ℝ) ≤
        ((clippedRight d idx c * (n : ℚ) - (w : ℚ) : ℚ) : ℝ) := by exact_mod_cast hgapQ
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow,
      Rat.cast_sub, Rat.cast_natCast, Rat.cast_intCast] using hR
  linarith [show ((clippedRight d idx c : ℝ) - shrinkEpsAt D n) * (n : ℝ) =
    (clippedRight d idx c : ℝ) * (n : ℝ) - shrinkEpsAt D n * (n : ℝ) by ring]

private theorem shrinkEpsAt_mul_le (D : ℕ) {n : ℕ} (hn : 0 < n) :
    shrinkEpsAt D n * (n : ℝ) ≤ 1 / (96 * (2 : ℝ) ^ D) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have heps_mul : shrinkEpsAt D n * (n : ℝ) = 1 / (2 * 96 * (2 : ℝ) ^ D) := by
    unfold shrinkEpsAt
    field_simp [hnR.ne']
  rw [heps_mul]
  have hdenR : (0 : ℝ) < 96 * (2 : ℝ) ^ D := by positivity
  rw [div_le_div_iff₀ (by positivity) hdenR]
  linarith

private theorem box_X_lt_of (D n : ℕ) (hn : 0 < n) (p : Piece)
    (hd : p.leaf.depth ≤ D)
    (hlt : clippedLeft p.leaf.depth p.leaf.x p.col < clippedRight p.leaf.depth p.leaf.x p.col) :
    boxX1 p < boxX2 D n p := by
  have hgap := rat_clipped_gap_ge_of D hd hlt
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdenR : (0 : ℝ) < 96 * (2 : ℝ) ^ D := by positivity
  have heps : shrinkEpsAt D n < 1 / (96 * (2 : ℝ) ^ D) := by
    unfold shrinkEpsAt
    rw [div_lt_div_iff₀ (by positivity) hdenR]
    nlinarith
  unfold boxX1 boxX2 boxX2Raw
  linarith

private theorem box_Y_lt_of (D n : ℕ) (hn : 0 < n) (p : Piece)
    (hd : p.leaf.depth ≤ D)
    (hlt : clippedLeft p.leaf.depth p.leaf.y p.row < clippedRight p.leaf.depth p.leaf.y p.row) :
    boxY1 p < boxY2 D n p := by
  have hgap := rat_clipped_gap_ge_of D hd hlt
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdenR : (0 : ℝ) < 96 * (2 : ℝ) ^ D := by positivity
  have heps : shrinkEpsAt D n < 1 / (96 * (2 : ℝ) ^ D) := by
    unfold shrinkEpsAt
    rw [div_lt_div_iff₀ (by positivity) hdenR]
    nlinarith
  unfold boxY1 boxY2 boxY2Raw
  linarith

theorem pieceX1_lt_pieceX2 {n : ℕ} (hn : 0 < n) (i : Fin (orderedPieces fullLeaves).length) :
    pieceX1 i < pieceX2 n i := by
  have hm := piece_mem_valid i
  exact box_X_lt_of maxCertDepth n hn ((orderedPieces fullLeaves).get i)
    (piece_depth_le i) (mem_axisCells.mp hm.2.1).2

theorem pieceY1_lt_pieceY2 {n : ℕ} (hn : 0 < n) (i : Fin (orderedPieces fullLeaves).length) :
    pieceY1 i < pieceY2 n i := by
  have hm := piece_mem_valid i
  exact box_Y_lt_of maxCertDepth n hn ((orderedPieces fullLeaves).get i)
    (piece_depth_le i) (mem_axisCells.mp hm.2.2).2

private theorem box_X1_nonneg (p : Piece) : 0 ≤ boxX1 p := by
  unfold boxX1
  have h0 : (0 : ℚ) ≤ clippedLeft p.leaf.depth p.leaf.x p.col := by
    unfold clippedLeft
    exact le_max_of_le_right (by positivity)
  exact_mod_cast h0

private theorem box_Y1_nonneg (p : Piece) : 0 ≤ boxY1 p := by
  unfold boxY1
  have h0 : (0 : ℚ) ≤ clippedLeft p.leaf.depth p.leaf.y p.row := by
    unfold clippedLeft
    exact le_max_of_le_right (by positivity)
  exact_mod_cast h0

private theorem box_X2_lt_one (D n : ℕ) (hn : 0 < n) (p : Piece) (hcol : p.col < 96) :
    boxX2 D n p < 1 := by
  have heps : 0 < shrinkEpsAt D n := shrinkEpsAt_pos D hn
  have hx2_le1 : clippedRight p.leaf.depth p.leaf.x p.col ≤ (1 : ℚ) := by
    unfold clippedRight
    have hc : ((p.col : ℚ) + 1) ≤ 96 := by exact_mod_cast (Nat.succ_le_of_lt hcol)
    exact min_le_of_right_le (by linarith)
  have h1 : (clippedRight p.leaf.depth p.leaf.x p.col : ℝ) ≤ 1 := by exact_mod_cast hx2_le1
  unfold boxX2 boxX2Raw
  linarith

private theorem box_Y2_lt_one (D n : ℕ) (hn : 0 < n) (p : Piece) (hrow : p.row < 96) :
    boxY2 D n p < 1 := by
  have heps : 0 < shrinkEpsAt D n := shrinkEpsAt_pos D hn
  have hy2_le1 : clippedRight p.leaf.depth p.leaf.y p.row ≤ (1 : ℚ) := by
    unfold clippedRight
    have hr : ((p.row : ℚ) + 1) ≤ 96 := by exact_mod_cast (Nat.succ_le_of_lt hrow)
    exact min_le_of_right_le (by linarith)
  have h2 : (clippedRight p.leaf.depth p.leaf.y p.row : ℝ) ≤ 1 := by exact_mod_cast hy2_le1
  unfold boxY2 boxY2Raw
  linarith

private theorem pieceX1_nonneg (i : Fin (orderedPieces fullLeaves).length) : 0 ≤ pieceX1 i :=
  box_X1_nonneg ((orderedPieces fullLeaves).get i)

private theorem pieceY1_nonneg (i : Fin (orderedPieces fullLeaves).length) : 0 ≤ pieceY1 i :=
  box_Y1_nonneg ((orderedPieces fullLeaves).get i)

private theorem pieceX2_lt_one {n : ℕ} (hn : 0 < n) (i : Fin (orderedPieces fullLeaves).length) :
    pieceX2 n i < 1 := by
  have hm := piece_mem_valid i
  unfold pieceX2
  exact box_X2_lt_one maxCertDepth n hn ((orderedPieces fullLeaves).get i)
    (mem_axisCells.mp hm.2.1).1

private theorem pieceY2_lt_one {n : ℕ} (hn : 0 < n) (i : Fin (orderedPieces fullLeaves).length) :
    pieceY2 n i < 1 := by
  have hm := piece_mem_valid i
  unfold pieceY2
  exact box_Y2_lt_one maxCertDepth n hn ((orderedPieces fullLeaves).get i)
    (mem_axisCells.mp hm.2.2).1

theorem piece_box_bounds {n : ℕ} (hn : 0 < n) (i : Fin (orderedPieces fullLeaves).length) :
    0 ≤ pieceX1 i ∧ pieceX2 n i < 1 ∧ 0 ≤ pieceY1 i ∧ pieceY2 n i < 1 :=
  ⟨pieceX1_nonneg i, pieceX2_lt_one hn i, pieceY1_nonneg i, pieceY2_lt_one hn i⟩

private theorem box_closed_mem_region_of (D n : ℕ) (hn : 0 < n) (p : Piece)
    {u v : ℝ} (hu1 : boxX1 p ≤ u) (hu2 : u ≤ boxX2 D n p)
    (hv1 : boxY1 p ≤ v) (hv2 : v ≤ boxY2 D n p) :
    (u, v) ∈ NibbleRectanglePlan.region (rectangle p) := by
  have heps := shrinkEpsAt_pos D hn
  simp only [NibbleRectanglePlan.region, rectangle, Set.mem_prod, Set.mem_Ico]
  unfold boxX1 at hu1
  unfold boxX2 boxX2Raw at hu2
  unfold boxY1 at hv1
  unfold boxY2 boxY2Raw at hv2
  exact ⟨⟨hu1, by linarith⟩, ⟨hv1, by linarith⟩⟩

theorem piece_closed_mem_region {n : ℕ} (hn : 0 < n) (i : Fin (orderedPieces fullLeaves).length)
    {u v : ℝ} (hu1 : pieceX1 i ≤ u) (hu2 : u ≤ pieceX2 n i)
    (hv1 : pieceY1 i ≤ v) (hv2 : v ≤ pieceY2 n i) :
    (u, v) ∈ NibbleRectanglePlan.region (rectangle ((orderedPieces fullLeaves).get i)) :=
  box_closed_mem_region_of maxCertDepth n hn ((orderedPieces fullLeaves).get i) hu1 hu2 hv1 hv2

theorem piece_box_disjoint {n : ℕ} (hn : 0 < n)
    {i j : Fin (orderedPieces fullLeaves).length} (hij : i ≠ j) {u v : ℝ}
    (hi : pieceX1 i ≤ u ∧ u ≤ pieceX2 n i ∧ pieceY1 i ≤ v ∧ v ≤ pieceY2 n i)
    (hj : pieceX1 j ≤ u ∧ u ≤ pieceX2 n j ∧ pieceY1 j ≤ v ∧ v ≤ pieceY2 n j) : False := by
  have hri := piece_closed_mem_region hn i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hrj := piece_closed_mem_region hn j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
  have hb := piece_box_bounds hn i
  have hu0 : 0 ≤ u := hb.1.trans hi.1
  have hu1 : u < 1 := hi.2.1.trans_lt hb.2.1
  have hv0 : 0 ≤ v := hb.2.2.1.trans hi.2.2.1
  have hv1 : v < 1 := hi.2.2.2.trans_lt hb.2.2.2
  obtain ⟨p, _, huniq⟩ := actual_piece_partition hu0 hu1 hv0 hv1
  have hpi : (orderedPieces fullLeaves).get i = p :=
    huniq _ ⟨List.get_mem _ _, hri⟩
  have hpj : (orderedPieces fullLeaves).get j = p :=
    huniq _ ⟨List.get_mem _ _, hrj⟩
  exact hij (orderedPieces_full_nodup.get_inj_iff.mp (hpi.trans hpj.symm))

private theorem box_lattice_iff_shrunk_of (D n : ℕ) (hn : 0 < n) (p : Piece)
    (hd : p.leaf.depth ≤ D) (wx wy : ℤ) :
    (boxX1 p * n ≤ wx ∧ (wx : ℝ) ≤ boxX2 D n p * n ∧
     boxY1 p * n ≤ wy ∧ (wy : ℝ) ≤ boxY2 D n p * n) ↔
      ((wx : ℝ) / n, (wy : ℝ) / n) ∈ NibbleRectanglePlan.region (rectangle p) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have heps := shrinkEpsAt_pos D hn
  have heps_mul := shrinkEpsAt_mul_le D hn
  simp only [NibbleRectanglePlan.region, rectangle, Set.mem_prod, Set.mem_Ico]
  unfold boxX1 boxX2 boxX2Raw boxY1 boxY2 boxY2Raw
  constructor
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    refine ⟨⟨(le_div_iff₀ hnR).mpr hx1, ?_⟩, ⟨(le_div_iff₀ hnR).mpr hy1, ?_⟩⟩
    · refine (div_lt_iff₀ hnR).mpr ?_
      have hlt : shrinkEpsAt D n * n > 0 := mul_pos heps hnR
      linarith
    · refine (div_lt_iff₀ hnR).mpr ?_
      have hlt : shrinkEpsAt D n * n > 0 := mul_pos heps hnR
      linarith
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    refine ⟨(le_div_iff₀ hnR).mp hx1, ?_, (le_div_iff₀ hnR).mp hy1, ?_⟩
    · exact rat_upper_int_gap_of D hd hn heps_mul ((div_lt_iff₀ hnR).mp hx2)
    · exact rat_upper_int_gap_of D hd hn heps_mul ((div_lt_iff₀ hnR).mp hy2)

theorem piece_lattice_iff_shrunk {n : ℕ} (hn : 0 < n) (i : Fin (orderedPieces fullLeaves).length)
    (wx wy : ℤ) :
    (pieceX1 i * n ≤ wx ∧ (wx : ℝ) ≤ pieceX2 n i * n ∧
     pieceY1 i * n ≤ wy ∧ (wy : ℝ) ≤ pieceY2 n i * n) ↔
      ((wx : ℝ) / n, (wy : ℝ) / n) ∈
        NibbleRectanglePlan.region (rectangle ((orderedPieces fullLeaves).get i)) :=
  box_lattice_iff_shrunk_of maxCertDepth n hn ((orderedPieces fullLeaves).get i)
    (piece_depth_le i) wx wy

end ShrunkBoxes

section ContinuousBridge

private theorem intervalIntegrable_indicator_Icc (a b c : ℝ) :
    IntervalIntegrable (Set.indicator (Icc a b) (fun _ => c)) volume 0 1 := by
  have hmeas : Measurable (Set.indicator (Icc a b) (fun _ => c)) :=
    measurable_const.indicator measurableSet_Icc
  apply (intervalIntegrable_const (c := |c|)).mono_fun hmeas.aestronglyMeasurable
  refine ae_of_all _ fun u => ?_
  simp only [Real.norm_eq_abs, Set.indicator_apply]
  split_ifs <;> simp [abs_abs]

private theorem intervalIntegrable_finset_sum_zero_one {ι : Type*} (S : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun u => ∑ i ∈ S, f i u) volume 0 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : IntervalIntegrable (f a) volume 0 1 := hf a (Finset.mem_insert_self a s)
    have h2 : IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume 0 1 :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h1.add h2

private theorem intervalIntegral_finset_sum_zero_one {ι : Type*} (S : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume 0 1) :
    (∑ i ∈ S, ∫ u in (0 : ℝ)..1, f i u) = ∫ u in (0 : ℝ)..1, ∑ i ∈ S, f i u := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : IntervalIntegrable (f a) volume 0 1 := hf a (Finset.mem_insert_self a s)
    have h2 : IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume 0 1 :=
      intervalIntegrable_finset_sum_zero_one s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ← intervalIntegral.integral_add h1 h2]
    congr 1
    funext u
    rw [Finset.sum_insert ha]

private theorem mem_chord_interval_iff {x1 x2 y1 y2 x y s u : ℝ} (_hx : x1 ≤ x2) (hy : y1 ≤ y2) :
    (x1 ≤ u ∧ u ≤ x2 ∧ y1 ≤ line x y s u ∧ line x y s u ≤ y2) ↔
      (x + (if 0 < s then max (x1 - x) ((y1 - y) / s)
            else if s < 0 then max (x1 - x) ((y2 - y) / s)
            else if y1 ≤ y then x1 - x else x2 - x + 1)) ≤ u ∧
      u ≤ (x + (if 0 < s then min (x2 - x) ((y2 - y) / s)
                else if s < 0 then min (x2 - x) ((y1 - y) / s)
                else if y ≤ y2 then x2 - x else x1 - x - 1)) := by
  unfold line
  by_cases hspos : 0 < s
  · simp only [hspos, ↓reduceIte]
    have hy_iff : (y1 ≤ y + s * (u - x) ∧ y + s * (u - x) ≤ y2) ↔
        (y1 - y) / s ≤ u - x ∧ u - x ≤ (y2 - y) / s := by
      rw [div_le_iff₀ hspos, le_div_iff₀ hspos]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hy_iff]
    constructor
    · rintro ⟨hx1, hx2, hy1, hy2⟩
      exact ⟨by linarith [max_le (by linarith : x1 - x ≤ u - x) hy1],
        by linarith [le_min (by linarith : u - x ≤ x2 - x) hy2]⟩
    · rintro ⟨hL, hU⟩
      have h1 : max (x1 - x) ((y1 - y) / s) ≤ u - x := by linarith
      have h2 : u - x ≤ min (x2 - x) ((y2 - y) / s) := by linarith
      exact ⟨by linarith [(max_le_iff.mp h1).1], by linarith [(le_min_iff.mp h2).1],
        (max_le_iff.mp h1).2, (le_min_iff.mp h2).2⟩
  · by_cases hsneg : s < 0
    · simp only [hspos, hsneg, ↓reduceIte]
      have hy_iff : (y1 ≤ y + s * (u - x) ∧ y + s * (u - x) ≤ y2) ↔
          (y2 - y) / s ≤ u - x ∧ u - x ≤ (y1 - y) / s := by
        have h1 : y1 ≤ y + s * (u - x) ↔ u - x ≤ (y1 - y) / s := by
          rw [le_div_iff_of_neg hsneg]
          constructor <;> intro h <;> linarith
        have h2 : y + s * (u - x) ≤ y2 ↔ (y2 - y) / s ≤ u - x := by
          rw [div_le_iff_of_neg hsneg]
          constructor <;> intro h <;> linarith
        exact ⟨fun ⟨a, b⟩ => ⟨h2.mp b, h1.mp a⟩, fun ⟨a, b⟩ => ⟨h1.mpr b, h2.mpr a⟩⟩
      rw [hy_iff]
      constructor
      · rintro ⟨hx1, hx2, hy1, hy2⟩
        exact ⟨by linarith [max_le (by linarith : x1 - x ≤ u - x) hy1],
          by linarith [le_min (by linarith : u - x ≤ x2 - x) hy2]⟩
      · rintro ⟨hL, hU⟩
        have h1 : max (x1 - x) ((y2 - y) / s) ≤ u - x := by linarith
        have h2 : u - x ≤ min (x2 - x) ((y1 - y) / s) := by linarith
        exact ⟨by linarith [(max_le_iff.mp h1).1], by linarith [(le_min_iff.mp h2).1],
          (max_le_iff.mp h1).2, (le_min_iff.mp h2).2⟩
    · have hs0 : s = 0 := le_antisymm (not_lt.mp hspos) (not_lt.mp hsneg)
      subst hs0
      simp only [lt_irrefl, ↓reduceIte, zero_mul, add_zero]
      by_cases hy1 : y1 ≤ y <;> by_cases hy2 : y ≤ y2
      · split_ifs
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ => ⟨by linarith, by linarith, hy1, hy2⟩⟩
      · split_ifs
        exact ⟨fun ⟨_, _, _, h2⟩ => (hy2 h2).elim, fun ⟨h1, h2⟩ => by linarith⟩
      · split_ifs
        exact ⟨fun ⟨_, _, h1, _⟩ => (hy1 h1).elim, fun ⟨h1, h2⟩ => by linarith⟩
      · exfalso; linarith

theorem chordLength_eq_integral_indicator {x1 x2 y1 y2 x y s : ℝ}
    (hx0 : 0 ≤ x1) (hx : x1 ≤ x2) (hx1 : x2 ≤ 1) (hy : y1 ≤ y2) :
    chordLength x1 x2 y1 y2 x y s =
      ∫ u in (0 : ℝ)..1,
        if x1 ≤ u ∧ u ≤ x2 ∧ y1 ≤ line x y s u ∧ line x y s u ≤ y2 then (1 : ℝ) else 0 := by
  let L := if 0 < s then max (x1 - x) ((y1 - y) / s)
    else if s < 0 then max (x1 - x) ((y2 - y) / s)
    else if y1 ≤ y then x1 - x else x2 - x + 1
  let U := if 0 < s then min (x2 - x) ((y2 - y) / s)
    else if s < 0 then min (x2 - x) ((y1 - y) / s)
    else if y ≤ y2 then x2 - x else x1 - x - 1
  have hcongr : (fun u => if x1 ≤ u ∧ u ≤ x2 ∧ y1 ≤ line x y s u ∧ line x y s u ≤ y2 then (1 : ℝ) else 0) =
      Set.indicator (Icc (x + L) (x + U)) (fun _ => (1 : ℝ)) := by
    funext u
    simp only [Set.indicator_apply, Set.mem_Icc, mem_chord_interval_iff hx hy, L, U]
  rw [hcongr, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def]
  rw [chordLength_eq_max_sub hx hy]
  change max 0 (U - L) = (volume (Icc 0 1 ∩ Icc (x + L) (x + U))).toReal
  by_cases hLU : x + L ≤ x + U
  · have hsub : Icc (x + L) (x + U) ⊆ Icc (0 : ℝ) 1 := by
      intro u hu
      have hm := (mem_chord_interval_iff hx hy).mpr hu
      exact ⟨hx0.trans hm.1, hm.2.1.trans hx1⟩
    rw [Set.inter_eq_right.mpr hsub, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hLU)]
    rw [max_eq_right (by linarith)]
    ring
  · have hemp : Icc (x + L) (x + U) = ∅ := Set.Icc_eq_empty hLU
    rw [hemp, Set.inter_empty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    exact max_eq_left (by linarith)

theorem sum_chordLength_shrunk_le_one {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin (orderedPieces fullLeaves).length)) (x y s : ℝ) :
    (∑ i ∈ S, chordLength (pieceX1 i) (pieceX2 n i) (pieceY1 i) (pieceY2 n i) x y s) ≤ 1 := by
  let ind (i : Fin (orderedPieces fullLeaves).length) (u : ℝ) : ℝ :=
    if pieceX1 i ≤ u ∧ u ≤ pieceX2 n i ∧ pieceY1 i ≤ line x y s u ∧ line x y s u ≤ pieceY2 n i
    then 1 else 0
  have hint_eq (i : Fin (orderedPieces fullLeaves).length) :
      chordLength (pieceX1 i) (pieceX2 n i) (pieceY1 i) (pieceY2 n i) x y s =
        ∫ u in (0 : ℝ)..1, ind i u := by
    have hb := piece_box_bounds hn i
    exact chordLength_eq_integral_indicator hb.1 (pieceX1_lt_pieceX2 hn i).le hb.2.1.le
      (pieceY1_lt_pieceY2 hn i).le
  have hint_able (i : Fin (orderedPieces fullLeaves).length) :
      IntervalIntegrable (ind i) volume 0 1 := by
    let L := if 0 < s then max (pieceX1 i - x) ((pieceY1 i - y) / s)
      else if s < 0 then max (pieceX1 i - x) ((pieceY2 n i - y) / s)
      else if pieceY1 i ≤ y then pieceX1 i - x else pieceX2 n i - x + 1
    let U := if 0 < s then min (pieceX2 n i - x) ((pieceY2 n i - y) / s)
      else if s < 0 then min (pieceX2 n i - x) ((pieceY1 i - y) / s)
      else if y ≤ pieceY2 n i then pieceX2 n i - x else pieceX1 i - x - 1
    have hcongr : ind i = Set.indicator (Icc (x + L) (x + U)) (fun _ => (1 : ℝ)) := by
      funext u
      simp only [ind, Set.indicator_apply, Set.mem_Icc,
        mem_chord_interval_iff (pieceX1_lt_pieceX2 hn i).le (pieceY1_lt_pieceY2 hn i).le, L, U]
    rw [hcongr]
    exact intervalIntegrable_indicator_Icc (x + L) (x + U) 1
  simp_rw [hint_eq]
  rw [intervalIntegral_finset_sum_zero_one S ind (fun i _ => hint_able i)]
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, (∑ i ∈ S, ind i u) ≤ 1 := by
    intro u _
    by_cases hex : ∃ i ∈ S, ind i u = 1
    · rcases hex with ⟨i0, hi0S, hi0⟩
      have hi0_mem : pieceX1 i0 ≤ u ∧ u ≤ pieceX2 n i0 ∧
          pieceY1 i0 ≤ line x y s u ∧ line x y s u ≤ pieceY2 n i0 := by
        dsimp [ind] at hi0
        split_ifs at hi0 with h
        · exact h
        · exact False.elim (by norm_num at hi0)
      have hzero : ∀ j ∈ S, j ≠ i0 → ind j u = 0 := by
        intro j _ hj0
        dsimp [ind]
        split_ifs with hj_mem
        · exact False.elim (piece_box_disjoint hn hj0 hj_mem hi0_mem)
        · rfl
      have hle_split : ∑ i ∈ S, ind i u =
          (∑ i ∈ S.filter (· = i0), ind i u) + ∑ i ∈ S.filter (· ≠ i0), ind i u := by
        rw [← Finset.sum_filter_add_sum_filter_not S (· = i0)]
      rw [hle_split]
      have h2 : ∑ i ∈ S.filter (· ≠ i0), ind i u = 0 :=
        Finset.sum_eq_zero fun j hj => hzero j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
      have h1 : ∑ i ∈ S.filter (· = i0), ind i u ≤ 1 := by
        have hsub : S.filter (· = i0) ⊆ {i0} := fun j hj =>
          Finset.mem_singleton.mpr (Finset.mem_filter.mp hj).2
        calc
          _ ≤ ∑ i ∈ ({i0} : Finset _), ind i u :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp [ind]; split_ifs <;> norm_num
          _ = 1 := by simp [hi0]
      linarith
    · have hall : ∀ i ∈ S, ind i u = 0 := by
        intro i hi
        dsimp [ind]
        split_ifs with hm
        · exact False.elim (hex ⟨i, hi, by simp [ind, hm]⟩)
        · rfl
      rw [Finset.sum_eq_zero hall]
      norm_num
  calc
    (∫ u in (0 : ℝ)..1, ∑ i ∈ S, ind i u)
        ≤ ∫ _u in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_finset_sum_zero_one S ind fun i _ => hint_able i)
        intervalIntegrable_const hpt
    _ = 1 := by simp

theorem sum_chordLength_shrunk_swap_le_one {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin (orderedPieces fullLeaves).length)) (x y s : ℝ) :
    (∑ i ∈ S, chordLength (pieceY1 i) (pieceY2 n i) (pieceX1 i) (pieceX2 n i) y x s) ≤ 1 := by
  let ind (i : Fin (orderedPieces fullLeaves).length) (v : ℝ) : ℝ :=
    if pieceY1 i ≤ v ∧ v ≤ pieceY2 n i ∧ pieceX1 i ≤ line y x s v ∧ line y x s v ≤ pieceX2 n i
    then 1 else 0
  have hint_eq (i : Fin (orderedPieces fullLeaves).length) :
      chordLength (pieceY1 i) (pieceY2 n i) (pieceX1 i) (pieceX2 n i) y x s =
        ∫ v in (0 : ℝ)..1, ind i v := by
    have hb := piece_box_bounds hn i
    exact chordLength_eq_integral_indicator hb.2.2.1 (pieceY1_lt_pieceY2 hn i).le hb.2.2.2.le
      (pieceX1_lt_pieceX2 hn i).le
  have hint_able (i : Fin (orderedPieces fullLeaves).length) :
      IntervalIntegrable (ind i) volume 0 1 := by
    let L := if 0 < s then max (pieceY1 i - y) ((pieceX1 i - x) / s)
      else if s < 0 then max (pieceY1 i - y) ((pieceX2 n i - x) / s)
      else if pieceX1 i ≤ x then pieceY1 i - y else pieceY2 n i - y + 1
    let U := if 0 < s then min (pieceY2 n i - y) ((pieceX2 n i - x) / s)
      else if s < 0 then min (pieceY2 n i - y) ((pieceX1 i - x) / s)
      else if x ≤ pieceX2 n i then pieceY2 n i - y else pieceY1 i - y - 1
    have hcongr : ind i = Set.indicator (Icc (y + L) (y + U)) (fun _ => (1 : ℝ)) := by
      funext v
      simp only [ind, Set.indicator_apply, Set.mem_Icc,
        mem_chord_interval_iff (pieceY1_lt_pieceY2 hn i).le (pieceX1_lt_pieceX2 hn i).le, L, U]
    rw [hcongr]
    exact intervalIntegrable_indicator_Icc (y + L) (y + U) 1
  simp_rw [hint_eq]
  rw [intervalIntegral_finset_sum_zero_one S ind (fun i _ => hint_able i)]
  have hpt : ∀ v ∈ Icc (0 : ℝ) 1, (∑ i ∈ S, ind i v) ≤ 1 := by
    intro v _
    by_cases hex : ∃ i ∈ S, ind i v = 1
    · rcases hex with ⟨i0, _, hi0⟩
      have hi0_mem : pieceX1 i0 ≤ line y x s v ∧ line y x s v ≤ pieceX2 n i0 ∧
          pieceY1 i0 ≤ v ∧ v ≤ pieceY2 n i0 := by
        dsimp [ind] at hi0
        split_ifs at hi0 with h
        · exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
        · exact False.elim (by norm_num at hi0)
      have hzero : ∀ j ∈ S, j ≠ i0 → ind j v = 0 := by
        intro j _ hj0
        dsimp [ind]
        split_ifs with hj_mem
        · exact False.elim (piece_box_disjoint hn hj0 ⟨hj_mem.2.2.1, hj_mem.2.2.2, hj_mem.1, hj_mem.2.1⟩ hi0_mem)
        · rfl
      have hle_split : ∑ i ∈ S, ind i v =
          (∑ i ∈ S.filter (· = i0), ind i v) + ∑ i ∈ S.filter (· ≠ i0), ind i v := by
        rw [← Finset.sum_filter_add_sum_filter_not S (· = i0)]
      rw [hle_split]
      have h2 : ∑ i ∈ S.filter (· ≠ i0), ind i v = 0 :=
        Finset.sum_eq_zero fun j hj => hzero j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
      have h1 : ∑ i ∈ S.filter (· = i0), ind i v ≤ 1 := by
        have hsub : S.filter (· = i0) ⊆ {i0} := fun j hj =>
          Finset.mem_singleton.mpr (Finset.mem_filter.mp hj).2
        calc
          _ ≤ ∑ i ∈ ({i0} : Finset _), ind i v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp [ind]; split_ifs <;> norm_num
          _ = 1 := by simp [hi0]
      linarith
    · have hall : ∀ i ∈ S, ind i v = 0 := by
        intro i hi
        dsimp [ind]
        split_ifs with hm
        · exact False.elim (hex ⟨i, hi, by simp [ind, hm]⟩)
        · rfl
      rw [Finset.sum_eq_zero hall]
      norm_num
  calc
    (∫ v in (0 : ℝ)..1, ∑ i ∈ S, ind i v)
        ≤ ∫ _v in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_finset_sum_zero_one S ind fun i _ => hint_able i)
        intervalIntegrable_const hpt
    _ = 1 := by simp

private theorem box_floor_eq_of (D n : ℕ) (hn : 0 < n) (p : Piece) {u v : ℝ}
    (hu1 : boxX1 p ≤ u) (hu2 : u ≤ boxX2 D n p)
    (hv1 : boxY1 p ≤ v) (hv2 : v ≤ boxY2 D n p) :
    ⌊96 * u⌋ = (p.col : ℤ) ∧ ⌊96 * v⌋ = (p.row : ℤ) := by
  have heps := shrinkEpsAt_pos D hn
  unfold boxX1 at hu1
  unfold boxX2 boxX2Raw at hu2
  unfold boxY1 at hv1
  unfold boxY2 boxY2Raw at hv2
  constructor
  · apply Int.floor_eq_iff.mpr
    have huL : (p.col : ℝ) / 96 ≤ (clippedLeft p.leaf.depth p.leaf.x p.col : ℝ) := by
      unfold clippedLeft
      have h0 : ((p.col : ℚ) / 96 : ℝ) ≤
          ((max (axisLeft p.leaf.depth p.leaf.x) ((p.col : ℚ) / 96) : ℚ) : ℝ) := by
        exact_mod_cast (le_max_right (axisLeft p.leaf.depth p.leaf.x) ((p.col : ℚ) / 96))
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h0
    have huR : (clippedRight p.leaf.depth p.leaf.x p.col : ℝ) ≤ ((p.col : ℝ) + 1) / 96 := by
      unfold clippedRight
      have h0 : ((min (axisRight p.leaf.depth p.leaf.x) (((p.col : ℚ) + 1) / 96) : ℚ) : ℝ) ≤
          ((((p.col : ℚ) + 1) / 96 : ℚ) : ℝ) := by
        exact_mod_cast (min_le_right (axisRight p.leaf.depth p.leaf.x) (((p.col : ℚ) + 1) / 96))
      simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using h0
    push_cast
    exact ⟨by linarith, by linarith⟩
  · apply Int.floor_eq_iff.mpr
    have hvL : (p.row : ℝ) / 96 ≤ (clippedLeft p.leaf.depth p.leaf.y p.row : ℝ) := by
      unfold clippedLeft
      have h0 : ((p.row : ℚ) / 96 : ℝ) ≤
          ((max (axisLeft p.leaf.depth p.leaf.y) ((p.row : ℚ) / 96) : ℚ) : ℝ) := by
        exact_mod_cast (le_max_right (axisLeft p.leaf.depth p.leaf.y) ((p.row : ℚ) / 96))
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h0
    have hvR : (clippedRight p.leaf.depth p.leaf.y p.row : ℝ) ≤ ((p.row : ℝ) + 1) / 96 := by
      unfold clippedRight
      have h0 : ((min (axisRight p.leaf.depth p.leaf.y) (((p.row : ℚ) + 1) / 96) : ℚ) : ℝ) ≤
          ((((p.row : ℚ) + 1) / 96 : ℚ) : ℝ) := by
        exact_mod_cast (min_le_right (axisRight p.leaf.depth p.leaf.y) (((p.row : ℚ) + 1) / 96))
      simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using h0
    push_cast
    exact ⟨by linarith, by linarith⟩

private theorem tableEntry_natCast (a b : ℕ) :
    tableEntry (a : ℤ) (b : ℤ) = StaticDensityCertificate.entry a b := by
  unfold tableEntry
  rfl

private theorem piece_entry_div_eq (p : Piece) :
    (StaticDensityCertificate.entry p.col p.row : ℝ) / 1000 = (rectangle p).density := by
  unfold rectangle StaticDensityCertificate.density
  push_cast
  rfl

private theorem prefixDensity_eq_pieceEntry {n : ℕ} (hn : 0 < n)
    (s : Fin (orderedPieces fullLeaves).length) {i : Fin (orderedPieces fullLeaves).length}
    (his : i ≤ s) {u v : ℝ}
    (hu1 : pieceX1 i ≤ u) (hu2 : u ≤ pieceX2 n i)
    (hv1 : pieceY1 i ≤ v) (hv2 : v ≤ pieceY2 n i) :
    prefixDensity fullLeaves s (96 * u, 96 * v) =
      (StaticDensityCertificate.entry ((orderedPieces fullLeaves).get i).col
        ((orderedPieces fullLeaves).get i).row : ℝ) := by
  have hreg := piece_closed_mem_region hn i hu1 hu2 hv1 hv2
  have hmem_pref : (96 * u / 96, 96 * v / 96) ∈ prefixRegion fullLeaves s := by
    have h1 : (96 * u / 96, 96 * v / 96) = (u, v) := by ext <;> ring
    rw [h1]
    exact ⟨i, his, hreg⟩
  have hbox := piece_box_bounds hn i
  have hu0 : 0 ≤ u := hbox.1.trans hu1
  have hu_lt1 : u < 1 := hu2.trans_lt hbox.2.1
  have hv0 : 0 ≤ v := hbox.2.2.1.trans hv1
  have hv_lt1 : v < 1 := hv2.trans_lt hbox.2.2.2
  have hin : inGrid (96 * u, 96 * v) := by
    simp only [inGrid, Set.mem_prod, Set.mem_Ico]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨hfl_u, hfl_v⟩ :=
    box_floor_eq_of maxCertDepth n hn ((orderedPieces fullLeaves).get i) hu1 hu2 hv1 hv2
  unfold prefixDensity
  rw [Set.indicator_of_mem (by simpa only [Set.mem_preimage] using hmem_pref)]
  unfold gridDensity
  simp only [hin, ↓reduceIte, hfl_u, hfl_v]
  rw [tableEntry_natCast]

private theorem sum_disjoint_boxes_chord_le {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (X1 X2 Y1 Y2 W : ι → ℝ) (g : ℝ → ℝ) (x y slope : ℝ)
    (hX : ∀ i ∈ S, 0 ≤ X1 i ∧ X1 i ≤ X2 i ∧ X2 i ≤ 1)
    (hY : ∀ i ∈ S, Y1 i ≤ Y2 i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ u,
      (X1 i ≤ u ∧ u ≤ X2 i ∧ Y1 i ≤ line x y slope u ∧ line x y slope u ≤ Y2 i) →
      ¬(X1 j ≤ u ∧ u ≤ X2 j ∧ Y1 j ≤ line x y slope u ∧ line x y slope u ≤ Y2 j))
    (hg_int : IntervalIntegrable g volume 0 1)
    (hpt_0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ g u)
    (hpt_hit : ∀ i ∈ S, ∀ u ∈ Icc (0 : ℝ) 1,
      (X1 i ≤ u ∧ u ≤ X2 i ∧ Y1 i ≤ line x y slope u ∧ line x y slope u ≤ Y2 i) → W i ≤ g u) :
    (∑ i ∈ S, W i * chordLength (X1 i) (X2 i) (Y1 i) (Y2 i) x y slope) ≤
      ∫ u in (0 : ℝ)..1, g u := by
  let term (i : ι) (u : ℝ) : ℝ :=
    if X1 i ≤ u ∧ u ≤ X2 i ∧ Y1 i ≤ line x y slope u ∧ line x y slope u ≤ Y2 i then W i else 0
  have hterm_int : ∀ i ∈ S,
      W i * chordLength (X1 i) (X2 i) (Y1 i) (Y2 i) x y slope =
        ∫ u in (0 : ℝ)..1, term i u := by
    intro i hi
    have hx := hX i hi
    rw [chordLength_eq_integral_indicator hx.1 hx.2.1 hx.2.2 (hY i hi)]
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext u; dsimp [term]; split_ifs <;> ring
  have hterm_able : ∀ i ∈ S, IntervalIntegrable (term i) volume 0 1 := by
    intro i hi
    let L := if 0 < slope then max (X1 i - x) ((Y1 i - y) / slope)
      else if slope < 0 then max (X1 i - x) ((Y2 i - y) / slope)
      else if Y1 i ≤ y then X1 i - x else X2 i - x + 1
    let U := if 0 < slope then min (X2 i - x) ((Y2 i - y) / slope)
      else if slope < 0 then min (X2 i - x) ((Y1 i - y) / slope)
      else if y ≤ Y2 i then X2 i - x else X1 i - x - 1
    have hcongr : term i = Set.indicator (Icc (x + L) (x + U)) (fun _ => W i) := by
      funext u
      simp only [term, Set.indicator_apply, Set.mem_Icc,
        mem_chord_interval_iff (hX i hi).2.1 (hY i hi), L, U]
    rw [hcongr]
    exact intervalIntegrable_indicator_Icc (x + L) (x + U) (W i)
  rw [Finset.sum_congr rfl hterm_int]
  rw [intervalIntegral_finset_sum_zero_one S term hterm_able]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (intervalIntegrable_finset_sum_zero_one S term hterm_able) hg_int ?_
  intro u hu
  by_cases hex : ∃ i ∈ S,
      X1 i ≤ u ∧ u ≤ X2 i ∧ Y1 i ≤ line x y slope u ∧ line x y slope u ≤ Y2 i
  · rcases hex with ⟨i0, hi0S, hi0_mem⟩
    have hzero : ∀ j ∈ S, j ≠ i0 → term j u = 0 := by
      intro j hj hj0
      dsimp [term]
      split_ifs with hj_mem
      · exact False.elim (hdisj i0 hi0S j hj hj0.symm u hi0_mem hj_mem)
      · rfl
    have hsum_eq : ∑ i ∈ S, term i u = W i0 := by
      rw [← Finset.sum_filter_add_sum_filter_not S (· = i0)]
      have h2 : ∑ i ∈ S.filter (· ≠ i0), term i u = 0 :=
        Finset.sum_eq_zero fun j hj => hzero j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
      have h1 : ∑ i ∈ S.filter (· = i0), term i u = W i0 := by
        have hfilt : S.filter (· = i0) = {i0} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨And.right, fun h => ⟨h ▸ hi0S, h⟩⟩
        rw [hfilt, Finset.sum_singleton]
        dsimp only [term]
        simp only [hi0_mem, and_self, ↓reduceIte]
      rw [h1, h2, add_zero]
    rw [hsum_eq]
    exact hpt_hit i0 hi0S u hu hi0_mem
  · push Not at hex
    have hzero : ∀ i ∈ S, term i u = 0 := fun i hi => by
      dsimp [term]
      split_ifs with hm
      · exact False.elim (not_le_of_gt (hex i hi hm.1 hm.2.1 hm.2.2.1) hm.2.2.2)
      · rfl
    rw [Finset.sum_eq_zero hzero]
    exact hpt_0 u hu

private theorem chart_eq_integral_div_1000
    (s : Fin (orderedPieces fullLeaves).length) (x y slope : ℝ) :
    chart (prefixDensity fullLeaves s) (96 * x) (96 * y) slope =
      ∫ u in (0 : ℝ)..1, prefixDensity fullLeaves s (96 * u, 96 * line x y slope u) / 1000 := by
  unfold chart
  have hline (u : ℝ) : line (96 * x) (96 * y) slope (96 * u) = 96 * line x y slope u := by
    unfold line; ring
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun t => prefixDensity fullLeaves s (t, line (96 * x) (96 * y) slope t))
    (a := (0 : ℝ)) (b := 1) (by norm_num : (96 : ℝ) ≠ 0)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have h96 : (∫ u in (0 : ℝ)..96, prefixDensity fullLeaves s (u, line (96 * x) (96 * y) slope u)) =
      96 * ∫ u in (0 : ℝ)..1, prefixDensity fullLeaves s (96 * u, 96 * line x y slope u) := by
    have h1 : (∫ u in (0 : ℝ)..1, prefixDensity fullLeaves s (96 * u, 96 * line x y slope u)) =
        ∫ u in (0 : ℝ)..1, prefixDensity fullLeaves s (96 * u, line (96 * x) (96 * y) slope (96 * u)) := by
      congr 1; funext u; rw [hline u]
    rw [h1, hsub]
    field_simp
  rw [h96]
  rw [show (96 * ∫ u in (0 : ℝ)..1, prefixDensity fullLeaves s (96 * u, 96 * line x y slope u)) / 96000 =
      (∫ u in (0 : ℝ)..1, prefixDensity fullLeaves s (96 * u, 96 * line x y slope u)) / 1000 by ring]
  rw [← intervalIntegral.integral_div]

private theorem chart_swap_eq_integral_div_1000
    (s : Fin (orderedPieces fullLeaves).length) (x y slope : ℝ) :
    chart (prefixDensity fullLeaves s ∘ Prod.swap) (96 * y) (96 * x) slope =
      ∫ v in (0 : ℝ)..1, prefixDensity fullLeaves s (96 * line y x slope v, 96 * v) / 1000 := by
  unfold chart
  have hline (v : ℝ) : line (96 * y) (96 * x) slope (96 * v) = 96 * line y x slope v := by
    unfold line; ring
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun t => (prefixDensity fullLeaves s ∘ Prod.swap) (t, line (96 * y) (96 * x) slope t))
    (a := (0 : ℝ)) (b := 1) (by norm_num : (96 : ℝ) ≠ 0)
  simp only [mul_zero, mul_one, smul_eq_mul, Function.comp_def, Prod.swap_prod_mk] at hsub ⊢
  have h96 : (∫ t in (0 : ℝ)..96, prefixDensity fullLeaves s (line (96 * y) (96 * x) slope t, t)) =
      96 * ∫ v in (0 : ℝ)..1, prefixDensity fullLeaves s (96 * line y x slope v, 96 * v) := by
    have h1 : (∫ v in (0 : ℝ)..1, prefixDensity fullLeaves s (96 * line y x slope v, 96 * v)) =
        ∫ v in (0 : ℝ)..1, prefixDensity fullLeaves s (line (96 * y) (96 * x) slope (96 * v), 96 * v) := by
      congr 1; funext v; rw [hline v]
    rw [h1, hsub]
    field_simp
  rw [h96]
  rw [show (96 * ∫ v in (0 : ℝ)..1, prefixDensity fullLeaves s (96 * line y x slope v, 96 * v)) / 96000 =
      (∫ v in (0 : ℝ)..1, prefixDensity fullLeaves s (96 * line y x slope v, 96 * v)) / 1000 by ring]
  rw [← intervalIntegral.integral_div]

private theorem prefix_g_le_chart {n : ℕ} (hn : 0 < n)
    (s : Fin (orderedPieces fullLeaves).length) (x y slope : ℝ) :
    (∑ i ∈ Finset.Iic s,
        pieceW i * chordLength (pieceX1 i) (pieceX2 n i) (pieceY1 i) (pieceY2 n i) x y slope) ≤
      chart (prefixDensity fullLeaves s) (96 * x) (96 * y) slope := by
  rw [chart_eq_integral_div_1000 s x y slope]
  have hmeas_pref := prefixDensity_measurable fullLeaves s
  have hbd_pref := prefixDensity_bounds fullLeaves s
  have hchart_able : IntervalIntegrable
      (fun u => prefixDensity fullLeaves s (96 * u, 96 * line x y slope u) / 1000) volume 0 1 := by
    have hcomp : Measurable (fun u => prefixDensity fullLeaves s (96 * u, 96 * line x y slope u) / 1000) := by
      refine (hmeas_pref.comp ?_).div_const 1000
      unfold line; fun_prop
    apply (intervalIntegrable_const (μ := volume) (c := (2918 : ℝ) / 1000)).mono_fun hcomp.aestronglyMeasurable
    refine ae_of_all _ fun u => ?_
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hbd_pref _).1 (by norm_num)),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2918 / 1000)]
    exact div_le_div_of_nonneg_right (hbd_pref _).2 (by norm_num)
  refine sum_disjoint_boxes_chord_le (Finset.Iic s) pieceX1 (pieceX2 n) pieceY1 (pieceY2 n) pieceW
    (fun u => prefixDensity fullLeaves s (96 * u, 96 * line x y slope u) / 1000) x y slope
    (fun i _ => ⟨(piece_box_bounds hn i).1, (pieceX1_lt_pieceX2 hn i).le, (piece_box_bounds hn i).2.1.le⟩)
    (fun i _ => (pieceY1_lt_pieceY2 hn i).le)
    (fun i _ j _ hij u hi hj => piece_box_disjoint hn hij hi hj)
    hchart_able
    (fun u _ => div_nonneg (hbd_pref _).1 (by norm_num))
    (fun i hi u _ hmem => by
      have he := prefixDensity_eq_pieceEntry hn s (Finset.mem_Iic.mp hi)
        hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2
      rw [he, piece_entry_div_eq]
      unfold pieceW
      exact le_rfl)

private theorem prefix_g_swap_le_chart {n : ℕ} (hn : 0 < n)
    (s : Fin (orderedPieces fullLeaves).length) (x y slope : ℝ) :
    (∑ i ∈ Finset.Iic s,
        pieceW i * chordLength (pieceY1 i) (pieceY2 n i) (pieceX1 i) (pieceX2 n i) y x slope) ≤
      chart (prefixDensity fullLeaves s ∘ Prod.swap) (96 * y) (96 * x) slope := by
  rw [chart_swap_eq_integral_div_1000 s x y slope]
  have hmeas_pref := prefixDensity_measurable fullLeaves s
  have hbd_pref := prefixDensity_bounds fullLeaves s
  have hchart_able : IntervalIntegrable
      (fun v => prefixDensity fullLeaves s (96 * line y x slope v, 96 * v) / 1000) volume 0 1 := by
    have hcomp : Measurable (fun v => prefixDensity fullLeaves s (96 * line y x slope v, 96 * v) / 1000) := by
      refine (hmeas_pref.comp ?_).div_const 1000
      unfold line; fun_prop
    apply (intervalIntegrable_const (μ := volume) (c := (2918 : ℝ) / 1000)).mono_fun hcomp.aestronglyMeasurable
    refine ae_of_all _ fun v => ?_
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hbd_pref _).1 (by norm_num)),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2918 / 1000)]
    exact div_le_div_of_nonneg_right (hbd_pref _).2 (by norm_num)
  refine sum_disjoint_boxes_chord_le (Finset.Iic s) pieceY1 (pieceY2 n) pieceX1 (pieceX2 n) pieceW
    (fun v => prefixDensity fullLeaves s (96 * line y x slope v, 96 * v) / 1000) y x slope
    (fun i _ => ⟨(piece_box_bounds hn i).2.2.1, (pieceY1_lt_pieceY2 hn i).le, (piece_box_bounds hn i).2.2.2.le⟩)
    (fun i _ => (pieceX1_lt_pieceX2 hn i).le)
    (fun i _ j _ hij v hi hj =>
      piece_box_disjoint hn hij ⟨hi.2.2.1, hi.2.2.2, hi.1, hi.2.1⟩ ⟨hj.2.2.1, hj.2.2.2, hj.1, hj.2.1⟩)
    hchart_able
    (fun v _ => div_nonneg (hbd_pref _).1 (by norm_num))
    (fun i hi v _ hmem => by
      have he := prefixDensity_eq_pieceEntry hn s (Finset.mem_Iic.mp hi)
        hmem.2.2.1 hmem.2.2.2 hmem.1 hmem.2.1
      rw [he, piece_entry_div_eq]
      unfold pieceW
      exact le_rfl)

theorem shrunk_alpha_le_future_bounds
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds)
    {n : ℕ} (hn : 0 < n) {s r : Fin (orderedPieces fullLeaves).length} (hsr : s ≤ r)
    {vx vy : ℤ} (_hx0 : 0 ≤ vx) (_hx1 : vx < n) (_hy0 : 0 ≤ vy) (_hy1 : vy < n)
    (hcov : ((vx : ℝ) / n, (vy : ℝ) / n) ∈
      NibbleRectanglePlan.region (rectangle ((orderedPieces fullLeaves).get r))) :
    let x := (vx : ℝ) / n
    let y := (vy : ℝ) / n
    let F1 := fun slope : ℝ => (∑ i ∈ Finset.Iic s,
      pieceW i * chordLength (pieceX1 i) (pieceX2 n i) (pieceY1 i) (pieceY2 n i) x y slope) ^ 2
    let F2 := fun slope : ℝ => (∑ i ∈ Finset.Iic s,
      pieceW i * chordLength (pieceY1 i) (pieceY2 n i) (pieceX1 i) (pieceX2 n i) y x slope) ^ 2
    (3 / Real.pi ^ 2) * ((∫ slope in (-1 : ℝ)..1, F1 slope) + (∫ slope in (-1 : ℝ)..1, F2 slope)) ≤
      249 / 250 := by
  intro x y F1 F2
  have hb1 : ∀ i ∈ Finset.Iic s, pieceX1 i ≤ pieceX2 n i := fun i _ => (pieceX1_lt_pieceX2 hn i).le
  have hb2 : ∀ i ∈ Finset.Iic s, pieceY1 i ≤ pieceY2 n i := fun i _ => (pieceY1_lt_pieceY2 hn i).le
  have hwb : ∀ i ∈ Finset.Iic s, |pieceW i| ≤ densityBound0 := fun i _ => by
    rw [abs_of_nonneg (pieceW_nonneg i)]; exact pieceW_le_bound i
  have hB : 0 ≤ densityBound0 := by norm_num [densityBound0]
  have hF1_int : IntervalIntegrable F1 volume (-1) 1 := by
    simpa [F1] using intervalIntegrable_piecewise_chord_sq (Finset.Iic s) pieceX1 (pieceX2 n)
      pieceY1 (pieceY2 n) pieceW x y densityBound0 hB hb1 hwb
      (fun sl _ => sum_chordLength_shrunk_le_one hn _ x y sl)
  have hF2_int : IntervalIntegrable F2 volume (-1) 1 := by
    simpa [F2] using intervalIntegrable_piecewise_chord_sq (Finset.Iic s) pieceY1 (pieceY2 n)
      pieceX1 (pieceX2 n) pieceW y x densityBound0 hB hb2 hwb
      (fun sl _ => sum_chordLength_shrunk_swap_le_one hn _ x y sl)
  have hch1_int : IntervalIntegrable (fun sl => chart (prefixDensity fullLeaves s) (96 * x) (96 * y) sl ^ 2)
      volume (-1) 1 := by
    have hm := prefixDensity_measurable fullLeaves s
    have h1 := prefixDensity_bounds fullLeaves s
    have hprod : Measurable (fun p : ℝ × ℝ => prefixDensity fullLeaves s (p.2, line (96 * x) (96 * y) p.1 p.2)) :=
      hm.comp (by unfold line; fun_prop)
    have hint := hprod.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 96))
    have hch : Measurable (chart (prefixDensity fullLeaves s) (96 * x) (96 * y)) := by
      unfold chart
      simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 96)]
      exact hint.measurable.div_const (96000 : ℝ)
    apply (intervalIntegrable_const (c := ((1459 : ℝ) / 500) ^ 2)).mono_fun
      (hch.pow_const (2 : ℕ)).aestronglyMeasurable
    refine ae_of_all _ fun sl => ?_
    have hnn : 0 ≤ chart (prefixDensity fullLeaves s) (96 * x) (96 * y) sl := by
      unfold chart
      exact div_nonneg (intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun u => (h1 _).1)) (by norm_num)
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    apply pow_le_pow_left₀ hnn _ 2
    have harg1 : Measurable (fun u => (u, line (96 * x) (96 * y) sl u)) := by
      unfold line; fun_prop
    have hi := intervalIntegral.integral_mono (by norm_num : (0 : ℝ) ≤ 96)
      ((intervalIntegrable_const (μ := volume) (c := (2918 : ℝ))).mono_fun
        (hm.comp harg1).aestronglyMeasurable
        (ae_of_all _ fun u => by
          dsimp only [Function.comp_def]
          rw [Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (h1 _).1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2918)]
          exact (h1 _).2))
      (intervalIntegrable_const (μ := volume) (c := (2918 : ℝ))) (fun u => (h1 _).2)
    unfold chart
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 96000)).mpr
    norm_num at hi ⊢
    exact hi
  have hch2_int : IntervalIntegrable (fun sl => chart (prefixDensity fullLeaves s ∘ Prod.swap) (96 * y) (96 * x) sl ^ 2)
      volume (-1) 1 := by
    have hm : Measurable (prefixDensity fullLeaves s ∘ Prod.swap) :=
      (prefixDensity_measurable fullLeaves s).comp measurable_swap
    have h1 : ∀ z, 0 ≤ (prefixDensity fullLeaves s ∘ Prod.swap) z ∧
        (prefixDensity fullLeaves s ∘ Prod.swap) z ≤ 2918 :=
      fun z => prefixDensity_bounds fullLeaves s z.swap
    have hprod : Measurable (fun p : ℝ × ℝ =>
        (prefixDensity fullLeaves s ∘ Prod.swap) (p.2, line (96 * y) (96 * x) p.1 p.2)) :=
      hm.comp (by unfold line; fun_prop)
    have hint := hprod.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 96))
    have hch : Measurable (chart (prefixDensity fullLeaves s ∘ Prod.swap) (96 * y) (96 * x)) := by
      unfold chart
      simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 96)]
      exact hint.measurable.div_const (96000 : ℝ)
    apply (intervalIntegrable_const (c := ((1459 : ℝ) / 500) ^ 2)).mono_fun
      (hch.pow_const (2 : ℕ)).aestronglyMeasurable
    refine ae_of_all _ fun sl => ?_
    have hnn : 0 ≤ chart (prefixDensity fullLeaves s ∘ Prod.swap) (96 * y) (96 * x) sl := by
      unfold chart
      exact div_nonneg (intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun u => (h1 _).1)) (by norm_num)
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    apply pow_le_pow_left₀ hnn _ 2
    have harg2 : Measurable (fun u => (u, line (96 * y) (96 * x) sl u)) := by
      unfold line; fun_prop
    have hi := intervalIntegral.integral_mono (by norm_num : (0 : ℝ) ≤ 96)
      ((intervalIntegrable_const (μ := volume) (c := (2918 : ℝ))).mono_fun
        (hm.comp harg2).aestronglyMeasurable
        (ae_of_all _ fun u => by
          dsimp only [Function.comp_def]
          rw [Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (prefixDensity_bounds fullLeaves s _).1,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2918)]
          exact (prefixDensity_bounds fullLeaves s _).2))
      (intervalIntegrable_const (μ := volume) (c := (2918 : ℝ))) (fun u => (h1 _).2)
    unfold chart
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 96000)).mpr
    norm_num at hi ⊢
    exact hi
  have hint1 : (∫ sl in (-1 : ℝ)..1, F1 sl) ≤
      ∫ sl in (-1 : ℝ)..1, chart (prefixDensity fullLeaves s) (96 * x) (96 * y) sl ^ 2 := by
    refine intervalIntegral.integral_mono (by norm_num) hF1_int hch1_int fun sl => ?_
    have hnn : 0 ≤ ∑ i ∈ Finset.Iic s,
        pieceW i * chordLength (pieceX1 i) (pieceX2 n i) (pieceY1 i) (pieceY2 n i) x y sl :=
      Finset.sum_nonneg fun i hi => mul_nonneg (pieceW_nonneg i) (chordLength_bounds (hb1 i hi)).1
    exact pow_le_pow_left₀ hnn (prefix_g_le_chart hn s x y sl) 2
  have hint2 : (∫ sl in (-1 : ℝ)..1, F2 sl) ≤
      ∫ sl in (-1 : ℝ)..1, chart (prefixDensity fullLeaves s ∘ Prod.swap) (96 * y) (96 * x) sl ^ 2 := by
    refine intervalIntegral.integral_mono (by norm_num) hF2_int hch2_int fun sl => ?_
    have hnn : 0 ≤ ∑ i ∈ Finset.Iic s,
        pieceW i * chordLength (pieceY1 i) (pieceY2 n i) (pieceX1 i) (pieceX2 n i) y x sl :=
      Finset.sum_nonneg fun i hi => mul_nonneg (pieceW_nonneg i) (chordLength_bounds (hb2 i hi)).1
    exact pow_le_pow_left₀ hnn (prefix_g_swap_le_chart hn s x y sl) 2
  have hleaf := halfOpen_of_piece hcov
  have hleaf_cov : ((orderedPieces fullLeaves).get r).leaf.Covers x y :=
    ⟨hleaf.1, hleaf.2.1.le, hleaf.2.2.1, hleaf.2.2.2.le⟩
  have halpha := future_prefix_alpha_of_source_bounds hBounds hsr hleaf_cov
  unfold chartAlpha alpha at halpha
  have hpi : (0 : ℝ) ≤ 3 / Real.pi ^ 2 := by positivity
  calc
    (3 / Real.pi ^ 2) * ((∫ sl in (-1 : ℝ)..1, F1 sl) + (∫ sl in (-1 : ℝ)..1, F2 sl))
        ≤ (3 / Real.pi ^ 2) *
            ((∫ sl in (-1 : ℝ)..1, chart (prefixDensity fullLeaves s) (96 * x) (96 * y) sl ^ 2) +
              (∫ sl in (-1 : ℝ)..1, chart (prefixDensity fullLeaves s ∘ Prod.swap) (96 * y) (96 * x) sl ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hint1 hint2) hpi
    _ ≤ 249 / 250 := halpha

end ContinuousBridge

section DiscreteLoadBridge

private theorem rounds_take_sum_le (stages₀ : List Stage) (scale : ℝ) (hs : 0 < scale)
    (hnn : ∀ st ∈ stages₀, 0 ≤ st.density) (q s : ℕ) (hsl : s < stages₀.length)
    (hq : q ≤ (rounds scale (stages₀.take (s + 1))).length)
    (f : Finset Point → ℝ) (hf : ∀ rect, 0 ≤ f rect) :
    (∑ j ∈ Finset.range q,
        let r := (rounds scale stages₀)[j]?.getD ⟨∅, 0⟩
        r.density * f r.rectangle) ≤
      ∑ i ∈ Finset.Iic (⟨s, hsl⟩ : Fin stages₀.length),
        (stages₀.get i).density * f (stages₀.get i).rectangle := by
  let rs := rounds scale stages₀
  let pref := rounds scale (stages₀.take (s + 1))
  have hsplit : rs = pref ++ rounds scale (stages₀.drop (s + 1)) := by
    unfold rs pref rounds
    rw [← List.flatMap_append, List.take_append_drop]
  have hget_eq : ∀ j ∈ Finset.range q, rs[j]? = pref[j]? := by
    intro j hj
    have hjq := (Finset.mem_range.mp hj).trans_le hq
    rw [hsplit]
    exact List.getElem?_append_left hjq
  have hsum_pref : (∑ j ∈ Finset.range q, (rs[j]?.getD ⟨∅, 0⟩).density * f (rs[j]?.getD ⟨∅, 0⟩).rectangle) ≤
      ∑ j ∈ Finset.range pref.length, (pref[j]?.getD ⟨∅, 0⟩).density * f (pref[j]?.getD ⟨∅, 0⟩).rectangle := by
    calc
      _ = ∑ j ∈ Finset.range q, (pref[j]?.getD ⟨∅, 0⟩).density * f (pref[j]?.getD ⟨∅, 0⟩).rectangle := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hget_eq j hj]
      _ ≤ ∑ j ∈ Finset.range pref.length,
            (pref[j]?.getD ⟨∅, 0⟩).density * f (pref[j]?.getD ⟨∅, 0⟩).rectangle := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq) fun j hj _ => ?_
        have hmem : pref[j]?.getD ⟨∅, 0⟩ ∈ pref := by
          have hj_lt : j < pref.length := Finset.mem_range.mp hj
          rw [List.getElem?_eq_getElem hj_lt, Option.getD_some]
          exact List.getElem_mem hj_lt
        exact mul_nonneg (all_round_densities_nonneg scale _ (fun st hst => hnn st (List.mem_of_mem_take hst)) _ hmem) (hf _)
  have hmap_eq : (∑ j ∈ Finset.range pref.length,
      (pref[j]?.getD ⟨∅, 0⟩).density * f (pref[j]?.getD ⟨∅, 0⟩).rectangle) =
      ((stages₀.take (s + 1)).map (fun st => st.density * f st.rectangle)).sum := by
    rw [sum_getD_eq_sum_map pref ⟨∅, 0⟩ (fun st => st.density * f st.rectangle)]
    exact refinement_preserves_sum scale hs (stages₀.take (s + 1))
      (fun st hst => hnn st (List.mem_of_mem_take hst)) f
  have htake_eq : ((stages₀.take (s + 1)).map (fun st => st.density * f st.rectangle)).sum =
      ∑ i ∈ Finset.Iic (⟨s, hsl⟩ : Fin stages₀.length),
        (stages₀.get i).density * f (stages₀.get i).rectangle := by
    rw [← sum_getD_eq_sum_map (stages₀.take (s + 1)) ⟨∅, 0⟩ (fun st => st.density * f st.rectangle)]
    have hlen : (stages₀.take (s + 1)).length = s + 1 := List.length_take_of_le (by omega)
    rw [hlen]
    have hbij : (∑ i ∈ Finset.Iic (⟨s, hsl⟩ : Fin stages₀.length),
        (stages₀.get i).density * f (stages₀.get i).rectangle) =
        ∑ k ∈ Finset.range (s + 1),
          ((stages₀.take (s + 1))[k]?.getD ⟨∅, 0⟩).density *
            f ((stages₀.take (s + 1))[k]?.getD ⟨∅, 0⟩).rectangle := by
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · intro i hi
        have his : i.val ≤ s := Fin.le_def.mp (Finset.mem_Iic.mp hi)
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le his)
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro k hk
        have hklt : k < s + 1 := Finset.mem_range.mp hk
        exact ⟨⟨k, hklt.trans_le hsl⟩, Finset.mem_Iic.mpr (Nat.le_of_lt_succ hklt), rfl⟩
      · intro i hi
        have his : i.val ≤ s := Fin.le_def.mp (Finset.mem_Iic.mp hi)
        have hklt : i.val < (stages₀.take (s + 1)).length := by rw [hlen]; exact Nat.lt_succ_of_le his
        rw [List.getElem?_eq_getElem hklt, Option.getD_some, List.getElem_take]
        rfl
    exact hbij.symm
  exact hsum_pref.trans (hmap_eq.trans htake_eq).le

noncomputable def pieceEndRound (n : ℕ) (s : Fin (orderedPieces fullLeaves).length) : ℕ :=
  (subdividedStages (((orderedPieces fullLeaves).map (fun p => latticeStage n (rectangle p))).take (s.val + 1)) eta0 n).length

private theorem line_count_eq_shrunk_horiz {n : ℕ} (hn : 0 < n) (v : Point)
    (hv : v ∈ RawNibbleTarget.grid n) (i : Fin (orderedPieces fullLeaves).length)
    {a : ℕ} {b : ℤ} (ha : 0 < a) (hcop : Nat.Coprime a b.natAbs) :
    ((lineVertices (RawNibbleTarget.grid n ∩
      (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v (a, b)).card : ℝ) =
      (((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
        pieceX1 i * n ≤ (v.1 + t * a : ℤ) ∧ (v.1 + t * a : ℤ) ≤ pieceX2 n i * n ∧
        pieceY1 i * n ≤ (v.2 + t * b : ℤ) ∧ (v.2 + t * b : ℤ) ≤ pieceY2 n i * n).card : ℝ) := by
  congr 1
  let lhsSet := lineVertices (RawNibbleTarget.grid n ∩
    (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v (a, b)
  let rhsSet := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
    pieceX1 i * n ≤ (v.1 + t * a : ℤ) ∧ (v.1 + t * a : ℤ) ≤ pieceX2 n i * n ∧
    pieceY1 i * n ≤ (v.2 + t * b : ℤ) ∧ (v.2 + t * b : ℤ) ≤ pieceY2 n i * n
  change lhsSet.card = rhsSet.card
  obtain ⟨hvx0, hvx1, _, _⟩ := (RawNibbleTarget.mem_grid_iff n v).mp hv
  refine Finset.card_bij (fun w _ => (w.1 - v.1) / (a : ℤ)) ?_ ?_ ?_
  · intro w hw
    dsimp only [lhsSet] at hw
    unfold lineVertices at hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hw_int, hdet⟩ := hw
    obtain ⟨hwgrid, hwrect⟩ := Finset.mem_inter.mp hw_int
    obtain ⟨hwx0, hwx1, _, _⟩ := (RawNibbleTarget.mem_grid_iff n w).mp hwgrid
    have hw_reg := ((mem_latticeStage n _ w).mp hwrect).2
    have hdet' : (a : ℤ) * (w.2 - v.2) - b * (w.1 - v.1) = 0 := hdet
    have ha_dvd : (a : ℤ) ∣ b * (w.1 - v.1) := ⟨w.2 - v.2, by linarith⟩
    have hcop_int : IsCoprime (a : ℤ) b := Int.isCoprime_iff_nat_coprime.mpr hcop
    have hdvd_x : (a : ℤ) ∣ (w.1 - v.1) := hcop_int.dvd_of_dvd_mul_left ha_dvd
    rcases hdvd_x with ⟨t, ht⟩
    have ht_eq : (w.1 - v.1) / (a : ℤ) = t := by
      rw [ht]
      exact Int.mul_ediv_cancel_left t (by exact_mod_cast ha.ne')
    rw [ht_eq]
    have hwy : w.2 - v.2 = t * b := by
      have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
      have hmul : (a : ℤ) * (w.2 - v.2) = (a : ℤ) * (t * b) := by
        calc
          (a : ℤ) * (w.2 - v.2) = b * (w.1 - v.1) := by linarith
          _ = b * ((a : ℤ) * t) := by rw [ht]
          _ = (a : ℤ) * (t * b) := by ring
      exact mul_left_cancel₀ haZ hmul
    have hw1_eq : w.1 = v.1 + t * a := by linarith
    have hw2_eq : w.2 = v.2 + t * b := by linarith
    have ht_lo : -(n : ℤ) ≤ t := by
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
      nlinarith
    have ht_hi : t ≤ (n : ℤ) := by
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
      nlinarith
    have hshr := (piece_lattice_iff_shrunk hn i w.1 w.2).mpr hw_reg
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨ht_lo, ht_hi⟩, ?_⟩
    rw [← hw1_eq, ← hw2_eq]
    exact hshr
  · intro w1 hw1 w2 hw2 heq
    dsimp only [lhsSet] at hw1 hw2
    unfold lineVertices at hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    have hdet1 : (a : ℤ) * (w1.2 - v.2) - b * (w1.1 - v.1) = 0 := hw1.2
    have hdet2 : (a : ℤ) * (w2.2 - v.2) - b * (w2.1 - v.1) = 0 := hw2.2
    have hcop_int : IsCoprime (a : ℤ) b := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
    have hdvd1 : (a : ℤ) ∣ (w1.1 - v.1) :=
      hcop_int.dvd_of_dvd_mul_left ⟨w1.2 - v.2, by linarith⟩
    have hdvd2 : (a : ℤ) ∣ (w2.1 - v.1) :=
      hcop_int.dvd_of_dvd_mul_left ⟨w2.2 - v.2, by linarith⟩
    rcases hdvd1 with ⟨t1, ht1⟩
    rcases hdvd2 with ⟨t2, ht2⟩
    have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have ht12 : t1 = t2 := by
      have h1 : (w1.1 - v.1) / (a : ℤ) = t1 := by rw [ht1]; exact Int.mul_ediv_cancel_left t1 haZ
      have h2 : (w2.1 - v.1) / (a : ℤ) = t2 := by rw [ht2]; exact Int.mul_ediv_cancel_left t2 haZ
      rw [h1, h2] at heq
      exact heq
    have hx_eq : w1.1 = w2.1 := by rw [ht12] at ht1; linarith [ht1, ht2]
    have hy_eq : w1.2 = w2.2 := by
      have h1 : (a : ℤ) * (w1.2 - v.2) = b * (w1.1 - v.1) := by linarith [hw1.2]
      have h2 : (a : ℤ) * (w2.2 - v.2) = b * (w2.1 - v.1) := by linarith [hw2.2]
      have hmul : (a : ℤ) * (w1.2 - v.2) = (a : ℤ) * (w2.2 - v.2) := by rw [h1, h2, hx_eq]
      have hdiff := mul_left_cancel₀ haZ hmul
      linarith
    exact Prod.ext hx_eq hy_eq
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    let w : Point := (v.1 + t * a, v.2 + t * b)
    have hw_reg := (piece_lattice_iff_shrunk hn i w.1 w.2).mp ht.2
    have hw_grid : w ∈ RawNibbleTarget.grid n := by
      have hb := piece_box_bounds hn i
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hwx0R : (0 : ℝ) ≤ (w.1 : ℝ) :=
        (mul_nonneg hb.1 hnR.le).trans ht.2.1
      have hwx1R : (w.1 : ℝ) < (n : ℝ) := by
        have h := ht.2.2.1
        have hlt1 : pieceX2 n i * (n : ℝ) < (n : ℝ) := by nlinarith [hb.2.1, hnR]
        exact h.trans_lt hlt1
      have hwy0R : (0 : ℝ) ≤ (w.2 : ℝ) :=
        (mul_nonneg hb.2.2.1 hnR.le).trans ht.2.2.2.1
      have hwy1R : (w.2 : ℝ) < (n : ℝ) := by
        have h := ht.2.2.2.2
        have hlt1 : pieceY2 n i * (n : ℝ) < (n : ℝ) := by nlinarith [hb.2.2.2, hnR]
        exact h.trans_lt hlt1
      exact (RawNibbleTarget.mem_grid_iff n w).mpr
        ⟨by exact_mod_cast hwx0R, by exact_mod_cast hwx1R,
         by exact_mod_cast hwy0R, by exact_mod_cast hwy1R⟩
    refine ⟨w, ?_, ?_⟩
    · dsimp only [lhsSet]
      unfold lineVertices
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_inter.mpr ⟨hw_grid, (mem_latticeStage n _ w).mpr ⟨hw_grid, hw_reg⟩⟩, ?_⟩
      change (a : ℤ) * ((v.2 + t * b) - v.2) - b * ((v.1 + t * a) - v.1) = 0
      ring
    · change (v.1 + t * a - v.1) / (a : ℤ) = t
      have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
      rw [add_sub_cancel_left]
      exact Int.mul_ediv_cancel t haZ

private theorem line_count_eq_shrunk_vert {n : ℕ} (hn : 0 < n) (v : Point)
    (hv : v ∈ RawNibbleTarget.grid n) (i : Fin (orderedPieces fullLeaves).length)
    {a : ℕ} {b : ℤ} (ha : 0 < a) (hcop : Nat.Coprime a b.natAbs) :
    ((lineVertices (RawNibbleTarget.grid n ∩
      (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v (b, a)).card : ℝ) =
      (((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
        pieceY1 i * n ≤ (v.2 + t * a : ℤ) ∧ (v.2 + t * a : ℤ) ≤ pieceY2 n i * n ∧
        pieceX1 i * n ≤ (v.1 + t * b : ℤ) ∧ (v.1 + t * b : ℤ) ≤ pieceX2 n i * n).card : ℝ) := by
  congr 1
  let lhsSet := lineVertices (RawNibbleTarget.grid n ∩
    (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v (b, a)
  let rhsSet := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
    pieceY1 i * n ≤ (v.2 + t * a : ℤ) ∧ (v.2 + t * a : ℤ) ≤ pieceY2 n i * n ∧
    pieceX1 i * n ≤ (v.1 + t * b : ℤ) ∧ (v.1 + t * b : ℤ) ≤ pieceX2 n i * n
  change lhsSet.card = rhsSet.card
  obtain ⟨_, _, hvy0, hvy1⟩ := (RawNibbleTarget.mem_grid_iff n v).mp hv
  refine Finset.card_bij (fun w _ => (w.2 - v.2) / (a : ℤ)) ?_ ?_ ?_
  · intro w hw
    dsimp only [lhsSet] at hw
    unfold lineVertices at hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hw_int, hdet⟩ := hw
    obtain ⟨hwgrid, hwrect⟩ := Finset.mem_inter.mp hw_int
    obtain ⟨_, _, hwy0, hwy1⟩ := (RawNibbleTarget.mem_grid_iff n w).mp hwgrid
    have hw_reg := ((mem_latticeStage n _ w).mp hwrect).2
    have hdet' : b * (w.2 - v.2) - (a : ℤ) * (w.1 - v.1) = 0 := hdet
    have ha_dvd : (a : ℤ) ∣ b * (w.2 - v.2) := ⟨w.1 - v.1, by linarith⟩
    have hcop_int : IsCoprime (a : ℤ) b := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
    have hdvd_y : (a : ℤ) ∣ (w.2 - v.2) :=
      hcop_int.dvd_of_dvd_mul_left ha_dvd
    rcases hdvd_y with ⟨t, ht⟩
    have ht_eq : (w.2 - v.2) / (a : ℤ) = t := by
      rw [ht]; exact Int.mul_ediv_cancel_left t (by exact_mod_cast ha.ne')
    rw [ht_eq]
    have hwx : w.1 - v.1 = t * b := by
      have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
      have hmul : (a : ℤ) * (w.1 - v.1) = (a : ℤ) * (t * b) := by
        calc
          (a : ℤ) * (w.1 - v.1) = b * (w.2 - v.2) := by linarith
          _ = b * ((a : ℤ) * t) := by rw [ht]
          _ = (a : ℤ) * (t * b) := by ring
      exact mul_left_cancel₀ haZ hmul
    have hw1_eq : w.1 = v.1 + t * b := by linarith
    have hw2_eq : w.2 = v.2 + t * a := by linarith
    have ht_lo : -(n : ℤ) ≤ t := by
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
      nlinarith
    have ht_hi : t ≤ (n : ℤ) := by
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
      nlinarith
    have hshr := (piece_lattice_iff_shrunk hn i w.1 w.2).mpr hw_reg
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨ht_lo, ht_hi⟩, ?_⟩
    rw [← hw1_eq, ← hw2_eq]
    exact ⟨hshr.2.2.1, hshr.2.2.2, hshr.1, hshr.2.1⟩
  · intro w1 hw1 w2 hw2 heq
    dsimp only [lhsSet] at hw1 hw2
    unfold lineVertices at hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have hdet1 : b * (w1.2 - v.2) - (a : ℤ) * (w1.1 - v.1) = 0 := hw1.2
    have hdet2 : b * (w2.2 - v.2) - (a : ℤ) * (w2.1 - v.1) = 0 := hw2.2
    have hcop_int : IsCoprime (a : ℤ) b := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
    have hdvd1 : (a : ℤ) ∣ (w1.2 - v.2) :=
      hcop_int.dvd_of_dvd_mul_left ⟨w1.1 - v.1, by linarith⟩
    have hdvd2 : (a : ℤ) ∣ (w2.2 - v.2) :=
      hcop_int.dvd_of_dvd_mul_left ⟨w2.1 - v.1, by linarith⟩
    rcases hdvd1 with ⟨t1, ht1⟩
    rcases hdvd2 with ⟨t2, ht2⟩
    have ht12 : t1 = t2 := by
      have h1 : (w1.2 - v.2) / (a : ℤ) = t1 := by rw [ht1]; exact Int.mul_ediv_cancel_left t1 haZ
      have h2 : (w2.2 - v.2) / (a : ℤ) = t2 := by rw [ht2]; exact Int.mul_ediv_cancel_left t2 haZ
      rw [h1, h2] at heq; exact heq
    have hy_eq : w1.2 = w2.2 := by rw [ht12] at ht1; linarith [ht1, ht2]
    have hx_eq : w1.1 = w2.1 := by
      have h1 : (a : ℤ) * (w1.1 - v.1) = b * (w1.2 - v.2) := by linarith [hw1.2]
      have h2 : (a : ℤ) * (w2.1 - v.1) = b * (w2.2 - v.2) := by linarith [hw2.2]
      have hmul : (a : ℤ) * (w1.1 - v.1) = (a : ℤ) * (w2.1 - v.1) := by rw [h1, h2, hy_eq]
      have hdiff := mul_left_cancel₀ haZ hmul
      linarith
    exact Prod.ext hx_eq hy_eq
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    let w : Point := (v.1 + t * b, v.2 + t * a)
    have hw_reg := (piece_lattice_iff_shrunk hn i w.1 w.2).mp
      ⟨ht.2.2.2.1, ht.2.2.2.2, ht.2.1, ht.2.2.1⟩
    have hw_grid : w ∈ RawNibbleTarget.grid n := by
      have hb := piece_box_bounds hn i
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hwx0R : (0 : ℝ) ≤ (w.1 : ℝ) :=
        (mul_nonneg hb.1 hnR.le).trans ht.2.2.2.1
      have hwx1R : (w.1 : ℝ) < (n : ℝ) := by
        have h := ht.2.2.2.2
        have hlt1 : pieceX2 n i * (n : ℝ) < (n : ℝ) := by nlinarith [hb.2.1, hnR]
        exact h.trans_lt hlt1
      have hwy0R : (0 : ℝ) ≤ (w.2 : ℝ) :=
        (mul_nonneg hb.2.2.1 hnR.le).trans ht.2.1
      have hwy1R : (w.2 : ℝ) < (n : ℝ) := by
        have h := ht.2.2.1
        have hlt1 : pieceY2 n i * (n : ℝ) < (n : ℝ) := by nlinarith [hb.2.2.2, hnR]
        exact h.trans_lt hlt1
      exact (RawNibbleTarget.mem_grid_iff n w).mpr
        ⟨by exact_mod_cast hwx0R, by exact_mod_cast hwx1R,
         by exact_mod_cast hwy0R, by exact_mod_cast hwy1R⟩
    refine ⟨w, ?_, ?_⟩
    · dsimp only [lhsSet]
      unfold lineVertices
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_inter.mpr ⟨hw_grid, (mem_latticeStage n _ w).mpr ⟨hw_grid, hw_reg⟩⟩, ?_⟩
      change b * ((v.2 + t * a) - v.2) - (a : ℤ) * ((v.1 + t * b) - v.1) = 0
      ring
    · change (v.2 + t * a - v.2) / (a : ℤ) = t
      have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
      rw [add_sub_cancel_left]
      exact Int.mul_ediv_cancel t haZ

noncomputable def radonConstError : ℝ :=
  2 * (18 + 82 * ((orderedPieces fullLeaves).length : ℝ) +
    ((orderedPieces fullLeaves).length : ℝ) ^ 2) * densityBound0 ^ 2

private theorem certifiedPlan_increment_nonneg (n j : ℕ) :
    0 ≤ (certifiedPlan cutoff0 eta0 n).increment j :=
  makePlan_increment_nonneg n cutoff0 _
    (all_round_densities_nonneg _ _
      (latticeStages_density_nonneg _ n (stages_density_nonneg fullLeaves))) j

attribute [local irreducible] stages subdividedStages

private theorem map_latticeStage_sum_eq (n : ℕ) (ps : List Piece)
    (s : Fin ps.length) (hlen : s.val < (ps.map (fun p => latticeStage n (rectangle p))).length)
    (f : Finset Point → ℝ) :
    (∑ i ∈ Finset.Iic (⟨s.val, hlen⟩ : Fin (ps.map (fun p => latticeStage n (rectangle p))).length),
      ((ps.map (fun p => latticeStage n (rectangle p))).get i).density *
        f ((ps.map (fun p => latticeStage n (rectangle p))).get i).rectangle) =
      ∑ i ∈ Finset.Iic s,
        (rectangle (ps.get i)).density * f (latticeStage n (rectangle (ps.get i))).rectangle := by
  refine Finset.sum_bij (fun i _ => ⟨i.val, by simpa using i.isLt⟩) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' : i ≤ ⟨s.val, hlen⟩ := Finset.mem_Iic.mp hi
    exact Finset.mem_Iic.mpr (Fin.le_def.mp hi')
  · intro i _ j _ hij
    exact Fin.ext (Fin.mk.inj hij)
  · intro i hi
    have hi' : i ≤ s := Finset.mem_Iic.mp hi
    have his : i.val ≤ s.val := Fin.le_def.mp hi'
    refine ⟨⟨i.val, lt_of_le_of_lt his hlen⟩, ?_, rfl⟩
    exact Finset.mem_Iic.mpr (Fin.le_def.mpr his)
  · intro i _
    rw [List.get_eq_getElem, List.getElem_map]
    rfl

private theorem list_load_le_piece_prefix (ps : List Piece)
    {n : ℕ} (hn : 0 < n) (v d : Point)
    (q : ℕ) (s : Fin ps.length)
    (hq : q ≤ (subdividedStages ((ps.map (fun p => latticeStage n (rectangle p))).take (s.val + 1)) eta0 n).length) :
    load (subdividedPlan ((ps.map rectangle).map (latticeStage n)) cutoff0 eta0 n) v d q ≤
      ∑ i ∈ Finset.Iic s,
        (rectangle (ps.get i)).density *
          (((lineVertices (RawNibbleTarget.grid n ∩
            (latticeStage n (rectangle (ps.get i))).rectangle) v d).card : ℝ) / n) := by
  let stages₀ := ps.map (fun p => latticeStage n (rectangle p))
  have hstages_eq : (ps.map rectangle).map (latticeStage n) = stages₀ := by
    rw [List.map_map]
    rfl
  have hlen : s.val < stages₀.length := by simp [stages₀]
  have hnn : ∀ st ∈ stages₀, 0 ≤ st.density := by
    intro st hst
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hst
    unfold latticeStage rectangle StaticDensityCertificate.density
    positivity
  have hscale : 0 < (n : ℝ) ^ (eta0 / 5) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  let f : Finset Point → ℝ := fun rect => ((lineVertices (RawNibbleTarget.grid n ∩ rect) v d).card : ℝ) / n
  have hf : ∀ rect, 0 ≤ f rect := fun rect => by dsimp [f]; positivity
  have htake := rounds_take_sum_le stages₀ ((n : ℝ) ^ (eta0 / 5)) hscale hnn q s.val hlen
    (by unfold subdividedStages at hq; exact hq) f hf
  have hplan_eq : subdividedPlan ((ps.map rectangle).map (latticeStage n)) cutoff0 eta0 n =
      subdividedPlan stages₀ cutoff0 eta0 n := by
    rw [hstages_eq]
  have hlhs : load (subdividedPlan ((ps.map rectangle).map (latticeStage n)) cutoff0 eta0 n) v d q =
      ∑ j ∈ Finset.range q,
        let r := (rounds ((n : ℝ) ^ (eta0 / 5)) stages₀)[j]?.getD ⟨∅, 0⟩
        r.density * f r.rectangle := by
    unfold load
    rw [hplan_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold subdividedPlan makePlan subdividedStages
    dsimp only [f]
    ring
  have hrhs : (∑ i ∈ Finset.Iic (⟨s.val, hlen⟩ : Fin stages₀.length),
      (stages₀.get i).density * f (stages₀.get i).rectangle) =
      ∑ i ∈ Finset.Iic s,
        (rectangle (ps.get i)).density * f (latticeStage n (rectangle (ps.get i))).rectangle := by
    simpa only [stages₀] using map_latticeStage_sum_eq n ps s hlen f
  rw [hlhs, ← hrhs]
  exact htake

private theorem certifiedPlan_load_le_piece_prefix {n : ℕ} (hn : 0 < n) (v d : Point)
    (q : ℕ) (s : Fin (orderedPieces fullLeaves).length) (hq : q ≤ pieceEndRound n s) :
    load (certifiedPlan cutoff0 eta0 n) v d q ≤
      ∑ i ∈ Finset.Iic s,
        pieceW i * (((lineVertices (RawNibbleTarget.grid n ∩
          (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v d).card : ℝ) / n) := by
  have hcert : certifiedPlan cutoff0 eta0 n =
      subdividedPlan (((orderedPieces fullLeaves).map rectangle).map (latticeStage n)) cutoff0 eta0 n := by
    unfold certifiedPlan stages
    rfl
  rw [hcert]
  unfold pieceW
  exact list_load_le_piece_prefix (orderedPieces fullLeaves) hn v d q s hq

private noncomputable def muDiscH (n : ℕ) (s : Fin (orderedPieces fullLeaves).length)
    (v : Point) (a : ℕ) (b : ℤ) : ℝ :=
  ∑ i ∈ Finset.Iic s, pieceW i *
    ((((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
      pieceX1 i * n ≤ (v.1 + t * a : ℤ) ∧ (v.1 + t * a : ℤ) ≤ pieceX2 n i * n ∧
      pieceY1 i * n ≤ (v.2 + t * b : ℤ) ∧ (v.2 + t * b : ℤ) ≤ pieceY2 n i * n).card : ℝ) / n)

private noncomputable def muDiscV (n : ℕ) (s : Fin (orderedPieces fullLeaves).length)
    (v : Point) (a : ℕ) (b : ℤ) : ℝ :=
  ∑ i ∈ Finset.Iic s, pieceW i *
    ((((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
      pieceY1 i * n ≤ (v.2 + t * a : ℤ) ∧ (v.2 + t * a : ℤ) ≤ pieceY2 n i * n ∧
      pieceX1 i * n ≤ (v.1 + t * b : ℤ) ∧ (v.1 + t * b : ℤ) ≤ pieceX2 n i * n).card : ℝ) / n)

private theorem certifiedPlan_horiz_square_load_le
    {n : ℕ} (hn : 1 ≤ n) (haStar : aStar0 n ≤ n)
    {q : ℕ} {s : Fin (orderedPieces fullLeaves).length}
    (hq : q ≤ pieceEndRound n s) {v : Point} (hv : v ∈ RawNibbleTarget.grid n) :
    (1 / 2 : ℝ) * ∑ d ∈ ((shortDirections n).filter (fun d => aStar0 n < directionSize d)).filter
        (fun d => d.2.natAbs ≤ d.1.natAbs), load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
      (3 / Real.pi ^ 2) * Real.log ((n : ℝ) / (aStar0 n : ℝ)) *
        (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
          chordLength (pieceX1 i) (pieceX2 n i) (pieceY1 i) (pieceY2 n i)
            ((v.1 : ℝ) / n) ((v.2 : ℝ) / n) sl) ^ 2) +
        (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2 := by
  have haStar_pos : 1 ≤ aStar0 n := by
    unfold aStar0
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  let Dhoriz := ((shortDirections n).filter (fun d => aStar0 n < directionSize d)).filter
    (fun d => d.2.natAbs ≤ d.1.natAbs)
  let pairSet := (Finset.Ioc (aStar0 n) n).sigma fun a =>
    (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs)
  have hload_nn (d : Point) : 0 ≤ load (certifiedPlan cutoff0 eta0 n) v d q :=
    load_nonneg _ _ _ _ fun j _ => certifiedPlan_increment_nonneg n j
  have hH_le : ∑ d ∈ Dhoriz, load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
      ∑ p ∈ pairSet, (muDiscH n s v p.1 p.2) ^ 2 := by
    refine Finset.sum_le_sum_of_injOn (fun d => ⟨d.1.natAbs, d.2⟩) ?_ ?_ ?_ ?_
    · intro d1 hd1 d2 hd2 heq
      obtain ⟨hd1D, _⟩ := Finset.mem_filter.mp hd1
      obtain ⟨hd1N, hd1_gt⟩ := Finset.mem_filter.mp hd1D
      obtain ⟨_, _, hor1⟩ := mem_shortDirections_iff.mp hd1N
      obtain ⟨hd2D, _⟩ := Finset.mem_filter.mp hd2
      obtain ⟨hd2N, hd2_gt⟩ := Finset.mem_filter.mp hd2D
      obtain ⟨_, _, hor2⟩ := mem_shortDirections_iff.mp hd2N
      have h1p : 0 < d1.1 := by rcases hor1 with h | rfl; exact h; simp [directionSize] at hd1_gt; omega
      have h2p : 0 < d2.1 := by rcases hor2 with h | rfl; exact h; simp [directionSize] at hd2_gt; omega
      have hfst : d1.1.natAbs = d2.1.natAbs := (Sigma.mk.inj_iff.mp heq).1
      have hsnd : d1.2 = d2.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      exact Prod.ext (by omega) hsnd
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
      obtain ⟨hdD, hd_le⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdN, hd_gt⟩ := Finset.mem_filter.mp hdD
      obtain ⟨hsize, hprim, horient⟩ := mem_shortDirections_iff.mp hdN
      have hd1_pos : 0 < d.1 := by
        rcases horient with h | rfl
        · exact h
        · exfalso; simp [directionSize] at hd_gt; omega
      have hds : directionSize d = d.1.natAbs := by
        unfold directionSize; exact max_eq_left hd_le
      have ha_mem : d.1.natAbs ∈ Finset.Ioc (aStar0 n) n :=
        Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hb_mem : d.2 ∈ (Finset.Ioc (-(d.1.natAbs : ℤ)) (d.1.natAbs : ℤ)).filter
          (fun b => Nat.Coprime d.1.natAbs b.natAbs) := by
        rw [Finset.mem_filter, Finset.mem_Ioc]
        have hb_ne : d.2 ≠ -(d.1.natAbs : ℤ) := by
          intro heq
          have hgcd : Int.gcd d.1 d.2 = d.1.natAbs := by
            have h1 : d.1 = (d.1.natAbs : ℤ) := (Int.natAbs_of_nonneg hd1_pos.le).symm
            rw [h1, heq]
            simp
          omega
        exact ⟨⟨by omega, by omega⟩, hprim⟩
      exact Finset.mem_sigma.mpr ⟨ha_mem, hb_mem⟩
    · intro d hd
      obtain ⟨hdD, hd_le⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdN, hd_gt⟩ := Finset.mem_filter.mp hdD
      obtain ⟨_, hprim, horient⟩ := mem_shortDirections_iff.mp hdN
      have hd1_pos : 0 < d.1 := by
        rcases horient with h | rfl
        · exact h
        · simp [directionSize] at hd_gt; omega
      have ha_pos : 0 < d.1.natAbs := Int.natAbs_pos.mpr hd1_pos.ne'
      have hpref := certifiedPlan_load_le_piece_prefix hn v d q s hq
      have hcop : Nat.Coprime d.1.natAbs d.2.natAbs := hprim
      have hcnt (i : Fin (orderedPieces fullLeaves).length) :
          ((lineVertices (RawNibbleTarget.grid n ∩
            (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v d).card : ℝ) =
            (((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
              pieceX1 i * n ≤ (v.1 + t * d.1.natAbs : ℤ) ∧
              (v.1 + t * d.1.natAbs : ℤ) ≤ pieceX2 n i * n ∧
              pieceY1 i * n ≤ (v.2 + t * d.2 : ℤ) ∧
              (v.2 + t * d.2 : ℤ) ≤ pieceY2 n i * n).card : ℝ) := by
        have hd_eq : d = ((d.1.natAbs : ℤ), d.2) := Prod.ext (Int.natAbs_of_nonneg hd1_pos.le).symm rfl
        conv_lhs => rw [hd_eq]
        exact line_count_eq_shrunk_horiz hn v hv i ha_pos hcop
      have hbound : load (certifiedPlan cutoff0 eta0 n) v d q ≤ muDiscH n s v d.1.natAbs d.2 := by
        refine hpref.trans_eq ?_
        unfold muDiscH
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [hcnt i]
      exact pow_le_pow_left₀ (hload_nn d) hbound 2
    · intro _ _ _; exact sq_nonneg _
  have hb_w : ∀ i ∈ Finset.Iic s, |pieceW i| ≤ densityBound0 := fun i _ => by
    rw [abs_of_nonneg (pieceW_nonneg i)]; exact pieceW_le_bound i
  have hB : 0 ≤ densityBound0 := by norm_num [densityBound0]
  have hradH := radon_discrete_to_continuous_sum (Finset.Iic s) pieceX1 (pieceX2 n) pieceY1 (pieceY2 n)
    pieceW v.1 v.2 n (aStar0 n) n densityBound0 (-(n : ℤ)) (n : ℤ)
    hn haStar_pos haStar le_rfl hB
    (fun i _ => (pieceX1_lt_pieceX2 hn i).le)
    (fun i _ => (pieceY1_lt_pieceY2 hn i).le)
    (fun i _ => by
      have hb := piece_box_bounds hn i
      linarith [hb.1, hb.2.1])
    hb_w
    (fun sl _ => sum_chordLength_shrunk_le_one hn (Finset.Iic s) ((v.1 : ℝ) / n) ((v.2 : ℝ) / n) sl)
    (fun i _ a ha _ t hmem => by
      have hb := piece_box_bounds hn i
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by
        exact_mod_cast Nat.le_trans haStar_pos (Finset.mem_Ioc.mp ha).1.le
      obtain ⟨hvx0, hvx1, _, _⟩ := (RawNibbleTarget.mem_grid_iff n v).mp hv
      have hx_le_n : (v.1 + t * a : ℤ) ≤ (n : ℤ) := by
        have h := hmem.2.1
        have hle1 : pieceX2 n i ≤ 1 := hb.2.1.le
        have hR : ((v.1 + t * a : ℤ) : ℝ) ≤ (n : ℝ) := by
          calc
            _ ≤ pieceX2 n i * (n : ℝ) := h
            _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg _)
            _ = (n : ℝ) := one_mul _
        exact_mod_cast hR
      have hx_ge_0 : (0 : ℤ) ≤ (v.1 + t * a : ℤ) := by
        have hR : (0 : ℝ) ≤ ((v.1 + t * a : ℤ) : ℝ) :=
          (mul_nonneg hb.1 (Nat.cast_nonneg _)).trans hmem.1
        exact_mod_cast hR
      exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩)
  have hH_ub := (abs_le.mp hradH).2
  have hsigmaH : ∑ p ∈ pairSet, (muDiscH n s v p.1 p.2) ^ 2 =
      ∑ a ∈ Finset.Ioc (aStar0 n) n,
        ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
          (muDiscH n s v a b) ^ 2 :=
    (Finset.sum_sigma' (Finset.Ioc (aStar0 n) n)
      (fun a => (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs))
      (fun a b => (muDiscH n s v a b) ^ 2)).symm
  rw [hsigmaH] at hH_le
  have hhalf : (1 / 2 : ℝ) * ∑ d ∈ Dhoriz, load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
      (1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc (aStar0 n) n,
        ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
          (muDiscH n s v a b) ^ 2 := by gcongr
  have hH_ub' : (1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc (aStar0 n) n,
      ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
        (muDiscH n s v a b) ^ 2 ≤
      (3 / Real.pi ^ 2) * Real.log ((n : ℝ) / (aStar0 n : ℝ)) *
        (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
          chordLength (pieceX1 i) (pieceX2 n i) (pieceY1 i) (pieceY2 n i)
            ((v.1 : ℝ) / n) ((v.2 : ℝ) / n) sl) ^ 2) +
        (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2 := by
    unfold muDiscH
    exact sub_le_iff_le_add'.mp hH_ub
  exact hhalf.trans hH_ub'

private theorem certifiedPlan_vert_square_load_le
    {n : ℕ} (hn : 1 ≤ n) (haStar : aStar0 n ≤ n)
    {q : ℕ} {s : Fin (orderedPieces fullLeaves).length}
    (hq : q ≤ pieceEndRound n s) {v : Point} (hv : v ∈ RawNibbleTarget.grid n) :
    (1 / 2 : ℝ) * ∑ d ∈ ((shortDirections n).filter (fun d => aStar0 n < directionSize d)).filter
        (fun d => ¬ (d.2.natAbs ≤ d.1.natAbs)), load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
      (3 / Real.pi ^ 2) * Real.log ((n : ℝ) / (aStar0 n : ℝ)) *
        (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
          chordLength (pieceY1 i) (pieceY2 n i) (pieceX1 i) (pieceX2 n i)
            ((v.2 : ℝ) / n) ((v.1 : ℝ) / n) sl) ^ 2) +
        (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2 := by
  have haStar_pos : 1 ≤ aStar0 n := by
    unfold aStar0
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  let Dvert := ((shortDirections n).filter (fun d => aStar0 n < directionSize d)).filter
    (fun d => ¬ (d.2.natAbs ≤ d.1.natAbs))
  let pairSet := (Finset.Ioc (aStar0 n) n).sigma fun a =>
    (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs)
  have hload_nn (d : Point) : 0 ≤ load (certifiedPlan cutoff0 eta0 n) v d q :=
    load_nonneg _ _ _ _ fun j _ => certifiedPlan_increment_nonneg n j
  have hV_le : ∑ d ∈ Dvert, load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
      ∑ p ∈ pairSet, (muDiscV n s v p.1 p.2) ^ 2 := by
    refine Finset.sum_le_sum_of_injOn
      (fun d => ⟨d.2.natAbs, if 0 ≤ d.2 then d.1 else -d.1⟩) ?_ ?_ ?_ ?_
    · intro d1 hd1 d2 hd2 heq
      obtain ⟨hd1D, _⟩ := Finset.mem_filter.mp hd1
      obtain ⟨hd1N, hd1_gt⟩ := Finset.mem_filter.mp hd1D
      obtain ⟨_, _, hor1⟩ := mem_shortDirections_iff.mp hd1N
      obtain ⟨hd2D, _⟩ := Finset.mem_filter.mp hd2
      obtain ⟨hd2N, hd2_gt⟩ := Finset.mem_filter.mp hd2D
      obtain ⟨_, _, hor2⟩ := mem_shortDirections_iff.mp hd2N
      have h1d1 : 0 < d1.1 := by rcases hor1 with h | rfl; exact h; simp [directionSize] at hd1_gt; omega
      have h2d1 : 0 < d2.1 := by rcases hor2 with h | rfl; exact h; simp [directionSize] at hd2_gt; omega
      have hfst : d1.2.natAbs = d2.2.natAbs := (Sigma.mk.inj_iff.mp heq).1
      have hsnd : (if 0 ≤ d1.2 then d1.1 else -d1.1) = (if 0 ≤ d2.2 then d2.1 else -d2.1) :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hsame_sign : (0 ≤ d1.2 ∧ 0 ≤ d2.2) ∨ (d1.2 < 0 ∧ d2.2 < 0) := by
        by_cases h1 : 0 ≤ d1.2 <;> by_cases h2 : 0 ≤ d2.2
        · exact Or.inl ⟨h1, h2⟩
        · simp [h1, h2] at hsnd; omega
        · simp [h1, h2] at hsnd; omega
        · exact Or.inr ⟨not_le.mp h1, not_le.mp h2⟩
      rcases hsame_sign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2] at hsnd; exact Prod.ext hsnd (by omega)
      · simp [not_le.mpr h1, not_le.mpr h2] at hsnd; exact Prod.ext (by omega) (by omega)
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
      obtain ⟨hdD, hd_lt⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdN, hd_gt⟩ := Finset.mem_filter.mp hdD
      obtain ⟨hsize, hprim, _⟩ := mem_shortDirections_iff.mp hdN
      have hds : directionSize d = d.2.natAbs := by
        unfold directionSize; exact max_eq_right (not_le.mp hd_lt).le
      have ha_mem : d.2.natAbs ∈ Finset.Ioc (aStar0 n) n :=
        Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hcop : Nat.Coprime d.2.natAbs (if 0 ≤ d.2 then d.1 else -d.1).natAbs := by
        split_ifs
        · exact Nat.coprime_comm.mp hprim
        · simpa using Nat.coprime_comm.mp hprim
      have hb_mem : (if 0 ≤ d.2 then d.1 else -d.1) ∈
          (Finset.Ioc (-(d.2.natAbs : ℤ)) (d.2.natAbs : ℤ)).filter
            (fun b => Nat.Coprime d.2.natAbs b.natAbs) := by
        rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨?_, hcop⟩
        split_ifs <;> omega
      exact Finset.mem_sigma.mpr ⟨ha_mem, hb_mem⟩
    · intro d hd
      obtain ⟨hdD, hd_lt⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdN, hd_gt⟩ := Finset.mem_filter.mp hdD
      obtain ⟨_, hprim, _⟩ := mem_shortDirections_iff.mp hdN
      have ha_pos : 0 < d.2.natAbs := by
        have h1 : d.1.natAbs < d.2.natAbs := not_le.mp hd_lt
        unfold directionSize at hd_gt
        have := max_eq_right h1.le
        omega
      have hpref := certifiedPlan_load_le_piece_prefix hn v d q s hq
      have hcop : Nat.Coprime d.2.natAbs (if 0 ≤ d.2 then d.1 else -d.1).natAbs := by
        split_ifs
        · exact Nat.coprime_comm.mp hprim
        · simpa using Nat.coprime_comm.mp hprim
      have hneg_det (x : Point) :
          detFromLine v (-d.1, -d.2) x = 0 ↔ detFromLine v d x = 0 := by
        change (-d.1) * (x.2 - v.2) - (-d.2) * (x.1 - v.1) = 0 ↔
          d.1 * (x.2 - v.2) - d.2 * (x.1 - v.1) = 0
        constructor <;> intro h <;> linarith
      have hneg_lv (F : Finset Point) : lineVertices F v (-d.1, -d.2) = lineVertices F v d := by
        ext x; unfold lineVertices; simp only [Finset.mem_filter]; exact and_congr_right fun _ => hneg_det x
      have hcnt (i : Fin (orderedPieces fullLeaves).length) :
          ((lineVertices (RawNibbleTarget.grid n ∩
            (latticeStage n (rectangle ((orderedPieces fullLeaves).get i))).rectangle) v d).card : ℝ) =
            (((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun t =>
              pieceY1 i * n ≤ (v.2 + t * d.2.natAbs : ℤ) ∧
              (v.2 + t * d.2.natAbs : ℤ) ≤ pieceY2 n i * n ∧
              pieceX1 i * n ≤ (v.1 + t * (if 0 ≤ d.2 then d.1 else -d.1) : ℤ) ∧
              (v.1 + t * (if 0 ≤ d.2 then d.1 else -d.1) : ℤ) ≤ pieceX2 n i * n).card : ℝ) := by
        by_cases hd2 : 0 ≤ d.2
        · simp only [hd2, ↓reduceIte]
          have hd_eq : d = (d.1, (d.2.natAbs : ℤ)) := Prod.ext rfl (Int.natAbs_of_nonneg hd2).symm
          conv_lhs => rw [hd_eq]
          exact line_count_eq_shrunk_vert hn v hv i ha_pos (by simpa [hd2] using hcop)
        · simp only [hd2, ↓reduceIte]
          have hd_eq : (-d.1, -d.2) = (-d.1, (d.2.natAbs : ℤ)) := by
            ext <;> [rfl; omega]
          rw [← hneg_lv, hd_eq]
          exact line_count_eq_shrunk_vert hn v hv i ha_pos (by simpa [hd2] using hcop)
      have hbound : load (certifiedPlan cutoff0 eta0 n) v d q ≤
          muDiscV n s v d.2.natAbs (if 0 ≤ d.2 then d.1 else -d.1) := by
        refine hpref.trans_eq ?_
        unfold muDiscV
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [hcnt i]
      exact pow_le_pow_left₀ (hload_nn d) hbound 2
    · intro _ _ _; exact sq_nonneg _
  have hb_w : ∀ i ∈ Finset.Iic s, |pieceW i| ≤ densityBound0 := fun i _ => by
    rw [abs_of_nonneg (pieceW_nonneg i)]; exact pieceW_le_bound i
  have hB : 0 ≤ densityBound0 := by norm_num [densityBound0]
  have hradV := radon_discrete_to_continuous_sum (Finset.Iic s) pieceY1 (pieceY2 n) pieceX1 (pieceX2 n)
    pieceW v.2 v.1 n (aStar0 n) n densityBound0 (-(n : ℤ)) (n : ℤ)
    hn haStar_pos haStar le_rfl hB
    (fun i _ => (pieceY1_lt_pieceY2 hn i).le)
    (fun i _ => (pieceX1_lt_pieceX2 hn i).le)
    (fun i _ => by
      have hb := piece_box_bounds hn i
      linarith [hb.2.2.1, hb.2.2.2])
    hb_w
    (fun sl _ => sum_chordLength_shrunk_swap_le_one hn (Finset.Iic s) ((v.1 : ℝ) / n) ((v.2 : ℝ) / n) sl)
    (fun i _ a ha _ t hmem => by
      have hb := piece_box_bounds hn i
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by
        exact_mod_cast Nat.le_trans haStar_pos (Finset.mem_Ioc.mp ha).1.le
      obtain ⟨_, _, hvy0, hvy1⟩ := (RawNibbleTarget.mem_grid_iff n v).mp hv
      have hy_le_n : (v.2 + t * a : ℤ) ≤ (n : ℤ) := by
        have h := hmem.2.1
        have hle1 : pieceY2 n i ≤ 1 := hb.2.2.2.le
        have hR : ((v.2 + t * a : ℤ) : ℝ) ≤ (n : ℝ) := by
          calc
            _ ≤ pieceY2 n i * (n : ℝ) := h
            _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg _)
            _ = (n : ℝ) := one_mul _
        exact_mod_cast hR
      have hy_ge_0 : (0 : ℤ) ≤ (v.2 + t * a : ℤ) := by
        have hR : (0 : ℝ) ≤ ((v.2 + t * a : ℤ) : ℝ) :=
          (mul_nonneg hb.2.2.1 (Nat.cast_nonneg _)).trans hmem.1
        exact_mod_cast hR
      exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩)
  have hV_ub := (abs_le.mp hradV).2
  have hsigmaV : ∑ p ∈ pairSet, (muDiscV n s v p.1 p.2) ^ 2 =
      ∑ a ∈ Finset.Ioc (aStar0 n) n,
        ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
          (muDiscV n s v a b) ^ 2 :=
    (Finset.sum_sigma' (Finset.Ioc (aStar0 n) n)
      (fun a => (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs))
      (fun a b => (muDiscV n s v a b) ^ 2)).symm
  rw [hsigmaV] at hV_le
  have hhalf : (1 / 2 : ℝ) * ∑ d ∈ Dvert, load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
      (1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc (aStar0 n) n,
        ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
          (muDiscV n s v a b) ^ 2 := by gcongr
  have hV_ub' : (1 / 2 : ℝ) * ∑ a ∈ Finset.Ioc (aStar0 n) n,
      ∑ b ∈ (Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b => Nat.Coprime a b.natAbs),
        (muDiscV n s v a b) ^ 2 ≤
      (3 / Real.pi ^ 2) * Real.log ((n : ℝ) / (aStar0 n : ℝ)) *
        (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
          chordLength (pieceY1 i) (pieceY2 n i) (pieceX1 i) (pieceX2 n i)
            ((v.2 : ℝ) / n) ((v.1 : ℝ) / n) sl) ^ 2) +
        (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2 := by
    unfold muDiscV
    exact sub_le_iff_le_add'.mp hV_ub
  exact hhalf.trans hV_ub'

/-- Master discrete Radon bound on `certifiedPlan cutoff0 eta0 n`:
for any `q` in or before `v`'s parent stage `r` (when `s ≤ r`), the summed
long-direction squared load `(1/2) * ∑_{aStar0 n < |d| ≤ n} load^2` is at most
`(249 / 250) * Real.log (n / aStar0 n) + radonConstError`. -/
theorem certifiedPlan_long_square_load_le
    (hBounds : CertificateConcretePrefixAlpha.SourceWavefrontBounds)
    {n : ℕ} (hn : 1 ≤ n) (haStar : aStar0 n ≤ n)
    {q : ℕ} {s r : Fin (orderedPieces fullLeaves).length} (hsr : s ≤ r)
    (hq : q ≤ pieceEndRound n s) {v : Point} (hv : v ∈ RawNibbleTarget.grid n)
    (hvr : ((v.1 : ℝ) / n, (v.2 : ℝ) / n) ∈
      NibbleRectanglePlan.region (rectangle ((orderedPieces fullLeaves).get r))) :
    (1 / 2 : ℝ) * ∑ d ∈ (shortDirections n).filter (fun d => aStar0 n < directionSize d),
        load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 ≤
      (249 / 250 : ℝ) * Real.log ((n : ℝ) / (aStar0 n : ℝ)) + radonConstError := by
  have haStar_pos : 1 ≤ aStar0 n := by
    unfold aStar0
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  let D := (shortDirections n).filter (fun d => aStar0 n < directionSize d)
  have hpart_D : ∑ d ∈ D, load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 =
      (∑ d ∈ D.filter (fun d => d.2.natAbs ≤ d.1.natAbs), load (certifiedPlan cutoff0 eta0 n) v d q ^ 2) +
        ∑ d ∈ D.filter (fun d => ¬ (d.2.natAbs ≤ d.1.natAbs)), load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not D (fun d => d.2.natAbs ≤ d.1.natAbs)
      (fun d => load (certifiedPlan cutoff0 eta0 n) v d q ^ 2)).symm
  have hH := certifiedPlan_horiz_square_load_le hn haStar hq hv
  have hV := certifiedPlan_vert_square_load_le hn haStar hq hv
  obtain ⟨hvx0, hvx1, hvy0, hvy1⟩ := (RawNibbleTarget.mem_grid_iff n v).mp hv
  have halp := shrunk_alpha_le_future_bounds hBounds hn hsr hvx0 hvx1 hvy0 hvy1 hvr
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / (aStar0 n : ℝ)) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast haStar_pos)).mpr (by exact_mod_cast haStar))
  have herr_mono : (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2 ≤
      radonConstError / 2 := by
    have hS : ((Finset.Iic s).card : ℝ) ≤ ((orderedPieces fullLeaves).length : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (Finset.Iic s)).trans_eq (Fintype.card_fin _)
    unfold radonConstError
    have h1 : (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2 ≤
        (18 + 82 * ((orderedPieces fullLeaves).length : ℝ) +
          ((orderedPieces fullLeaves).length : ℝ) ^ 2) * densityBound0 ^ 2 := by
      gcongr
    linarith
  calc
    (1 / 2 : ℝ) * ∑ d ∈ D, load (certifiedPlan cutoff0 eta0 n) v d q ^ 2
        = (1 / 2 : ℝ) * ∑ d ∈ D.filter (fun d => d.2.natAbs ≤ d.1.natAbs),
            load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 +
          (1 / 2 : ℝ) * ∑ d ∈ D.filter (fun d => ¬ (d.2.natAbs ≤ d.1.natAbs)),
            load (certifiedPlan cutoff0 eta0 n) v d q ^ 2 := by
          rw [hpart_D, mul_add]
    _ ≤ ((3 / Real.pi ^ 2) * Real.log ((n : ℝ) / (aStar0 n : ℝ)) *
            (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
              chordLength (pieceX1 i) (pieceX2 n i) (pieceY1 i) (pieceY2 n i)
                ((v.1 : ℝ) / n) ((v.2 : ℝ) / n) sl) ^ 2) +
          (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2) +
          ((3 / Real.pi ^ 2) * Real.log ((n : ℝ) / (aStar0 n : ℝ)) *
            (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
              chordLength (pieceY1 i) (pieceY2 n i) (pieceX1 i) (pieceX2 n i)
                ((v.2 : ℝ) / n) ((v.1 : ℝ) / n) sl) ^ 2) +
          (18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2) :=
          add_le_add hH hV
    _ = Real.log ((n : ℝ) / (aStar0 n : ℝ)) *
            ((3 / Real.pi ^ 2) *
              ((∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
                chordLength (pieceX1 i) (pieceX2 n i) (pieceY1 i) (pieceY2 n i)
                  ((v.1 : ℝ) / n) ((v.2 : ℝ) / n) sl) ^ 2) +
               (∫ sl in (-1 : ℝ)..1, (∑ i ∈ Finset.Iic s, pieceW i *
                chordLength (pieceY1 i) (pieceY2 n i) (pieceX1 i) (pieceX2 n i)
                  ((v.2 : ℝ) / n) ((v.1 : ℝ) / n) sl) ^ 2))) +
          2 * ((18 + 82 * ((Finset.Iic s).card : ℝ) + ((Finset.Iic s).card : ℝ) ^ 2) * densityBound0 ^ 2) := by ring
    _ ≤ Real.log ((n : ℝ) / (aStar0 n : ℝ)) * (249 / 250 : ℝ) + radonConstError := by
          refine add_le_add (mul_le_mul_of_nonneg_left halp hlog_nn) (by linarith)
    _ = (249 / 250 : ℝ) * Real.log ((n : ℝ) / (aStar0 n : ℝ)) + radonConstError := by ring

end DiscreteLoadBridge

end NibbleCertifiedDiscreteRadon
