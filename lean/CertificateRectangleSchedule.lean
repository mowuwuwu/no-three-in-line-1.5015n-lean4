import CertificateGridMask
import StaticDensityCertificate
import NibbleRectanglePlan
import WavefrontSchedule

/-! Exact intersections of dyadic leaves with the density grid, tagged by
the enclosing leaf so that the order uses its certified arrival upper bound. -/

open CertificateLeafCover CertificateWavefront CertificateGridMask NibbleRectanglePlan

namespace CertificateRectangleSchedule

structure Piece where
  leaf : Leaf
  col : ℕ
  row : ℕ

def axisLeft (depth index : ℕ) : ℚ := (index : ℚ) / 2 ^ depth

def axisRight (depth index : ℕ) : ℚ := axisLeft depth (index + 1)

def clippedLeft (depth index cell : ℕ) : ℚ :=
  max (axisLeft depth index) ((cell : ℚ) / 96)

def clippedRight (depth index cell : ℕ) : ℚ :=
  min (axisRight depth index) (((cell : ℚ) + 1) / 96)

def axisCells (depth index : ℕ) : List ℕ :=
  (List.range 96).filter fun i => decide (clippedLeft depth index i < clippedRight depth index i)

def piecesOf (leaf : Leaf) : List Piece :=
  (axisCells leaf.depth leaf.x).flatMap fun i =>
    (axisCells leaf.depth leaf.y).map fun j => ⟨leaf, i, j⟩

def arrivalUpper (p : Piece) : ℚ :=
  (gridBox (2 ^ p.leaf.depth) (p.leaf.x : ℤ) (p.leaf.y : ℤ)).upper

def orderedPieces (leaves : List Leaf) : List Piece :=
  (leaves.flatMap piecesOf).mergeSort fun a b => decide (arrivalUpper a ≤ arrivalUpper b)

noncomputable def rectangle (p : Piece) : RectangleStage :=
  ⟨clippedLeft p.leaf.depth p.leaf.x p.col, clippedRight p.leaf.depth p.leaf.x p.col,
    clippedLeft p.leaf.depth p.leaf.y p.row, clippedRight p.leaf.depth p.leaf.y p.row,
    (StaticDensityCertificate.density (StaticDensityCertificate.entry p.col p.row) : ℝ)⟩

noncomputable def stages (leaves : List Leaf) : List RectangleStage :=
  (orderedPieces leaves).map rectangle

theorem mem_axisCells {depth index i : ℕ} :
    i ∈ axisCells depth index ↔ i < 96 ∧ clippedLeft depth index i < clippedRight depth index i := by
  simp [axisCells]

theorem mem_piecesOf {leaf : Leaf} {p : Piece} :
    p ∈ piecesOf leaf ↔ p.leaf = leaf ∧ p.col ∈ axisCells leaf.depth leaf.x ∧
      p.row ∈ axisCells leaf.depth leaf.y := by
  constructor
  · intro h
    obtain ⟨i, hi, hjmap⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hjmap
    exact ⟨rfl, hi, hj⟩
  · cases p with
    | mk parent i j =>
      rintro ⟨rfl, hi, hj⟩
      exact List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j, hj, rfl⟩⟩

theorem orderedPieces_sorted (leaves : List Leaf) :
    (orderedPieces leaves).Pairwise (fun a b => arrivalUpper a ≤ arrivalUpper b) := by
  have h := List.pairwise_mergeSort (le := fun a b : Piece => decide (arrivalUpper a ≤ arrivalUpper b))
    (by simpa using fun (a b c : Piece) => @le_trans ℚ _ (arrivalUpper a) (arrivalUpper b) (arrivalUpper c))
    (by simpa using fun (a b : Piece) => le_total (arrivalUpper a) (arrivalUpper b))
    (leaves.flatMap piecesOf)
  simpa [orderedPieces] using h

theorem mem_orderedPieces {leaves : List Leaf} {p : Piece} :
    p ∈ orderedPieces leaves ↔ p.leaf ∈ leaves ∧ p.col ∈ axisCells p.leaf.depth p.leaf.x ∧
      p.row ∈ axisCells p.leaf.depth p.leaf.y := by
  rw [orderedPieces, List.mem_mergeSort, List.mem_flatMap]
  constructor
  · rintro ⟨leaf, hleaf, hp⟩
    obtain ⟨rfl, hcol, hrow⟩ := mem_piecesOf.mp hp
    exact ⟨hleaf, hcol, hrow⟩
  · rintro ⟨hleaf, hcol, hrow⟩
    exact ⟨p.leaf, hleaf, mem_piecesOf.mpr ⟨rfl, hcol, hrow⟩⟩

theorem stages_density_nonneg (leaves : List Leaf) : ∀ r ∈ stages leaves, 0 ≤ r.density := by
  intro r hr
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
  unfold rectangle StaticDensityCertificate.density
  positivity

theorem piece_mem_leaf {p : Piece} {x y : ℝ} (h : (x, y) ∈ region (rectangle p)) :
    p.leaf.Covers x y := by
  simp only [region, rectangle, Set.mem_prod, Set.mem_Ico, clippedLeft, clippedRight,
    Rat.cast_max, Rat.cast_min, max_le_iff, lt_min_iff] at h
  rcases h with ⟨⟨⟨hx₁, _⟩, hx₂, _⟩, ⟨⟨hy₁, _⟩, hy₂, _⟩⟩
  unfold Leaf.Covers
  exact ⟨by simpa [axisLeft] using hx₁,
    by simpa [axisLeft, axisRight, Nat.cast_add] using hx₂.le,
    by simpa [axisLeft] using hy₁,
    by simpa [axisLeft, axisRight, Nat.cast_add] using hy₂.le⟩

private theorem uniform_axis {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    let i := ⌊x * 96⌋₊
    i < 96 ∧ (i : ℝ) / 96 ≤ x ∧ x < ((i : ℝ) + 1) / 96 := by
  intro i
  have hx : 0 ≤ x * 96 := mul_nonneg hx₀ (by norm_num)
  refine ⟨(Nat.floor_lt hx).mpr (by norm_num; linarith), ?_, ?_⟩
  · exact (div_le_iff₀ (by norm_num)).mpr (Nat.floor_le hx)
  · exact (lt_div_iff₀ (by norm_num)).mpr (Nat.lt_floor_add_one _)

private theorem clipped_axis_of_mem {depth a i : ℕ} {x : ℝ}
    (hl : (axisLeft depth a : ℝ) ≤ x) (hr : x < (axisRight depth a : ℝ))
    (hi : i < 96) (hc : (i : ℝ) / 96 ≤ x) (hc' : x < ((i : ℝ) + 1) / 96) :
    i ∈ axisCells depth a ∧ (clippedLeft depth a i : ℝ) ≤ x ∧ x < (clippedRight depth a i : ℝ) := by
  have hL : (clippedLeft depth a i : ℝ) ≤ x := by
    simpa [clippedLeft, Rat.cast_max, max_le_iff] using And.intro hl hc
  have hR : x < (clippedRight depth a i : ℝ) := by
    simpa [clippedRight, Rat.cast_min, lt_min_iff] using And.intro hr hc'
  exact ⟨mem_axisCells.mpr ⟨hi, by exact_mod_cast hL.trans_lt hR⟩, hL, hR⟩

private theorem uniform_axis_unique {i j : ℕ} {x : ℝ}
    (hi : (i : ℝ) / 96 ≤ x ∧ x < ((i : ℝ) + 1) / 96)
    (hj : (j : ℝ) / 96 ≤ x ∧ x < ((j : ℝ) + 1) / 96) : i = j := by
  have hij : i ≤ j := by
    by_contra! h
    have h' : ((j : ℝ) + 1) ≤ i := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith only [hi.1, hj.2, h']
  have hji : j ≤ i := by
    by_contra! h
    have h' : ((i : ℝ) + 1) ≤ j := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith only [hj.1, hi.2, h']
  exact le_antisymm hij hji

theorem piece_unique_in_leaf {p q : Piece} {x y : ℝ} (hleaf : p.leaf = q.leaf)
    (hp : (x, y) ∈ region (rectangle p)) (hq : (x, y) ∈ region (rectangle q)) : p = q := by
  simp only [region, rectangle, Set.mem_prod, Set.mem_Ico, clippedLeft, clippedRight,
    Rat.cast_max, Rat.cast_min, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_ofNat,
    Rat.cast_one, max_le_iff, lt_min_iff] at hp hq
  have hc := uniform_axis_unique ⟨hp.1.1.2, hp.1.2.2⟩ ⟨hq.1.1.2, hq.1.2.2⟩
  have hr := uniform_axis_unique ⟨hp.2.1.2, hp.2.2.2⟩ ⟨hq.2.1.2, hq.2.2.2⟩
  cases p
  cases q
  simp_all

/-- The exact density-grid intersection containing a half-open leaf point occurs in the schedule. -/
theorem exists_orderedPiece_of_leaf {leaves : List Leaf} {leaf : Leaf} (hleaf : leaf ∈ leaves)
    {x y : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hy₀ : 0 ≤ y) (hy₁ : y < 1)
    (hx : (axisLeft leaf.depth leaf.x : ℝ) ≤ x ∧ x < (axisRight leaf.depth leaf.x : ℝ))
    (hy : (axisLeft leaf.depth leaf.y : ℝ) ≤ y ∧ y < (axisRight leaf.depth leaf.y : ℝ)) :
    ∃ p ∈ orderedPieces leaves, p.leaf = leaf ∧ (x, y) ∈ region (rectangle p) := by
  obtain ⟨hi, hix, hxi⟩ := uniform_axis hx₀ hx₁
  obtain ⟨hj, hjy, hyj⟩ := uniform_axis hy₀ hy₁
  obtain ⟨hcol, hxl, hxr⟩ := clipped_axis_of_mem hx.1 hx.2 hi hix hxi
  obtain ⟨hrow, hyl, hyr⟩ := clipped_axis_of_mem hy.1 hy.2 hj hjy hyj
  refine ⟨⟨leaf, _, _⟩, mem_orderedPieces.mpr ⟨hleaf, hcol, hrow⟩, rfl, ?_⟩
  exact ⟨⟨hxl, hxr⟩, ⟨hyl, hyr⟩⟩

theorem piece_arrival_le {p : Piece} {x y : ℝ} (hv : p.leaf.Valid p.leaf.depth)
    (h : (x, y) ∈ region (rectangle p)) : arrival x y ≤ (arrivalUpper p : ℝ) :=
  (rational_enclosure (dyadic_leaf_box_covers hv (piece_mem_leaf h))).2

theorem orderedBound_mono (leaves : List Leaf) :
    Monotone (fun i : Fin (orderedPieces leaves).length => arrivalUpper (orderedPieces leaves)[i]) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (orderedPieces_sorted leaves)) i j i.isLt j.isLt hlt

/-- The prefix of the actual sorted rectangles inherits a certificate at every future parent leaf. -/
theorem future_leaf_bound (leaves : List Leaf) (hvalid : ∀ p ∈ leaves, p.Valid p.depth)
    (ρ : (ℝ × ℝ) → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (blocking : ((ℝ × ℝ) → ℝ) → ((ℝ × ℝ) → ℝ)) (hblocking : Monotone blocking) (target : ℝ)
    (hcert : ∀ leaf ∈ leaves, ∀ x y, leaf.Covers x y →
      blocking (WavefrontSchedule.restrictDensity ρ
        (WavefrontSchedule.wavefront (fun z => arrival z.1 z.2)
          ((gridBox (2 ^ leaf.depth) (leaf.x : ℤ) (leaf.y : ℤ)).upper : ℝ))) (x, y) ≤ target)
    {s r : Fin (orderedPieces leaves).length} (hsr : s ≤ r) {x y : ℝ}
    (hh : (orderedPieces leaves)[r].leaf.Covers x y) :
    blocking (WavefrontSchedule.restrictDensity ρ
      (WavefrontSchedule.through (fun i => region (rectangle (orderedPieces leaves)[i])) s))
      (x, y) ≤ target := by
  let ps := orderedPieces leaves
  have hp (i : Fin ps.length) : ps[i].leaf ∈ leaves :=
    (mem_orderedPieces.mp (List.getElem_mem i.isLt)).1
  apply WavefrontSchedule.future_cell_bound ρ hρ
    (fun i => region (rectangle ps[i]))
    (fun i => {z | ps[i].leaf.Covers z.1 z.2}) (fun z => arrival z.1 z.2)
    (fun i => (arrivalUpper ps[i] : ℝ))
  · intro i j hij
    change (arrivalUpper ps[i] : ℝ) ≤ (arrivalUpper ps[j] : ℝ)
    exact Rat.cast_le.mpr (orderedBound_mono leaves hij)
  · intro i z hz
    exact piece_arrival_le (hvalid _ (hp i)) hz
  · exact hblocking
  · intro i z hz
    exact hcert _ (hp i) z.1 z.2 hz
  · exact hsr
  · exact hh

end CertificateRectangleSchedule
