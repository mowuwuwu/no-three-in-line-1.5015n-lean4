import Mathlib.Data.Finset.Filter
import Mathlib.Tactic.Ring

namespace RawConflictDeletion

abbrev Point := ℤ × ℤ

/-- The determinant of the displacements from `x` to `y` and `z`. -/
def det (x y z : Point) : ℤ :=
  (y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)

private theorem det_cycle (x y z : Point) : det y z x = det x y z := by
  unfold det
  ring

/-- A conflict at `x` is witnessed by two other raw vertices already present
by the end of the round in which `x` was drawn. -/
def conflict (raw : Finset Point) (round : Point → ℕ) (x : Point) : Prop :=
  ∃ y ∈ raw, ∃ z ∈ raw,
    x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      round y ≤ round x ∧ round z ≤ round x ∧ det x y z = 0

/-- The union of the vertices retained by the per-round conflict deletion. -/
noncomputable def accepted (raw : Finset Point) (round : Point → ℕ) : Finset Point :=
  open Classical in
  raw.filter fun x => ¬ conflict raw round x

theorem mem_accepted_iff {raw : Finset Point} {round : Point → ℕ} {x : Point} :
    x ∈ accepted raw round ↔ x ∈ raw ∧ ¬ conflict raw round x := by
  classical
  exact Finset.mem_filter

theorem accepted_subset_raw (raw : Finset Point) (round : Point → ℕ) :
    accepted raw round ⊆ raw :=
  fun _ hx => (mem_accepted_iff.mp hx).1

/-- A collinear raw triple excludes a vertex whose round is maximal in the
triple. The rule applies also when two or three vertices share that round. -/
theorem accepted_no_three_collinear (raw : Finset Point) (round : Point → ℕ)
    {x y z : Point} (hx : x ∈ accepted raw round)
    (hy : y ∈ accepted raw round) (hz : z ∈ accepted raw round)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    det x y z ≠ 0 := by
  intro hdet
  obtain ⟨hxRaw, hxClean⟩ := mem_accepted_iff.mp hx
  obtain ⟨hyRaw, hyClean⟩ := mem_accepted_iff.mp hy
  obtain ⟨hzRaw, hzClean⟩ := mem_accepted_iff.mp hz
  rcases le_total (round x) (round y) with hxyRound | hyxRound
  · rcases le_total (round y) (round z) with hyzRound | hzyRound
    · apply hzClean
      exact ⟨x, hxRaw, y, hyRaw, hzx, hxy, hyz,
        hxyRound.trans hyzRound, hyzRound, by rwa [det_cycle y z x, det_cycle x y z]⟩
    · apply hyClean
      exact ⟨z, hzRaw, x, hxRaw, hyz, hzx, hxy, hzyRound, hxyRound,
        by rwa [det_cycle x y z]⟩
  · rcases le_total (round x) (round z) with hxzRound | hzxRound
    · apply hzClean
      exact ⟨x, hxRaw, y, hyRaw, hzx, hxy, hyz, hxzRound, hyxRound.trans hxzRound,
        by rwa [det_cycle y z x, det_cycle x y z]⟩
    · exact hxClean ⟨y, hyRaw, z, hzRaw, hxy, hyz, hzx, hyxRound, hzxRound, hdet⟩

end RawConflictDeletion
