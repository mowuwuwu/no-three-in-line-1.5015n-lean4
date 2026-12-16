import CertificateRectangleSchedule
import CertificateLeafPartition

/-! The exact sorted rectangles and their grid schedules from the full
certificate source. The numerical bound for each parent leaf is a separate obligation. -/

open CertificateLeafCover CertificateLeafHalfOpen CertificateLeafPartition
open CertificateRectangleSchedule NibbleRectanglePlan

namespace CertificateScheduleSetup

noncomputable def certifiedSchedule (cutoff : ℕ) (η : ℝ) (n : ℕ) : RawNibbleProcess.Schedule :=
  rectangleSchedule (stages fullLeaves) cutoff η n

theorem halfOpen_of_piece {p : Piece} {x y : ℝ} (h : (x, y) ∈ region (rectangle p)) :
    halfOpen p.leaf x y := by
  simp only [region, rectangle, Set.mem_prod, Set.mem_Ico, clippedLeft, clippedRight,
    Rat.cast_max, Rat.cast_min, max_le_iff, lt_min_iff] at h
  rcases h with ⟨⟨⟨hx₁, _⟩, hx₂, _⟩, ⟨⟨hy₁, _⟩, hy₂, _⟩⟩
  exact ⟨by simpa [axisLeft] using hx₁,
    by simpa [axisRight, axisLeft, Nat.cast_add] using hx₂,
    by simpa [axisLeft] using hy₁,
    by simpa [axisRight, axisLeft, Nat.cast_add] using hy₂⟩

theorem actual_piece_partition {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∃! p, p ∈ orderedPieces fullLeaves ∧ (x, y) ∈ region (rectangle p) := by
  obtain ⟨leaf, ⟨hm, hxL, hxU, hyL, hyU⟩, huniq⟩ := full_leaves_partition hx0 hx1 hy0 hy1
  obtain ⟨p, hp, hpLeaf, hpMem⟩ := exists_orderedPiece_of_leaf hm hx0 hx1 hy0 hy1
    ⟨by simpa [axisLeft] using hxL, by simpa [axisRight, axisLeft, Nat.cast_add] using hxU⟩
    ⟨by simpa [axisLeft] using hyL, by simpa [axisRight, axisLeft, Nat.cast_add] using hyU⟩
  refine ⟨p, ⟨hp, hpMem⟩, ?_⟩
  rintro q ⟨hq, hqMem⟩
  have hqLeaf := huniq q.leaf ⟨(mem_orderedPieces.mp hq).1, halfOpen_of_piece hqMem⟩
  exact piece_unique_in_leaf (hqLeaf.trans hpLeaf.symm) hqMem hpMem

end CertificateScheduleSetup
