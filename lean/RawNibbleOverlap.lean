import RawNibbleProcess
import NibbleOverlapFactors
import Mathlib.Data.Finset.Card

/-! Necessity of avoiding the old active blockers in Lemma 4.1.
Only the envelope cylinder is asserted to factorise across coordinates. -/

open GridLineSupports RawNibbleProcess
open scoped BigOperators

namespace RawNibbleOverlap

theorem witnesses_eq_raw_line_of_open (s : State) {v w : Point}
    (hv : v ∉ s.raw) :
    witnesses s v w = s.raw.filter (fun z => det v w z = 0) := by
  classical
  ext z
  simp only [witnesses, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · intro h
    exact ⟨h.1, fun e => hv (e ▸ h.1), h.2⟩

theorem open_after_avoids_blockers (sc : Schedule) (t : ℕ) (s : State)
    (bits : Point → Bool) {v : Point}
    (hopen : OpenFlipWitness.IsOpen ((advance sc t s bits).raw : Set Point) v) :
    Disjoint (drawn sc t s bits) (longBlockers sc t s v) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro w hdraw hblocked
  have hcard : (witnesses s v w).card = 1 := (Finset.mem_filter.mp hblocked).2.2.2
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
  have hzIn : z ∈ witnesses s v w := by simp [hz]
  have hzw : z ≠ w :=
    fun h => Finset.disjoint_left.mp (drawn_disjoint_raw sc t s bits)
      hdraw (h ▸ (Finset.mem_filter.mp hzIn).1)
  have hwnew : w ∈ (advance sc t s bits).raw :=
    Finset.mem_union_right _ hdraw
  have hznew : z ∈ (advance sc t s bits).raw :=
    advance_raw_subset sc t s bits (Finset.mem_filter.mp hzIn).1
  exact hopen.2 w hwnew z hznew (Ne.symm hzw) (Finset.mem_filter.mp hzIn).2.2

/-- Expanded cumulative long-line compensator from §3.2, equation (222). -/
theorem longSurvival_expanded (sc : Schedule) (bits : ℕ → Point → Bool) (t : ℕ) (v : Point) :
    (run sc bits t).longSurvival v = ∏ j ∈ Finset.range t,
      ∏ w ∈ longBlockers sc j (run sc bits j) v, (1 - sampling sc j (run sc bits j) w) := by
  induction t with
  | zero => simp [run, initial]
  | succ t ih =>
    change nextLongSurvival sc t (run sc bits t) v = _
    rw [nextLongSurvival, Finset.prod_range_succ, ih]

theorem longSurvival_pos_on_uncapped_path (sc : Schedule) (bits : ℕ → Point → Bool)
    (t : ℕ) (v : Point)
    (h : ∀ j < t, ∀ w ∈ longBlockers sc j (run sc bits j) v, sampling sc j (run sc bits j) w < 1) :
    0 < (run sc bits t).longSurvival v := by
  rw [longSurvival_expanded]
  exact Finset.prod_pos fun j hj => Finset.prod_pos fun w hw =>
    sub_pos.mpr (h j (Finset.mem_range.mp hj) w hw)

end RawNibbleOverlap
