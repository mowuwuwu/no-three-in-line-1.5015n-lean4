import RawNibbleProcess

/-! Equivalence between sequential output deletion and the terminal
first-arrival description in §3.2. -/

open GridLineSupports RawNibbleProcess

namespace RawNibbleOutputHistory

theorem run_arrival_stable (sc : Schedule) (bits : ℕ → Point → Bool)
    {q t : ℕ} (hqt : q ≤ t) {v : Point} (hv : v ∈ (run sc bits q).raw) :
    (run sc bits t).arrival v = (run sc bits q).arrival v := by
  induction t with
  | zero =>
    have heq : q = 0 := Nat.eq_zero_of_le_zero hqt
    rw [heq]
  | succ t ih =>
    rcases eq_or_lt_of_le hqt with heq | hlt
    · rw [heq]
    · have hle : q ≤ t := Nat.le_of_lt_succ hlt
      change (advance sc t (run sc bits t) (bits t)).arrival v = (run sc bits q).arrival v
      rw [advance_arrival_of_raw sc t (run sc bits t) (bits t) (run_raw_mono sc bits hle hv)]
      exact ih hle

theorem conflict_stable (sc : Schedule) (bits : ℕ → Point → Bool)
    {q t : ℕ} (hqt : q ≤ t) {v : Point} (hv : v ∈ (run sc bits q).raw) :
    RawConflictDeletion.conflict (run sc bits q).raw (run sc bits q).arrival v ↔
      RawConflictDeletion.conflict (run sc bits t).raw (run sc bits t).arrival v := by
  have hvtime := run_arrival_stable sc bits hqt hv
  constructor
  · rintro ⟨w, hw, z, hz, hvw, hwz, hzv, hwtime, hztime, hcol⟩
    refine ⟨w, run_raw_mono sc bits hqt hw, z, run_raw_mono sc bits hqt hz,
      hvw, hwz, hzv, ?_, ?_, hcol⟩
    · simpa only [run_arrival_stable sc bits hqt hw, hvtime] using hwtime
    · simpa only [run_arrival_stable sc bits hqt hz, hvtime] using hztime
  · rintro ⟨w, hw, z, hz, hvw, hwz, hzv, hwtime, hztime, hcol⟩
    have hvbound : (run sc bits t).arrival v ≤ q :=
      hvtime ▸ run_arrival_le sc bits q hv
    have hwq := (run_raw_iff_final_arrival sc bits hqt w).mpr ⟨hw, hwtime.trans hvbound⟩
    have hzq := (run_raw_iff_final_arrival sc bits hqt z).mpr ⟨hz, hztime.trans hvbound⟩
    refine ⟨w, hwq, z, hzq, hvw, hwz, hzv, ?_, ?_, hcol⟩
    · simpa only [run_arrival_stable sc bits hqt hwq, hvtime] using hwtime
    · simpa only [run_arrival_stable sc bits hqt hzq, hvtime] using hztime

/-- The terminal filter preserves exactly the old retained points among all
old raw points. Later raw draws cannot retroactively change the decision. -/
theorem retained_iff_final (sc : Schedule) (bits : ℕ → Point → Bool)
    {q t : ℕ} (hqt : q ≤ t) (v : Point) :
    v ∈ retained (run sc bits q) ↔
      v ∈ (run sc bits q).raw ∧ v ∈ retained (run sc bits t) := by
  change v ∈ RawConflictDeletion.accepted _ _ ↔
    v ∈ (run sc bits q).raw ∧ v ∈ RawConflictDeletion.accepted _ _
  rw [RawConflictDeletion.mem_accepted_iff, RawConflictDeletion.mem_accepted_iff]
  constructor
  · rintro ⟨hv, hc⟩
    exact ⟨hv, run_raw_mono sc bits hqt hv, fun hc' => hc ((conflict_stable sc bits hqt hv).mpr hc')⟩
  · rintro ⟨hv, _, hc⟩
    exact ⟨hv, fun hc' => hc ((conflict_stable sc bits hqt hv).mp hc')⟩

end RawNibbleOutputHistory
