import RawNibbleOutputHistory

/-! The terminal state retains enough information to reconstruct every earlier
state, including its compensators. This lets a terminal event assert that
all prefixes stayed inside the good region. -/

open GridLineSupports RawNibbleProcess RawNibbleOutputHistory

namespace NibbleReplayHistory

def decode (out : State) (t : ℕ) (v : Point) : Bool :=
  decide (v ∈ out.raw ∧ out.arrival v = t + 1)

theorem drawn_iff_decode (sc : Schedule) (bits : ℕ → Point → Bool) {t R : ℕ}
    (ht : t < R) (v : Point) :
    v ∈ drawn sc t (run sc bits t) (bits t) ↔ decode (run sc bits R) t v = true := by
  classical
  simp only [decode, decide_eq_true_eq]
  have hle : t + 1 ≤ R := ht
  constructor
  · intro hv
    have hnext : v ∈ (run sc bits (t + 1)).raw := Finset.mem_union_right _ hv
    refine ⟨run_raw_mono sc bits hle hnext, ?_⟩
    rw [run_arrival_stable sc bits hle hnext]
    exact advance_arrival_of_drawn sc t (run sc bits t) (bits t) hv
  · rintro ⟨hv, harr⟩
    have hnext : v ∈ (run sc bits (t + 1)).raw :=
      (run_raw_iff_final_arrival sc bits hle v).mpr ⟨hv, harr.le⟩
    have hnot : v ∉ (run sc bits t).raw := by
      intro hold
      have hle' := ((run_raw_iff_final_arrival sc bits ht.le v).mp hold).2
      omega
    change v ∈ (run sc bits t).raw ∪ drawn sc t (run sc bits t) (bits t) at hnext
    exact (Finset.mem_union.mp hnext).resolve_left hnot

theorem replay_eq (sc : Schedule) (bits : ℕ → Point → Bool) {R t : ℕ} (ht : t ≤ R) :
    run sc (decode (run sc bits R)) t = run sc bits t := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    have hd : drawn sc t (run sc bits t) (decode (run sc bits R) t) =
        drawn sc t (run sc bits t) (bits t) := by
      ext v
      constructor
      · intro hv
        exact (drawn_iff_decode sc bits ht v).mpr (Finset.mem_filter.mp hv).2
      · intro hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
          (drawn_iff_decode sc bits ht v).mp hv⟩
    simp only [run, ih (Nat.le_of_succ_le ht), advance, hd]

def allPrefixesGood (sc : Schedule) (good : ℕ → State → Prop) (R : ℕ) (out : State) : Prop :=
  ∀ t ≤ R, good t (run sc (decode out) t)

theorem allPrefixesGood_iff (sc : Schedule) (good : ℕ → State → Prop)
    (bits : ℕ → Point → Bool) (R : ℕ) :
    allPrefixesGood sc good R (run sc bits R) ↔ ∀ t ≤ R, good t (run sc bits t) := by
  unfold allPrefixesGood
  constructor
  · intro h t ht
    simpa only [replay_eq sc bits ht] using h t ht
  · intro h t ht
    rw [replay_eq sc bits ht]
    exact h t ht

end NibbleReplayHistory
