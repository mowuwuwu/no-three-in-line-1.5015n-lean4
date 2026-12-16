import GridLineSupports

namespace OpenFlipWitness

open GridLineSupports

/-- A point is open if it has not been drawn and no line through it
contains two distinct drawn points. -/
def IsOpen (drawn : Set Point) (w : Point) : Prop :=
  w ∉ drawn ∧ ∀ a ∈ drawn, ∀ b ∈ drawn, a ≠ b → det w a b ≠ 0

theorem isOpen_of_subset {drawn drawn' : Set Point} (hSubset : drawn ⊆ drawn')
    {w : Point} (hOpen : IsOpen drawn' w) : IsOpen drawn w :=
  ⟨fun hw => hOpen.1 (hSubset hw),
    fun a ha b hb hab => hOpen.2 a (hSubset ha) b (hSubset hb) hab⟩

theorem closed_insert_stays_closed {drawn : Set Point} {w z : Point}
    (hClosed : ¬ IsOpen drawn w) : ¬ IsOpen (insert z drawn) w :=
  fun hOpen => hClosed (isOpen_of_subset (Set.subset_insert z drawn) hOpen)

private theorem det_swap (w a b : Point) : det w a b = -det w b a := by
  unfold det
  ring

/-- A witness on the flip line is either old or already present in the round.
The witness is distinct from both the affected point and the flipped point. -/
def OnFlipLine (w z x : Point) : Prop :=
  x ≠ w ∧ x ≠ z ∧ det w z x = 0

theorem closed_after_insert_iff {old fresh : Set Point} {w z : Point}
    (hOpen : IsOpen (old ∪ fresh) w) :
    ¬ IsOpen (insert z (old ∪ fresh)) w ↔
      w = z ∨ (∃ x ∈ old, OnFlipLine w z x) ∨
        (∃ x ∈ fresh, OnFlipLine w z x) := by
  classical
  constructor
  · intro hClosed
    by_contra! hNoWitness
    obtain ⟨hwz, hNoOld, hNoFresh⟩ := hNoWitness
    have noLineWitness (x : Point) (hx : x ∈ old ∪ fresh) (hxz : x ≠ z) :
        det w z x ≠ 0 := by
      have hxw : x ≠ w := fun h => hOpen.1 (h ▸ hx)
      intro hDet
      rcases hx with hxOld | hxFresh
      · exact hNoOld x hxOld ⟨hxw, hxz, hDet⟩
      · exact hNoFresh x hxFresh ⟨hxw, hxz, hDet⟩
    apply hClosed
    refine ⟨?_, ?_⟩
    · intro hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact hwz rfl
      · exact hOpen.1 hw
    · intro a ha b hb hab
      rcases Set.mem_insert_iff.mp ha with haEq | ha
      · subst a
        rcases Set.mem_insert_iff.mp hb with hbEq | hb
        · exact (hab hbEq.symm).elim
        · exact noLineWitness b hb hab.symm
      · rcases Set.mem_insert_iff.mp hb with hbEq | hb
        · subst b
          rw [det_swap w a z, neg_ne_zero]
          exact noLineWitness a ha hab
        · exact hOpen.2 a ha b hb hab
  · intro hCause hAfter
    have notOnLine (x : Point) (hx : x ∈ old ∪ fresh) :
        ¬ OnFlipLine w z x := by
      intro hLine
      exact hAfter.2 z (Set.mem_insert z _) x (Set.mem_insert_of_mem _ hx)
        hLine.2.1.symm hLine.2.2
    rcases hCause with hwz | ⟨x, hx, hLine⟩ | ⟨x, hx, hLine⟩
    · subst w
      exact hAfter.1 (Set.mem_insert z _)
    · exact notOnLine x (Or.inl hx) hLine
    · exact notOnLine x (Or.inr hx) hLine

/-- In the off-line term, the flipped point differs from the partner.
Closing an initially open partner is then equivalent to an old or fresh
witness on the flip line. -/
theorem closed_after_offline_insert_iff {old fresh : Set Point} {w v z : Point}
    (hOffLine : det w v z ≠ 0) (hOpen : IsOpen (old ∪ fresh) w) :
    ¬ IsOpen (insert z (old ∪ fresh)) w ↔
      (∃ x ∈ old, OnFlipLine w z x) ∨ (∃ x ∈ fresh, OnFlipLine w z x) := by
  have hwz : w ≠ z := by
    rintro rfl
    exact hOffLine (by simp [det])
  simpa [hwz] using closed_after_insert_iff (z := z) hOpen

end OpenFlipWitness
