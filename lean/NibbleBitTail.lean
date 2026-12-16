import NibbleBitRoundLaw

open RawNibbleProcess RawNibbleLaw NibbleBitExposure NibbleBitRoundLaw

namespace NibbleBitTail

/-- The vertex-exposure Freedman bound under the actual round law.
The terminal path implication can use the predictable variance budget
accumulated by `bitAdvance`, including a weighted per-coordinate budget. -/
theorem terminal_tail_le (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (R : ℕ) (M V boundary : ℝ) (hM : 0 < M) (hV : 0 < V) (hb : 0 < boundary)
    (hflip : ∀ r s i x, |score r s (Function.update x i true) -
      score r s (Function.update x i false)| ≤ M)
    (event : State → Prop) [DecidablePred event]
    (hpath : ∀ out, bitReachable sc order hk active score (k * R) 0 (initialExposure sc) out →
      event out.state → boundary ≤ |out.value| ∧ out.variation ≤ V) :
    expectationFrom sc (fun out => if event out then 1 else 0) R 0 initial ≤
      2 * Real.exp (-(min (boundary ^ 2 / V) (boundary / M)) / 4) := by
  classical
  let hit (_ : ℕ) (st : ExposureState sc) :=
    (boundary ≤ st.value ∧ st.variation ≤ V) ∨ (boundary ≤ -st.value ∧ st.variation ≤ V)
  have hterm (out : ExposureState sc)
      (hr : bitReachable sc order hk active score (k * R) 0 (initialExposure sc) out) :
      (if event out.state then (1 : ℝ) else 0) ≤
        @ite ℝ (hit (k * R) out) (Classical.propDecidable _) 1 0 := by
    by_cases he : event out.state
    · obtain ⟨hd, hv⟩ := hpath out hr he
      have hh : hit (k * R) out := by
        by_cases h : 0 ≤ out.value
        · exact Or.inl ⟨by simpa only [abs_of_nonneg h] using hd, hv⟩
        · exact Or.inr ⟨by simpa only [abs_of_nonpos (le_of_not_ge h)] using hd, hv⟩
      simp [he, hh]
    · rw [ite_eq_right he]
      split <;> norm_num
  have hround := round_terminal_probability_le_bit_hitting sc order hk active score hinc hshort
    (fun out => if event out then (1 : ℝ) else 0) (fun _ => by split <;> norm_num) hit R hterm
  exact hround.trans (FiniteFreedman.freedman_two_sided
    (bitExposure_bounded sc order hk active score (k * R) M hM.le hinc hshort hflip) rfl rfl hb hV hM)

end NibbleBitTail
