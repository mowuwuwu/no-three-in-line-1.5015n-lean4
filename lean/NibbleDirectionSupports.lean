import NibbleClockWeights
import PrimitiveLineHitting

namespace NibbleDirectionSupports

open GridLineSupports PrimitiveLineDivisors NibbleClockWeights

private theorem canonical_direction_eq_of_det_zero {d e : Point}
    (hd : 0 < d.1 ∨ d = (0, 1))
    (he : 0 < e.1 ∨ e = (0, 1))
    (hdPrimitive : Int.gcd d.1 d.2 = 1)
    (hePrimitive : Int.gcd e.1 e.2 = 1)
    (hDet : detFromLine (0, 0) d e = 0) : d = e := by
  obtain ⟨k, hk⟩ := PrimitiveLineHitting.exists_pointAt_of_det_zero hdPrimitive hDet
  have hX : e.1 = k * d.1 := by
    simpa [pointAt] using (congrArg Prod.fst hk).symm
  have hY : e.2 = k * d.2 := by
    simpa [pointAt] using (congrArg Prod.snd hk).symm
  rcases hd with hdPos | rfl
  · rcases he with hePos | rfl
    · have hkPos : 0 < k := by
        by_contra! h
        have hMul := mul_nonpos_of_nonpos_of_nonneg h hdPos.le
        linarith [hX]
      have hBezout := Int.gcd_eq_gcd_ab e.1 e.2
      rw [hePrimitive] at hBezout
      have hkDvd : k ∣ (1 : ℤ) := by
        refine ⟨d.1 * Int.gcdA e.1 e.2 + d.2 * Int.gcdB e.1 e.2, ?_⟩
        change (1 : ℤ) = _ at hBezout
        calc
          _ = e.1 * Int.gcdA e.1 e.2 + e.2 * Int.gcdB e.1 e.2 := hBezout
          _ = _ := by rw [hX, hY]; ring
      have hkOne : k = 1 := le_antisymm (Int.le_of_dvd (by norm_num) hkDvd) (by omega)
      exact Prod.ext (by simpa [hkOne] using hX.symm) (by simpa [hkOne] using hY.symm)
    · have hkZero : k = 0 := by
        have h : k * d.1 = 0 := by simpa using hX.symm
        exact (mul_eq_zero.mp h).resolve_right hdPos.ne'
      simp [hkZero] at hY
  · have hx0 : e.1 = 0 := by simpa using hX
    exact (he.resolve_left (by simp [hx0])).symm

theorem detFromLine_ne_zero_of_shortDirections {A : ℕ} {d e : Point}
    (hd : d ∈ shortDirections A) (he : e ∈ shortDirections A) (hne : d ≠ e) :
    detFromLine (0, 0) d e ≠ 0 := by
  intro hDet
  obtain ⟨hdPrimitive, hdOrient⟩ := (Finset.mem_filter.mp hd).2
  obtain ⟨hePrimitive, heOrient⟩ := (Finset.mem_filter.mp he).2
  exact hne (canonical_direction_eq_of_det_zero hdOrient heOrient hdPrimitive hePrimitive hDet)

/-- The vertices whose draw indicators enter one short-line factor. -/
def lineSupport (F : Finset Point) (v d : Point) : Finset Point :=
  lineVertices (F.erase v) v d

theorem lineSupport_pairwiseDisjoint (A : ℕ) (F : Finset Point) (v : Point) :
    (↑(shortDirections A) : Set Point).PairwiseDisjoint (lineSupport F v) := by
  intro d hd e he hne
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  have hNe := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
  have hD := (Finset.mem_filter.mp hx).2
  have hE := (Finset.mem_filter.mp hx').2
  have hRebase (u y : Point) : det v (pointAt v u 1) y = detFromLine v u y := by
    simp [det, detFromLine, pointAt]
  have hDirections :
      det v (pointAt v d 1) (pointAt v e 1) = detFromLine (0, 0) d e := by
    rw [hRebase]
    simp [detFromLine, pointAt]
  have hNonzero : det v (pointAt v d 1) (pointAt v e 1) ≠ 0 := by
    rw [hDirections]
    exact detFromLine_ne_zero_of_shortDirections hd he hne
  exact hNe (eq_center_of_det_eq_zero hNonzero ((hRebase d x).trans hD) ((hRebase e x).trans hE))

theorem plan_rectangle_support_pairwiseDisjoint (plan : Plan) (q : ℕ) (v : Point) :
    (↑(shortDirections plan.cutoff) : Set Point).PairwiseDisjoint
      (lineSupport (plan.grid ∩ plan.rectangle q) v) :=
  lineSupport_pairwiseDisjoint _ _ _

theorem candidate_support_pairwiseDisjoint (plan : Plan)
    (q : ℕ) (s : RawNibbleProcess.State) (v : Point) :
    (↑(shortDirections plan.cutoff) : Set Point).PairwiseDisjoint
      (lineSupport (RawNibbleProcess.candidates (schedule plan) q s) v) :=
  lineSupport_pairwiseDisjoint _ _ _

/-- Changing the assignment off the eligible support preserves the new
hit count for this direction, so each factor reads only its own coordinates. -/
theorem lineHit_count_congr (F : Finset Point) (v d : Point) (bits other : Point → Bool)
    (hAgree : ∀ x ∈ lineSupport F v d, bits x = other x) :
    ((lineSupport F v d).filter fun x => bits x = true).card =
      ((lineSupport F v d).filter fun x => other x = true).card := by
  congr 1
  exact Finset.filter_congr fun x hx => by rw [hAgree x hx]

end NibbleDirectionSupports
