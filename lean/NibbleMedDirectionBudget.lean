import NibbleDirectionSupports

/-! Shell-size estimates for the canonical directions in the medium-line budgets. -/

open GridLineSupports NibbleClockWeights PrimitiveLineHitting
open scoped BigOperators Classical

namespace NibbleMedDirectionBudget

theorem mem_shortDirections_iff {a : ℕ} {d : Point} :
    d ∈ shortDirections a ↔ directionSize d ≤ a ∧
      Int.gcd d.1 d.2 = 1 ∧ (0 < d.1 ∨ d = (0, 1)) := by
  obtain ⟨x, y⟩ := d
  simp only [shortDirections, Finset.mem_filter, Finset.product_eq_sprod,
    Finset.mem_product, Finset.mem_Icc, directionSize, max_le_iff]
  rw [← abs_le, ← abs_le]
  simp only [← Int.natCast_natAbs, Nat.cast_le]

theorem shortDirections_shell_card_le (A a : ℕ) (ha : 0 < a) :
    ((shortDirections A).filter (fun d => directionSize d = a)).card ≤ 4 * a := by
  let V : Finset Point := ({(a : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(a : ℤ)) (a : ℤ)
  let H : Finset Point := Finset.Ico (1 : ℤ) (a : ℤ) ×ˢ ({-(a : ℤ), (a : ℤ)} : Finset ℤ)
  let X : Finset Point := {(0, 1)}
  have hsub : (shortDirections A).filter (fun d => directionSize d = a) ⊆ (V ∪ H) ∪ X := by
    intro d hd
    obtain ⟨hD, hs⟩ := Finset.mem_filter.mp hd
    rcases (mem_shortDirections_iff.mp hD).2.2 with hpos | haxis
    · have hdx : ((d.1.natAbs : ℕ) : ℤ) = d.1 := by
        rw [Int.natCast_natAbs, abs_of_pos hpos]
      have hdy : ((d.2.natAbs : ℕ) : ℤ) = |d.2| := Int.natCast_natAbs _
      have hy : |d.2| ≤ (a : ℤ) := by
        have hyNat : d.2.natAbs ≤ a := (le_max_right _ _).trans_eq hs
        exact hdy ▸ (by exact_mod_cast hyNat : ((d.2.natAbs : ℕ) : ℤ) ≤ (a : ℤ))
      have hx : d.1 ≤ (a : ℤ) := by
        have hxNat : d.1.natAbs ≤ a := (le_max_left _ _).trans_eq hs
        exact hdx ▸ (by exact_mod_cast hxNat : ((d.1.natAbs : ℕ) : ℤ) ≤ (a : ℤ))
      by_cases hxa : d.1 = (a : ℤ)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_singleton.mpr hxa, Finset.mem_Icc.mpr (abs_le.mp hy)⟩ : d ∈ V))
      · have hxa' : d.1 < (a : ℤ) := lt_of_le_of_ne hx hxa
        have hya : |d.2| = (a : ℤ) := by
          have hNat : d.2.natAbs = a := by
            have hNatX : d.1.natAbs < a := by exact_mod_cast (hdx.symm ▸ hxa')
            unfold directionSize at hs
            omega
          exact hdy ▸ (by exact_mod_cast hNat : ((d.2.natAbs : ℕ) : ℤ) = (a : ℤ))
        have hEnds : d.2 ∈ ({-(a : ℤ), (a : ℤ)} : Finset ℤ) := by
          rcases le_total 0 d.2 with h | h
          · rw [abs_of_nonneg h] at hya
            simp [hya]
          · rw [abs_of_nonpos h] at hya
            have h' : d.2 = -(a : ℤ) := by omega
            simp [h']
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, hxa'⟩, hEnds⟩ : d ∈ H))
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr haxis : d ∈ X)
  have hV : V.card = 2 * a + 1 := by
    unfold V
    rw [Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
    omega
  have hH : H.card ≤ (a - 1) * 2 := by
    have hends : ({-(a : ℤ), (a : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    have hwidth : (Finset.Ico (1 : ℤ) (a : ℤ)).card = a - 1 := by
      rw [Int.card_Ico]
      omega
    unfold H
    rw [Finset.card_product, hwidth]
    exact Nat.mul_le_mul_left _ hends
  have hX : X.card = 1 := Finset.card_singleton _
  calc
    _ ≤ ((V ∪ H) ∪ X).card := Finset.card_le_card hsub
    _ ≤ (V ∪ H).card + X.card := Finset.card_union_le _ _
    _ ≤ (V.card + H.card) + X.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 4 * a := by omega

/-- Group any nonnegative size weight over medium directions by size. -/
theorem medium_direction_sum_le (A0 A : ℕ) (f : ℕ → ℝ)
    (hf : ∀ a ∈ Finset.Icc (A0 + 1) A, 0 ≤ f a) :
    (∑ d ∈ (shortDirections A).filter (fun d => A0 < directionSize d),
      f (directionSize d)) ≤ ∑ a ∈ Finset.Icc (A0 + 1) A, (4 * (a : ℝ)) * f a := by
  let D := (shortDirections A).filter (fun d => A0 < directionSize d)
  have hmap : ∀ d ∈ D, directionSize d ∈ Finset.Icc (A0 + 1) A := by
    intro d hd
    obtain ⟨hdA, hd0⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨hd0, (mem_shortDirections_iff.mp hdA).1⟩
  change (∑ d ∈ D, f (directionSize d)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun d => f (directionSize d))]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha0 : 0 < a := (Nat.zero_lt_succ A0).trans_le (Finset.mem_Icc.mp ha).1
  let Da := D.filter (fun d => directionSize d = a)
  have hsub : Da ⊆ (shortDirections A).filter (fun d => directionSize d = a) := by
    intro d hd
    obtain ⟨hdD, hda⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hdD).1, hda⟩
  have hcard : (Da.card : ℝ) ≤ 4 * (a : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (shortDirections_shell_card_le A a ha0)
  change (∑ d ∈ Da, f (directionSize d)) ≤ _
  calc
    _ = ∑ _d ∈ Da, f a := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [(Finset.mem_filter.mp hd).2]
    _ = (Da.card : ℝ) * f a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (hf a ha)

/-- The discrete load on a line is at most its grid cardinality times the
pointwise load cap, divided by the grid side. -/
theorem load_le_pointwise_cap (plan : Plan) (q : ℕ) (v d : Point) (B : ℝ)
    (hcap : ∀ x ∈ plan.grid,
      (∑ r ∈ Finset.range q, if x ∈ plan.rectangle r then plan.increment r else 0) ≤ B) :
    load plan v d q ≤ B * ((lineVertices plan.grid v d).card : ℝ) / plan.side := by
  let L := lineVertices plan.grid v d
  have hround (r : ℕ) : lineVertices (plan.grid ∩ plan.rectangle r) v d =
      L.filter (fun x => x ∈ plan.rectangle r) := by
    ext x
    simp only [lineVertices, L, Finset.mem_filter, Finset.mem_inter]
    tauto
  calc
    _ = ∑ r ∈ Finset.range q, (∑ x ∈ L,
        if x ∈ plan.rectangle r then plan.increment r else 0) / plan.side := by
      unfold load
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hround, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = (∑ x ∈ L, ∑ r ∈ Finset.range q,
        if x ∈ plan.rectangle r then plan.increment r else 0) / plan.side := by
      rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ (∑ _x ∈ L, B) / plan.side := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun x hx => hcap x (Finset.mem_filter.mp hx).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm (L.card : ℝ) B]

/-- The pointwise cap gives the original `2 B / a` bound for primitive
directions of size `a` at most the grid side. -/
theorem load_le_two_mul_div_directionSize (plan : Plan) (q : ℕ) (v d : Point) (B : ℝ)
    (hB : 0 ≤ B) (hGrid : ∀ x ∈ plan.grid, inGrid plan.side x)
    (hp : Int.gcd d.1 d.2 = 1) (hd0 : 0 < directionSize d) (hdn : directionSize d ≤ plan.side)
    (hcap : ∀ x ∈ plan.grid,
      (∑ r ∈ Finset.range q, if x ∈ plan.rectangle r then plan.increment r else 0) ≤ B) :
    load plan v d q ≤ 2 * B / (directionSize d : ℝ) := by
  let L := lineVertices plan.grid v d
  have hstep : PrimitiveLineHarmonic.step d = (directionSize d : ℤ) := by
    simp [PrimitiveLineHarmonic.step, directionSize, Nat.cast_max]
  have hcard := PrimitiveLineHitting.line_grid_card_mul_step_lt v d plan.side L hp
    (by rw [hstep]; exact_mod_cast hd0) (fun x hx => hGrid x (Finset.mem_filter.mp hx).1)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  rw [hstep] at hcard
  have hcardR : (L.card : ℝ) * (directionSize d : ℝ) < (plan.side : ℝ) + directionSize d := by
    exact_mod_cast hcard
  have hdR : (directionSize d : ℝ) ≤ plan.side := by exact_mod_cast hdn
  have hside : (0 : ℝ) < plan.side := by exact_mod_cast (hd0.trans_le hdn)
  have hdir : (0 : ℝ) < directionSize d := by exact_mod_cast hd0
  have hdiv : (L.card : ℝ) / plan.side ≤ 2 / (directionSize d : ℝ) :=
    (div_le_div_iff₀ hside hdir).mpr (by linarith only [hcardR, hdR])
  calc
    _ ≤ B * (L.card : ℝ) / plan.side := load_le_pointwise_cap plan q v d B hcap
    _ = B * ((L.card : ℝ) / plan.side) := mul_div_assoc _ _ _
    _ ≤ B * (2 / (directionSize d : ℝ)) := mul_le_mul_of_nonneg_left hdiv hB
    _ = _ := by ring

end NibbleMedDirectionBudget
