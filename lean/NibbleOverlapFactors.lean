import PrefixBernoulli
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Exact round cylinder and compensator cancellation in Lemma 4.1.
The open-set event is subsequently bounded by this cylinder event. -/

open PrefixBernoulli
open scoped BigOperators

namespace NibbleOverlapFactors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem include_avoid_cylinder (p : ι → ℝ) (take avoid : Finset ι)
    (hdisj : Disjoint take avoid) :
    (∑ x : ι → Bool,
      if (∀ i ∈ take, x i = true) ∧ (∀ i ∈ avoid, x i = false) then law p x else 0) =
      (∏ i ∈ take, p i) * ∏ i ∈ avoid, (1 - p i) := by
  classical
  let fixed : ι → Bool := fun i => decide (i ∈ take)
  have hevent (x : ι → Bool) :
      ((∀ i ∈ take, x i = true) ∧ (∀ i ∈ avoid, x i = false)) ↔
        agrees (take ∪ avoid) fixed x := by
    constructor
    · rintro ⟨ht, ha⟩ i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · simpa [fixed, hi] using ht i hi
      · have hn : i ∉ take := fun hm => Finset.disjoint_left.mp hdisj hm hi
        simpa [fixed, hn] using ha i hi
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · simpa [fixed, hi] using h i (Finset.mem_union_left _ hi)
      · have hn : i ∉ take := fun hm => Finset.disjoint_left.mp hdisj hm hi
        simpa [fixed, hn] using h i (Finset.mem_union_right _ hi)
  simp_rw [hevent]
  rw [prefixMass_eq_sum]
  unfold prefixMass
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_union hdisj]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [fixed, hi, weight]
  · apply Finset.prod_congr rfl
    intro i hi
    have hn : i ∉ take := fun hm => Finset.disjoint_left.mp hdisj hm hi
    simp [fixed, hn, weight]

/-- Multiplication by the old long-line weight cancels its reciprocal in the
sampling probability. This is the cancellation used in Lemma 4.1. -/
theorem cancel_old_long_weight {δ n short long : ℝ} (hn : 0 < n)
    (hs : 0 < short) (hl : 0 < long) :
    (δ / (n * (short * long))) * long = δ / (n * short) := by
  field_simp

theorem cancel_old_long_weight_upper {δ n short long : ℝ} (hn : 0 < n)
    (hs : 0 < short) (hl : 0 < long) :
    min 1 (δ / (n * (short * long))) * long ≤ δ / (n * short) :=
  (mul_le_mul_of_nonneg_right (min_le_right _ _) hl.le).trans_eq
    (cancel_old_long_weight hn hs hl)

theorem reciprocal_survival_le_exp {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1 / 2) :
    (1 - p)⁻¹ ≤ Real.exp (2 * p) := by
  have hpos : 0 < 1 - p := by linarith
  rw [inv_eq_one_div]
  apply (div_le_iff₀ hpos).2
  calc
    1 ≤ (1 + 2 * p) * (1 - p) := by nlinarith [mul_nonneg h₀ (show 0 ≤ 1 - 2 * p by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (2 * p)]) hpos.le

omit [Fintype ι] in
def survivalProduct (p : ι → ℝ) (f : Finset ι) : ℝ :=
  ∏ x ∈ f, (1 - p x)

omit [Fintype ι] [DecidableEq ι] in
theorem survivalProduct_pos (p : ι → ℝ) (f : Finset ι) (hp : ∀ x, p x ≤ 1 / 2) :
    0 < survivalProduct p f :=
  Finset.prod_pos fun x _ => by linarith [hp x]

omit [Fintype ι] in
theorem reciprocal_product_le_exp (p : ι → ℝ) (f : Finset ι)
    (h₀ : ∀ x, 0 ≤ p x) (h₁ : ∀ x, p x ≤ 1 / 2) :
    (survivalProduct p f)⁻¹ ≤ Real.exp (∑ x ∈ f, 2 * p x) := by
  induction f using Finset.induction_on with
  | empty => simp [survivalProduct]
  | @insert x f hx ih =>
    rw [Finset.sum_insert hx, Real.exp_add, survivalProduct, Finset.prod_insert hx, mul_inv_rev,
      mul_comm ((∏ y ∈ f, (1 - p y))⁻¹)]
    exact mul_le_mul (reciprocal_survival_le_exp (h₀ x) (h₁ x)) ih
      (inv_nonneg.mpr (survivalProduct_pos p f h₁).le) (Real.exp_nonneg _)

omit [Fintype ι] in
/-- When inserting a new blocker set, unique, still-forbidden vertices
cancel exactly. Only the prescribed draws or prior blockers incur cost. -/
theorem survival_union_sdiff_upper (p : ι → ℝ) (old new required : Finset ι)
    (h₀ : ∀ x, 0 ≤ p x) (h₁ : ∀ x, p x ≤ 1 / 2) :
    survivalProduct p ((old ∪ new) \ required) ≤
      survivalProduct p (old \ required) * survivalProduct p new *
        Real.exp (∑ x ∈ new ∩ (old ∪ required), 2 * p x) := by
  have hset : (old ∪ new) \ required = (old \ required) ∪ (new \ (old ∪ required)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hdisj : Disjoint (old \ required) (new \ (old ∪ required)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1)
  have hdiff : new \ (old ∪ required) = new \ (new ∩ (old ∪ required)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hprod : survivalProduct p (new \ (old ∪ required)) =
      survivalProduct p new / survivalProduct p (new ∩ (old ∪ required)) := by
    rw [hdiff]
    have hpos : survivalProduct p (new ∩ (old ∪ required)) ≠ 0 :=
      (survivalProduct_pos p (new ∩ (old ∪ required)) h₁).ne'
    unfold survivalProduct at hpos ⊢
    rw [eq_div_iff hpos, Finset.prod_sdiff (Finset.inter_subset_left : new ∩ (old ∪ required) ⊆ new)]
  unfold survivalProduct at ⊢
  rw [hset, Finset.prod_union hdisj]
  change survivalProduct p (old \ required) * survivalProduct p (new \ (old ∪ required)) ≤ _
  rw [hprod, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (reciprocal_product_le_exp p _ h₀ h₁)
    (mul_nonneg (survivalProduct_pos p _ h₁).le (survivalProduct_pos p _ h₁).le)

omit [Fintype ι] in
def unions : List (Finset ι) → Finset ι
  | [] => ∅
  | f :: tail => unions tail ∪ f

omit [Fintype ι] in
def overlapCost (p : ι → ℝ) (required : Finset ι) : List (Finset ι) → ℝ
  | [] => 0
  | f :: tail => overlapCost p required tail + ∑ x ∈ f ∩ (unions tail ∪ required), 2 * p x

omit [Fintype ι] in
/-- Several blockers may have the same neighbourhood. Keeping the list order
counts each old factor in the product while using set union in the event. -/
theorem survival_unions_upper (p : ι → ℝ) (required : Finset ι) (sets : List (Finset ι))
    (h₀ : ∀ x, 0 ≤ p x) (h₁ : ∀ x, p x ≤ 1 / 2) :
    survivalProduct p (unions sets \ required) ≤
      (sets.map (survivalProduct p)).prod * Real.exp (overlapCost p required sets) := by
  induction sets with
  | nil => simp [unions, overlapCost, survivalProduct]
  | cons f tail ih =>
    simp only [unions, overlapCost, List.map_cons, List.prod_cons, Real.exp_add]
    refine (survival_union_sdiff_upper p (unions tail) f required h₀ h₁).trans ?_
    have hf : 0 ≤ survivalProduct p f := (survivalProduct_pos p f h₁).le
    calc
      _ ≤ ((tail.map (survivalProduct p)).prod * Real.exp (overlapCost p required tail)) *
          survivalProduct p f * Real.exp (∑ x ∈ f ∩ (unions tail ∪ required), 2 * p x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ih hf) (Real.exp_nonneg _)
      _ = _ := by ring

end NibbleOverlapFactors
