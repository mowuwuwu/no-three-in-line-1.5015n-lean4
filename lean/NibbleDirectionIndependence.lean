import NibbleDirectionSupports
import Mathlib.Data.Fintype.BigOperators

namespace NibbleDirectionIndependence

open PrefixBernoulli
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def IsLocal (support : Finset ι) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ support, x i = y i) → f x = f y

private def exchange (t : Finset ι) (xy : (ι → Bool) × (ι → Bool)) :
    (ι → Bool) × (ι → Bool) :=
  (fun i => if i ∈ t then xy.2 i else xy.1 i,
    fun i => if i ∈ t then xy.1 i else xy.2 i)

omit [Fintype ι] in
private theorem exchange_involutive (t : Finset ι) : Function.Involutive (exchange t) := by
  intro xy
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ t <;> simp [exchange, hi]

private theorem exchange_mass (p : ι → ℝ) (revealed t : Finset ι) (a : ι → Bool)
    (xy : (ι → Bool) × (ι → Bool)) :
    kernel p revealed a (exchange t xy).1 * kernel p revealed a (exchange t xy).2 =
      kernel p revealed a xy.1 * kernel p revealed a xy.2 := by
  unfold kernel
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ t
  · simp [exchange, hi, mul_comm]
  · simp [exchange, hi]

theorem kernel_expect_mul_of_disjoint (p : ι → ℝ) (revealed : Finset ι) (a : ι → Bool)
    (s t : Finset ι) (f g : (ι → Bool) → ℝ)
    (h : Disjoint s t) (hf : IsLocal s f) (hg : IsLocal t g) :
    (∑ x, kernel p revealed a x * (f x * g x)) =
      (∑ x, kernel p revealed a x * f x) * (∑ x, kernel p revealed a x * g x) := by
  let K := kernel p revealed a
  calc
    _ = ∑ x, ∑ y, K x * K y * (f x * g x) := by
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = (K x * (f x * g x)) * ∑ y, K y := by
          rw [show (∑ y, K y) = 1 from kernel_sum p revealed a, mul_one]
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ = ∑ xy : (ι → Bool) × (ι → Bool), K xy.1 * K xy.2 * (f xy.1 * g xy.1) :=
      (Fintype.sum_prod_type (fun xy : (ι → Bool) × (ι → Bool) =>
        K xy.1 * K xy.2 * (f xy.1 * g xy.1))).symm
    _ = ∑ xy : (ι → Bool) × (ι → Bool), K xy.1 * K xy.2 * (f xy.1 * g xy.2) := by
      apply Fintype.sum_equiv (Function.Involutive.toPerm (exchange t) (exchange_involutive t))
      intro xy
      change K xy.1 * K xy.2 * (f xy.1 * g xy.1) =
        K (exchange t xy).1 * K (exchange t xy).2 *
          (f (exchange t xy).1 * g (exchange t xy).2)
      rw [show K (exchange t xy).1 * K (exchange t xy).2 = K xy.1 * K xy.2
        from exchange_mass p revealed t a xy]
      have hf' : f (exchange t xy).1 = f xy.1 := by
        apply hf
        intro i hi
        have hit : i ∉ t := fun ht => Finset.disjoint_left.mp h hi ht
        simp [exchange, hit]
      have hg' : g (exchange t xy).2 = g xy.1 := by
        apply hg
        intro i hi
        simp [exchange, hi]
      rw [hf', hg']
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring

theorem law_expect_mul_of_disjoint (p : ι → ℝ) (s t : Finset ι) (f g : (ι → Bool) → ℝ)
    (h : Disjoint s t) (hf : IsLocal s f) (hg : IsLocal t g) :
    (∑ x, law p x * (f x * g x)) =
      (∑ x, law p x * f x) * (∑ x, law p x * g x) := by
  simpa [kernel, coordinate, law] using
    kernel_expect_mul_of_disjoint p ∅ (fun _ => false) s t f g h hf hg

/-- Joint product moment for any finite family of factors depending on
pairwise disjoint coordinate blocks. Revealed coordinates may be frozen. -/
theorem kernel_expect_prod_of_pairwiseDisjoint {J : Type*} [DecidableEq J]
    (p : ι → ℝ) (revealed : Finset ι) (a : ι → Bool)
    (D : Finset J) (support : J → Finset ι) (f : J → (ι → Bool) → ℝ)
    (hDisjoint : (↑D : Set J).PairwiseDisjoint support)
    (hLocal : ∀ j ∈ D, IsLocal (support j) (f j)) :
    (∑ x, kernel p revealed a x * ∏ j ∈ D, f j x) =
      ∏ j ∈ D, ∑ x, kernel p revealed a x * f j x := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa using kernel_sum p revealed a
  | @insert i D hi ih =>
    have hi' : i ∈ (↑(insert i D) : Set J) := Finset.mem_insert_self _ _
    have hSubset : (↑D : Set J) ⊆ ↑(insert i D) := by
      intro j hj
      exact Finset.mem_insert_of_mem hj
    have hBlock : Disjoint (support i) (D.biUnion support) := by
      apply Finset.disjoint_left.mpr
      intro k hk hk'
      obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk'
      have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      exact Finset.disjoint_left.mp (hDisjoint hi' (hSubset hj) hij) hk hkj
    have hProduct : IsLocal (D.biUnion support) (fun x => ∏ j ∈ D, f j x) := by
      intro x y hxy
      apply Finset.prod_congr rfl
      intro j hj
      exact hLocal j (hSubset hj) x y
        (fun k hk => hxy k (Finset.mem_biUnion.mpr ⟨j, hj, hk⟩))
    simp only [Finset.prod_insert hi]
    rw [kernel_expect_mul_of_disjoint p revealed a (support i) (D.biUnion support)
      (f i) (fun x => ∏ j ∈ D, f j x) hBlock (hLocal i hi') hProduct,
      ih (hDisjoint.subset hSubset) (fun j hj => hLocal j (hSubset hj))]

theorem law_expect_prod_of_pairwiseDisjoint {J : Type*} [DecidableEq J]
    (p : ι → ℝ) (D : Finset J) (support : J → Finset ι) (f : J → (ι → Bool) → ℝ)
    (hDisjoint : (↑D : Set J).PairwiseDisjoint support)
    (hLocal : ∀ j ∈ D, IsLocal (support j) (f j)) :
    (∑ x, law p x * ∏ j ∈ D, f j x) = ∏ j ∈ D, ∑ x, law p x * f j x := by
  simpa [kernel, coordinate, law] using
    kernel_expect_prod_of_pairwiseDisjoint p ∅ (fun _ => false) D support f hDisjoint hLocal

theorem conditional_expect_prod_of_pairwiseDisjoint {J : Type*} [DecidableEq J]
    (p : ι → ℝ) (revealed : Finset ι) (a : ι → Bool)
    (D : Finset J) (support : J → Finset ι) (f : J → (ι → Bool) → ℝ)
    (hDisjoint : (↑D : Set J).PairwiseDisjoint support)
    (hLocal : ∀ j ∈ D, IsLocal (support j) (f j))
    (hMass : prefixMass p revealed a ≠ 0) :
    ((∑ x, (if agrees revealed a x then law p x else 0) * ∏ j ∈ D, f j x) /
      prefixMass p revealed a) =
      ∏ j ∈ D, ((∑ x, (if agrees revealed a x then law p x else 0) * f j x) /
        prefixMass p revealed a) := by
  classical
  simp_rw [conditional_expectation p revealed a _ hMass]
  exact kernel_expect_prod_of_pairwiseDisjoint p revealed a D support f hDisjoint hLocal

open GridLineSupports NibbleClockWeights RawNibbleProcess NibbleDirectionSupports

noncomputable def candidateLineSupport (plan : Plan) (q : ℕ) (s : State) (v d : Point) :
    Finset (schedule plan).grid :=
  (schedule plan).grid.attach.filter fun w =>
    w.val ∈ lineSupport (candidates (schedule plan) q s) v d

theorem candidateLineSupport_pairwiseDisjoint (plan : Plan) (q : ℕ) (s : State) (v : Point) :
    (↑(shortDirections plan.cutoff) : Set Point).PairwiseDisjoint
      (candidateLineSupport plan q s v) := by
  intro d hd e he hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp (candidate_support_pairwiseDisjoint plan q s v hd he hne)
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

noncomputable def shortLineHits (plan : Plan) (q : ℕ) (s : State) (v d : Point)
    (bits : (schedule plan).grid → Bool) : ℕ :=
  ((candidateLineSupport plan q s v d).filter fun w => bits w = true).card

private theorem line_hits_local (plan : Plan) (q : ℕ) (s : State) (v d : Point) (g : ℕ → ℝ) :
    IsLocal (candidateLineSupport plan q s v d) (fun bits => g (shortLineHits plan q s v d bits)) := by
  intro x y hxy
  unfold shortLineHits
  have hFilter :
      ((candidateLineSupport plan q s v d).filter fun w => x w = true) =
        (candidateLineSupport plan q s v d).filter (fun w => y w = true) :=
    Finset.filter_congr fun w hw => by rw [hxy w hw]
  exact congrArg (fun support : Finset (schedule plan).grid => g support.card) hFilter

/-- Products of the actual short-line hit factors factor under the
transition law at a fixed old state. The functions may incorporate any
old hit counts and the deterministic clocks. -/
theorem round_expect_prod_shortLineHits (plan : Plan) (q : ℕ) (s : State) (v : Point)
    (g : Point → ℕ → ℝ) :
    (∑ bits, roundLaw (schedule plan) q s bits *
      ∏ d ∈ shortDirections plan.cutoff, g d (shortLineHits plan q s v d bits)) =
      ∏ d ∈ shortDirections plan.cutoff, ∑ bits, roundLaw (schedule plan) q s bits *
        g d (shortLineHits plan q s v d bits) := by
  unfold roundLaw
  exact law_expect_prod_of_pairwiseDisjoint _ _ _ _
    (candidateLineSupport_pairwiseDisjoint plan q s v)
    (fun d _ => line_hits_local plan q s v d (g d))

/-- The optional self-inclusion factor reads the base coordinate, which
is excluded from every line factor's support. -/
theorem round_expect_self_mul_prod_shortLineHits (plan : Plan) (q : ℕ) (s : State)
    (v : (schedule plan).grid) (self : Bool → ℝ) (g : Point → ℕ → ℝ) :
    (∑ bits, roundLaw (schedule plan) q s bits *
      (self (bits v) *
        ∏ d ∈ shortDirections plan.cutoff, g d (shortLineHits plan q s v d bits))) =
      (∑ bits, roundLaw (schedule plan) q s bits * self (bits v)) *
        ∏ d ∈ shortDirections plan.cutoff, ∑ bits, roundLaw (schedule plan) q s bits *
          g d (shortLineHits plan q s v d bits) := by
  classical
  let D := shortDirections plan.cutoff
  let support := candidateLineSupport plan q s v
  let f (bits : (schedule plan).grid → Bool) := ∏ d ∈ D, g d (shortLineHits plan q s v d bits)
  have hDisjoint : Disjoint ({v} : Finset (schedule plan).grid) (D.biUnion support) := by
    apply Finset.disjoint_singleton_left.mpr
    intro hv
    obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hv
    have hOn := (Finset.mem_filter.mp hd).2
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp hOn).1).1 rfl
  have hSelf : IsLocal ({v} : Finset (schedule plan).grid) (fun bits => self (bits v)) := by
    intro x y hxy
    exact congrArg self (hxy v (Finset.mem_singleton_self _))
  have hProduct : IsLocal (D.biUnion support) f := by
    intro x y hxy
    apply Finset.prod_congr rfl
    intro d hd
    exact line_hits_local plan q s v d (g d) x y
      (fun w hw => hxy w (Finset.mem_biUnion.mpr ⟨d, hd, hw⟩))
  change (∑ bits, roundLaw (schedule plan) q s bits * (self (bits v) * f bits)) = _
  rw [show (∑ bits, roundLaw (schedule plan) q s bits * (self (bits v) * f bits)) =
    (∑ bits, roundLaw (schedule plan) q s bits * self (bits v)) *
      (∑ bits, roundLaw (schedule plan) q s bits * f bits) from
    law_expect_mul_of_disjoint _ _ _ _ _ hDisjoint hSelf hProduct]
  rw [show (∑ bits, roundLaw (schedule plan) q s bits * f bits) = _ from
    round_expect_prod_shortLineHits plan q s v g]

end NibbleDirectionIndependence
