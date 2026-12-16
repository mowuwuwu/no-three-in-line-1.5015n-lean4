import PrefixBernoulli
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring

/-! The single-coordinate Doob increment and influence estimate in Lemma 4.0.
All completion sums use the same product law as `PrefixBernoulli`. -/

open scoped BigOperators
open PrefixBernoulli

namespace BernoulliDoobExposure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def expectation (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x, kernel p s a x * f x

def onBit (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (i : ι) (b : Bool)
    (f : (ι → Bool) → ℝ) : ℝ :=
  expectation p (insert i s) (Function.update a i b) f

def gap (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (i : ι)
    (f : (ι → Bool) → ℝ) : ℝ :=
  onBit p s a i true f - onBit p s a i false f

theorem expectation_congr (p : ι → ℝ) (s : Finset ι)
    {a a' : ι → Bool} (ha : ∀ i ∈ s, a i = a' i) (f : (ι → Bool) → ℝ) :
    expectation p s a f = expectation p s a' f := by
  unfold expectation
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  unfold kernel
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp [coordinate, hi, ha i hi]
  · simp [coordinate, hi]

theorem expectation_empty (p : ι → ℝ) (a : ι → Bool) (f : (ι → Bool) → ℝ) :
    expectation p ∅ a f = ∑ x, law p x * f x := by
  simp [expectation, law, kernel, coordinate]

theorem expectation_full (p : ι → ℝ) (a : ι → Bool) (f : (ι → Bool) → ℝ) :
    expectation p Finset.univ a f = f a := by
  unfold expectation
  rw [Finset.sum_eq_single a]
  · simp [kernel, coordinate]
  · intro x _ hxa
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ a i := by
      by_contra! h
      exact hxa (funext h)
    have hz : kernel p Finset.univ a x = 0 := by
      unfold kernel
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [coordinate, hi]
    rw [hz, zero_mul]
  · simp

private def restWeight (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (i : ι)
    (x : ι → Bool) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, coordinate p s a j (x j)

private theorem kernel_fresh (p : ι → ℝ) (s : Finset ι) (a x : ι → Bool)
    {i : ι} (hi : i ∉ s) :
    kernel p s a x = weight (p i) (x i) * restWeight p s a i x := by
  unfold kernel restWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp [coordinate, hi]

private theorem kernel_reveal (p : ι → ℝ) (s : Finset ι) (a x : ι → Bool)
    (i : ι) (b : Bool) :
    kernel p (insert i s) (Function.update a i b) x =
      (if x i = b then 1 else 0) * restWeight p s a i x := by
  unfold kernel restWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [show coordinate p (insert i s) (Function.update a i b) i (x i) =
      (if x i = b then 1 else 0) by simp [coordinate]]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp [coordinate, hji, Function.update_of_ne]

private theorem kernel_split (p : ι → ℝ) (s : Finset ι) (a x : ι → Bool)
    {i : ι} (hi : i ∉ s) :
    kernel p s a x =
      p i * kernel p (insert i s) (Function.update a i true) x +
        (1 - p i) * kernel p (insert i s) (Function.update a i false) x := by
  rw [kernel_fresh p s a x hi, kernel_reveal, kernel_reveal]
  cases x i <;> simp [weight]

theorem expectation_split (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    {i : ι} (hi : i ∉ s) (f : (ι → Bool) → ℝ) :
    expectation p s a f =
      p i * onBit p s a i true f + (1 - p i) * onBit p s a i false f := by
  unfold onBit expectation
  simp_rw [kernel_split p s a _ hi, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The recorded revealed values determine the conditional mean after taking
the observed coordinate. The centered difference is the manuscript's jump. -/
theorem centered_jump (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    {i : ι} (hi : i ∉ s) (f : (ι → Bool) → ℝ) :
    expectation p (insert i s) a f - expectation p s a f =
      (bit (a i) - p i) * gap p s a i f := by
  have hchild : expectation p (insert i s) a f = onBit p s a i (a i) f := by
    unfold onBit
    apply expectation_congr p _ _ f
    intro j _
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  rw [hchild, expectation_split p s a hi f]
  cases a i <;> simp only [bit, Bool.false_eq_true, ite_false, ite_true, gap] <;> ring

theorem positive_atom_jump (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    {i : ι} (hi : i ∉ s) (f : (ι → Bool) → ℝ)
    (hparent : prefixMass p s a ≠ 0) (hchild : prefixMass p (insert i s) a ≠ 0) :
    ((∑ x : ι → Bool, (if agrees (insert i s) a x then law p x else 0) * f x) /
      prefixMass p (insert i s) a) -
      ((∑ x : ι → Bool, (if agrees s a x then law p x else 0) * f x) /
        prefixMass p s a) =
      (bit (a i) - p i) * gap p s a i f := by
  rw [conditional_expectation _ _ _ _ hchild, conditional_expectation _ _ _ _ hparent]
  exact centered_jump p s a hi f

omit [Fintype ι] in
private def complete (i : ι) (b : Bool) (y : {j // j ≠ i} → Bool) : ι → Bool :=
  (Equiv.funSplitAt i Bool).symm (b, y)

omit [Fintype ι] in
private theorem complete_here (i : ι) (b : Bool) (y : {j // j ≠ i} → Bool) :
    complete i b y i = b := by
  simp [complete, Equiv.funSplitAt, Equiv.piSplitAt]

omit [Fintype ι] in
private theorem complete_away (i : ι) (b : Bool) (y : {j // j ≠ i} → Bool)
    {j : ι} (hj : j ≠ i) : complete i b y j = y ⟨j, hj⟩ := by
  simp [complete, Equiv.funSplitAt, Equiv.piSplitAt, hj]

private theorem sum_completions (i : ι) (g : (ι → Bool) → ℝ) :
    ∑ x, g x = ∑ b : Bool, ∑ y : {j // j ≠ i} → Bool, g (complete i b y) := by
  calc
    _ = ∑ bys : Bool × ({j // j ≠ i} → Bool), g (complete i bys.1 bys.2) := by
      apply Fintype.sum_equiv (Equiv.funSplitAt i Bool)
      intro x
      change g x = g ((Equiv.funSplitAt i Bool).symm ((Equiv.funSplitAt i Bool) x))
      rw [Equiv.symm_apply_apply]
    _ = _ := Fintype.sum_prod_type _

private theorem weight_complete (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (i : ι)
    (b c : Bool) (y : {j // j ≠ i} → Bool) :
    restWeight p s a i (complete i b y) = restWeight p s a i (complete i c y) := by
  apply Finset.prod_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp [complete_away i _ y hji]

omit [Fintype ι] in
private theorem update_complete (i : ι) (b c : Bool) (y : {j // j ≠ i} → Bool) :
    Function.update (complete i c y) i b = complete i b y := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [complete_here]
  · simp [Function.update_of_ne hji, complete_away i _ y hji]

private theorem onBit_eq_completions (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (i : ι) (b : Bool) (f : (ι → Bool) → ℝ) :
    onBit p s a i b f =
      ∑ y : {j // j ≠ i} → Bool, restWeight p s a i (complete i b y) * f (complete i b y) := by
  unfold onBit expectation
  rw [sum_completions i]
  simp only [kernel_reveal, complete_here, Fintype.sum_bool]
  cases b <;> simp

/-- Forcing a bit in the score and averaging once over the original prefix
law gives the same value as evaluating the corresponding child prefix. -/
theorem onBit_eq_forced_expectation (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    {i : ι} (hi : i ∉ s) (b : Bool) (f : (ι → Bool) → ℝ) :
    onBit p s a i b f = expectation p s a (fun x => f (Function.update x i b)) := by
  rw [onBit_eq_completions]
  unfold expectation
  rw [sum_completions i]
  conv_rhs =>
    enter [2, c]
    simp only [kernel_fresh p s a _ hi, complete_here, update_complete,
      weight_complete p s a i c b, mul_assoc, ← Finset.mul_sum]
  simp [weight]
  ring

theorem gap_eq_expected_difference (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    {i : ι} (hi : i ∉ s) (f : (ι → Bool) → ℝ) :
    gap p s a i f =
      expectation p s a (fun x => f (Function.update x i true) - f (Function.update x i false)) := by
  unfold gap
  rw [onBit_eq_forced_expectation p s a hi true, onBit_eq_forced_expectation p s a hi false]
  simp [expectation, mul_sub, Finset.sum_sub_distrib]

private theorem expectation_mono (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) {f g : (ι → Bool) → ℝ}
    (hfg : ∀ x, f x ≤ g x) :
    expectation p s a f ≤ expectation p s a g :=
  Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hfg x) (kernel_nonneg p s a x h0 h1)

private theorem expectation_add (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (f g : (ι → Bool) → ℝ) :
    expectation p s a (fun x => f x + g x) =
      expectation p s a f + expectation p s a g := by
  simp [expectation, mul_add, Finset.sum_add_distrib]

private theorem expectation_const (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (c : ℝ) :
    expectation p s a (fun _ => c) = c := by
  rw [expectation, ← Finset.sum_mul, kernel_sum, one_mul]

private theorem abs_expectation_le (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (f : (ι → Bool) → ℝ) :
    |expectation p s a f| ≤ expectation p s a (fun x => |f x|) := by
  unfold expectation
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro x _
  rw [abs_mul, abs_of_nonneg (kernel_nonneg p s a x h0 h1)]

/-- Uniform one-bit control transfers to the predictable Doob coefficient. -/
theorem gap_le_of_flip_le (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) {i : ι} (hi : i ∉ s)
    (f : (ι → Bool) → ℝ) (M : ℝ)
    (hflip : ∀ x, |f (Function.update x i true) - f (Function.update x i false)| ≤ M) :
    |gap p s a i f| ≤ M := by
  rw [gap_eq_expected_difference p s a hi f, ← expectation_const p s a M]
  exact (abs_expectation_le p s a h0 h1 _).trans
    (expectation_mono p s a h0 h1 hflip)

/-- Predictable bound in Lemma 4.0(3). The nonuniform flip bound is used on
the tightened event, and the uniform jump bound pays for the rare complement. -/
theorem gap_le_with_bad_event (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) {i : ι} (hi : i ∉ s)
    (f cost : (ι → Bool) → ℝ) (good tight : (ι → Bool) → Prop)
    [DecidablePred good] [DecidablePred tight] (base M : ℝ)
    (hbase : 0 ≤ base) (hcost : ∀ x, 0 ≤ cost x) (hsub : ∀ x, tight x → good x)
    (hflip : ∀ x, |f (Function.update x i true) - f (Function.update x i false)| ≤ M)
    (htight : ∀ x, tight x →
      |f (Function.update x i true) - f (Function.update x i false)| ≤ base + cost x) :
    |gap p s a i f| ≤ base + expectation p s a (fun x => if good x then cost x else 0) +
      M * expectation p s a (fun x => if tight x then 0 else 1) := by
  rw [gap_eq_expected_difference p s a hi f]
  apply (abs_expectation_le p s a h0 h1 _).trans
  calc
    _ ≤ expectation p s a (fun x =>
        (base + (if good x then cost x else 0)) + (if tight x then 0 else M)) := by
      apply expectation_mono p s a h0 h1
      intro x
      by_cases ht : tight x
      · simpa [ht, hsub x ht] using htight x ht
      · have hc : 0 ≤ (if good x then cost x else 0) := by
          split_ifs <;> simp [hcost x]
        simp only [ht, ite_false]
        exact (hflip x).trans (by linarith)
    _ = _ := by
      rw [expectation_add, expectation_add, expectation_const]
      congr 1
      unfold expectation
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases ht : tight x <;> simp [ht, mul_comm]

/-- Sum the unstopped increments along a single exposure path. If the path
starts empty and reveals all coordinates, the sum is the final centered score. -/
theorem sum_centered_jumps (p : ι → ℝ) (a : ι → Bool) (f : (ι → Bool) → ℝ)
    (revealed : ℕ → Finset ι) (next : ℕ → ι) (N : ℕ)
    (h0 : revealed 0 = ∅) (hN : revealed N = Finset.univ)
    (hfresh : ∀ k < N, next k ∉ revealed k)
    (hstep : ∀ k < N, revealed (k + 1) = insert (next k) (revealed k)) :
    (∑ k ∈ Finset.range N, (bit (a (next k)) - p (next k)) *
      gap p (revealed k) a (next k) f) = f a - ∑ x, law p x * f x := by
  have telescope (n : ℕ) (hn : n ≤ N) :
      (∑ k ∈ Finset.range n, (bit (a (next k)) - p (next k)) *
        gap p (revealed k) a (next k) f) =
        expectation p (revealed n) a f - expectation p (revealed 0) a f := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : n < N := Nat.lt_of_succ_le hn
      rw [Finset.sum_range_succ, ih hlt.le,
        ← centered_jump p (revealed n) a (hfresh n hlt) f, ← hstep n hlt]
      ring
  rw [telescope N le_rfl, h0, hN, expectation_empty, expectation_full]

end BernoulliDoobExposure
