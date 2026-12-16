import DoobRoundFreedman
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-! The finite McShane extension and the stopping probability for a decreasing good event. -/

open scoped BigOperators

namespace TypicalLipschitzExtension

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The support of a Boolean assignment, viewed as a finite set of selected bits. -/
def support (x : ι → Bool) : Finset ι := Finset.univ.filter fun i => x i = true

private def bits (s : Finset ι) (i : ι) : Bool := decide (i ∈ s)

private theorem support_bits (s : Finset ι) : support (bits s) = s := by
  ext i
  simp [support, bits]

private theorem bits_support (x : ι → Bool) : bits (support x) = x := by
  funext i
  cases h : x i <;> simp [bits, support, h]

omit [Fintype ι] in
private theorem update_bits_true (s : Finset ι) (i : ι) :
    Function.update (bits s) i true = bits (insert i s) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [bits]
  · simp [bits, h]

omit [Fintype ι] in
private theorem update_bits_false {s : Finset ι} {i : ι} (hi : i ∉ s) :
    Function.update (bits s) i false = bits s := by
  funext j
  by_cases h : j = i
  · subst j
    simp [bits, hi]
  · simp [Function.update_of_ne h]

private theorem hammingDist_support (x y : ι → Bool) : hammingDist x y =
    (support x \ support y).card + (support y \ support x).card := by
  have h : (Finset.univ.filter fun i => x i ≠ y i) =
      (support x \ support y) ∪ (support y \ support x) := by
    ext i
    cases hx : x i <;> cases hy : y i <;> simp [support, hx, hy]
  rw [hammingDist, h, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1

omit [Fintype ι] in
private theorem subset_path_bound (f : Finset ι → ℝ) (good : Finset ι → Prop) (M : ℝ)
    (hdown : ∀ {s t}, s ⊆ t → good t → good s)
    (hflip : ∀ {s i}, i ∉ s → good (insert i s) → |f (insert i s) - f s| ≤ M)
    {s t : Finset ι} (hst : s ⊆ t) (ht : good t) :
    |f t - f s| ≤ M * ((t \ s).card : ℝ) := by
  have hpath : ∀ u : Finset ι, Disjoint u s → good (u ∪ s) →
      |f (u ∪ s) - f s| ≤ M * (u.card : ℝ) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | insert i u hi ih =>
      intro hdisjoint hgood
      have his : i ∉ s := fun hs =>
        Finset.disjoint_left.mp hdisjoint (Finset.mem_insert_self i u) hs
      have hin : i ∉ u ∪ s := by simp [hi, his]
      have hdisjoint' := Finset.disjoint_of_subset_left (Finset.subset_insert i u) hdisjoint
      rw [Finset.insert_union] at hgood ⊢
      have hgood' : good (u ∪ s) := hdown (Finset.subset_insert _ _) hgood
      calc
        _ ≤ |f (insert i (u ∪ s)) - f (u ∪ s)| + |f (u ∪ s) - f s| := abs_sub_le _ _ _
        _ ≤ M + M * (u.card : ℝ) := add_le_add (hflip hin hgood) (ih hdisjoint' hgood')
        _ = _ := by rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]; ring
  have hu : t \ s ∪ s = t := Finset.sdiff_union_of_subset hst
  simpa only [hu] using hpath (t \ s) Finset.sdiff_disjoint (hu.symm ▸ ht)

/-- Deleting to the common support and then adding reaches the second good
assignment in exactly its Hamming distance, staying within the good event. -/
theorem lipschitz_on_good (f : (ι → Bool) → ℝ) (good : (ι → Bool) → Prop) (M : ℝ)
    (hdown : ∀ {x y}, support x ⊆ support y → good y → good x)
    (hflip : ∀ x, good x → ∀ i,
      |f (Function.update x i true) - f (Function.update x i false)| ≤ M)
    {x y : ι → Bool} (hx : good x) (hy : good y) :
    |f x - f y| ≤ M * (hammingDist x y : ℝ) := by
  let g s := f (bits s)
  let G s := good (bits s)
  have hGdown {s t : Finset ι} (hst : s ⊆ t) : G t → G s :=
    hdown (by simpa only [support_bits] using hst)
  have hGflip {s : Finset ι} {i : ι} (hi : i ∉ s) (ht : G (insert i s)) :
      |g (insert i s) - g s| ≤ M := by
    have h := hflip (bits s) (hGdown (Finset.subset_insert _ _) ht) i
    simpa only [g, update_bits_true, update_bits_false hi] using h
  have hp {s t : Finset ι} (hst : s ⊆ t) (ht : G t) :=
    subset_path_bound g G M (@hGdown) (@hGflip) hst ht
  let z := support x ∩ support y
  have hzx : z ⊆ support x := Finset.inter_subset_left
  have hzy : z ⊆ support y := Finset.inter_subset_right
  have hdiffx : support x \ z = support x \ support y := by
    ext i
    by_cases hi : i ∈ support x <;> simp [z, hi]
  have hdiffy : support y \ z = support y \ support x := by
    ext i
    by_cases hi : i ∈ support y <;> simp [z, hi]
  have hpathx := hp hzx (show G (support x) by simpa [G, bits_support] using hx)
  have hpathy := hp hzy (show G (support y) by simpa [G, bits_support] using hy)
  simp only [g, bits_support, hdiffx] at hpathx
  simp only [g, bits_support, hdiffy] at hpathy
  calc
    _ ≤ |f x - f (bits z)| + |f (bits z) - f y| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [abs_sub_comm (f (bits z)) (f y), hammingDist_support, Nat.cast_add, mul_add]
      exact add_le_add hpathx hpathy

variable (f : (ι → Bool) → ℝ) (good : (ι → Bool) → Prop) [DecidablePred good]

private theorem candidates_nonempty (hnonempty : ∃ x, good x) :
    (Finset.univ.filter good).Nonempty := by
  simpa [Finset.Nonempty] using hnonempty

/-- Finite minimum over all good assignments of the value plus the jump
bound times Hamming distance. -/
noncomputable def extension (hnonempty : ∃ x, good x) (M : ℝ) (x : ι → Bool) : ℝ :=
  (Finset.univ.filter good).inf' (candidates_nonempty good hnonempty)
    (fun y => f y + M * (hammingDist x y : ℝ))

private theorem extension_le_term (hnonempty : ∃ x, good x) (M : ℝ) (x : ι → Bool)
    {y : ι → Bool} (hy : good y) :
    extension f good hnonempty M x ≤ f y + M * (hammingDist x y : ℝ) :=
  Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)

/-- Any good-set Hamming Lipschitz bound makes the minimum agree with the
original function at every good assignment. -/
theorem extension_eq_on_good (hnonempty : ∃ x, good x) (M : ℝ)
    (hgoodLip : ∀ {x y}, good x → good y → |f x - f y| ≤ M * (hammingDist x y : ℝ))
    {x : ι → Bool} (hx : good x) : extension f good hnonempty M x = f x := by
  apply le_antisymm
  · simpa using extension_le_term f good hnonempty M x hx
  · unfold extension
    apply Finset.le_inf'
    intro y hy
    have h := (le_abs_self (f x - f y)).trans (hgoodLip hx (Finset.mem_filter.mp hy).2)
    linarith

/-- The finite minimum is globally Lipschitz with the original jump bound. -/
theorem extension_lipschitz (hnonempty : ∃ x, good x) {M : ℝ} (hM : 0 ≤ M)
    (x y : ι → Bool) :
    |extension f good hnonempty M x - extension f good hnonempty M y| ≤
      M * (hammingDist x y : ℝ) := by
  have hside (a b : ι → Bool) :
      extension f good hnonempty M a - extension f good hnonempty M b ≤
        M * (hammingDist a b : ℝ) := by
    obtain ⟨z, hz, heq⟩ := Finset.exists_mem_eq_inf' (candidates_nonempty good hnonempty)
      (fun z => f z + M * (hammingDist b z : ℝ))
    change extension f good hnonempty M b = _ at heq
    have hz' := extension_le_term f good hnonempty M a (Finset.mem_filter.mp hz).2
    have htriangle : (hammingDist a z : ℝ) ≤
        (hammingDist a b : ℝ) + (hammingDist b z : ℝ) := by
      exact_mod_cast hammingDist_triangle a b z
    have hm := mul_le_mul_of_nonneg_left htriangle hM
    linarith
  have hreversed := hside y x
  rw [hammingDist_comm y x] at hreversed
  exact abs_le.mpr ⟨by linarith, hside x y⟩

theorem extension_flip_bound (hnonempty : ∃ x, good x) {M : ℝ} (hM : 0 ≤ M)
    (x : ι → Bool) (i : ι) :
    |extension f good hnonempty M (Function.update x i true) -
      extension f good hnonempty M (Function.update x i false)| ≤ M := by
  have hdist : hammingDist (Function.update x i true) (Function.update x i false) = 1 := by
    unfold hammingDist
    rw [show (Finset.univ.filter fun j => Function.update x i true j ≠
        Function.update x i false j) = {i} by
      ext j
      by_cases h : j = i
      · subst j
        simp
      · simp [h]]
    simp
  simpa [hdist] using extension_lipschitz f good hnonempty hM
    (Function.update x i true) (Function.update x i false)

/-- The pointwise difference is at most the two bounded original values
plus the extension's maximal travel cost across the Boolean cube. -/
theorem extension_error (hnonempty : ∃ x, good x) {M F : ℝ} (hM : 0 ≤ M)
    (hgoodLip : ∀ {x y}, good x → good y → |f x - f y| ≤ M * (hammingDist x y : ℝ))
    (hbounded : ∀ x, |f x| ≤ F) (x : ι → Bool) :
    |extension f good hnonempty M x - f x| ≤ 2 * F + (Fintype.card ι : ℝ) * M := by
  let y := Classical.choose hnonempty
  have hy : good y := Classical.choose_spec hnonempty
  have hLip := extension_lipschitz f good hnonempty hM x y
  have hdist : (hammingDist x y : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (hammingDist_le_card_fintype (x := x) (y := y))
  rw [extension_eq_on_good f good hnonempty M hgoodLip hy] at hLip
  calc
    _ ≤ |extension f good hnonempty M x - f y| + |f y - f x| := abs_sub_le _ _ _
    _ ≤ M * (hammingDist x y : ℝ) + (|f y| + |f x|) := by
      apply add_le_add hLip
      simpa [sub_eq_add_neg] using abs_add_le (f y) (-f x)
    _ ≤ _ := by
      have htravel := mul_le_mul_of_nonneg_left hdist hM
      linarith [hbounded x, hbounded y]

/-- The extension changes the mean by at most the exceptional mass times
the pointwise error. The mass may be taken outside a smaller good event. -/
theorem extension_mean_error (hnonempty : ∃ x, good x) {M F : ℝ} (hM : 0 ≤ M)
    (hgoodLip : ∀ {x y}, good x → good y → |f x - f y| ≤ M * (hammingDist x y : ℝ))
    (hbounded : ∀ x, |f x| ≤ F) (tight : (ι → Bool) → Prop) [DecidablePred tight]
    (hsub : ∀ x, tight x → good x) (mass : (ι → Bool) → ℝ) (hprob : ∀ x, 0 ≤ mass x) :
    |(∑ x, mass x * extension f good hnonempty M x) - ∑ x, mass x * f x| ≤
      (∑ x ∈ Finset.univ.filter (fun x => ¬ tight x), mass x) *
        (2 * F + (Fintype.card ι : ℝ) * M) := by
  let cost := 2 * F + (Fintype.card ι : ℝ) * M
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ x, |mass x * (extension f good hnonempty M x - f x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, mass x * (if ¬ tight x then cost else 0) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, abs_of_nonneg (hprob x)]
      apply mul_le_mul_of_nonneg_left _ (hprob x)
      by_cases ht : tight x
      · simp [ht, extension_eq_on_good f good hnonempty M hgoodLip (hsub x ht)]
      · simpa only [ht, not_false_eq_true, ite_true, cost] using
          extension_error f good hnonempty hM hgoodLip hbounded x
    _ = _ := by rw [Finset.sum_mul, Finset.sum_filter]; congr 1; ext x; split_ifs <;> simp [cost]

section StopProbability

open PrefixBernoulli BernoulliDoobExposure DoobRoundFreedman
open scoped Classical

private theorem kernel_eq_zero_of_not_agrees (p : ι → ℝ) (s : Finset ι) (a x : ι → Bool)
    (hx : ¬ agrees s a x) : kernel p s a x = 0 := by
  unfold agrees at hx
  push Not at hx
  obtain ⟨i, hi, hxi⟩ := hx
  unfold kernel
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [coordinate, hi, hxi]

private theorem expectation_congr_on_agrees (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    {f g : (ι → Bool) → ℝ} (h : ∀ x, agrees s a x → f x = g x) :
    expectation p s a f = expectation p s a g := by
  unfold expectation
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : agrees s a x
  · rw [h x hx]
  · simp [kernel_eq_zero_of_not_agrees p s a x hx]

private theorem mean_of_fresh_bit (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    {i : ι} (hi : i ∉ s) (g : Bool → ℝ) :
    FiniteFreedman.mean (kernel p s a) (fun x => g (x i)) =
      p i * g true + (1 - p i) * g false := by
  have hpoint (b : Bool) : g b = g false + bit b * (g true - g false) := by
    cases b <;> simp [bit]
  have hbit : (∑ x : ι → Bool, kernel p s a x * bit (x i)) = p i := by
    simpa [PrefixBernoulli.mean, hi] using kernel_single p s a i
  unfold FiniteFreedman.mean
  calc
    _ = ∑ x : ι → Bool, (kernel p s a x * g false +
        kernel p s a x * bit (x i) * (g true - g false)) := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp only
      rw [hpoint (x i), mul_add, mul_assoc]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, kernel_sum, hbit]
      ring

/-- The conditional mass of the bad event is a martingale under fresh-bit
exposure. The identity also holds at zero-mass prefixes with the prefix kernel. -/
theorem badProbability_step (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] {i : ι} (hi : i ∉ s) :
    FiniteFreedman.mean (kernel p s a)
      (fun x => badProbability p (insert i s) (Function.update a i (x i)) tight) =
      badProbability p s a tight := by
  rw [mean_of_fresh_bit p s a hi (fun b =>
    badProbability p (insert i s) (Function.update a i b) tight)]
  exact (expectation_split p s a hi (fun x => if tight x then 0 else 1)).symm

/-- If the zero completion of a prefix fails a decreasing test, the
conditional probability of failure is one. -/
theorem badProbability_eq_one_of_bad_zeroFill (p : ι → ℝ) (s : Finset ι) (a : ι → Bool)
    (tight : (ι → Bool) → Prop) [DecidablePred tight]
    (hdown : ∀ {x y}, support x ⊆ support y → tight y → tight x)
    (hbad : ¬ tight (zeroFill s a)) : badProbability p s a tight = 1 := by
  unfold badProbability expectation
  calc
    _ = ∑ x : ι → Bool, kernel p s a x := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : agrees s a x
      · have hsupport : support (zeroFill s a) ⊆ support x := by
          intro i hi
          have hval : zeroFill s a i = true := (Finset.mem_filter.mp hi).2
          by_cases his : i ∈ s
          · rw [zeroFill, ite_eq_left his] at hval
            simp [support, hx i his, hval]
          · simp [zeroFill, his] at hval
        have hbadx : ¬ tight x := fun hgood => hbad (hdown hsupport hgood)
        simp [hbadx]
      · simp [kernel_eq_zero_of_not_agrees p s a x hx]
    _ = 1 := kernel_sum p s a

private theorem badProbability_empty (p : ι → ℝ) (a : ι → Bool)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] :
    badProbability p ∅ a tight = ∑ x ∈ Finset.univ.filter (fun x => ¬ tight x), law p x := by
  rw [badProbability, expectation_empty, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : tight x <;> simp [hx]

/-- Run the exposure on a single completed Boolean assignment and check for
a time at which the event is true. -/
def sampleHits {State : Type*} (next : ℕ → ι) (step : ℕ → State → Bool → State)
    (hit : ℕ → State → Prop) (sample : ι → Bool) : ℕ → ℕ → State → Prop
  | 0, t, s => hit t s
  | n + 1, t, s => hit t s ∨ sampleHits next step hit sample n (t + 1) (step t s (sample (next t)))

/-- Terminal state after following a completed sample for the specified
number of exposures from a given time. -/
def runSample {State : Type*} (next : ℕ → ι) (step : ℕ → State → Bool → State)
    (sample : ι → Bool) : ℕ → ℕ → State → State
  | 0, _, s => s
  | n + 1, t, s => runSample next step sample n (t + 1) (step t s (sample (next t)))

omit [Fintype ι] [DecidableEq ι] in
theorem runSample_succ_last {State : Type*} (next : ℕ → ι) (step : ℕ → State → Bool → State)
    (sample : ι → Bool) (n t : ℕ) (s : State) :
    runSample next step sample (n + 1) t s =
      step (t + n) (runSample next step sample n t s) (sample (next (t + n))) := by
  induction n generalizing t s with
  | zero => simp [runSample]
  | succ n ih =>
    change runSample next step sample (n + 1) (t + 1) (step t s (sample (next t))) =
      step (t + (n + 1)) (runSample next step sample n (t + 1) (step t s (sample (next t))))
        (sample (next (t + (n + 1))))
    rw [ih]
    rw [show t + 1 + n = t + (n + 1) by omega]

omit [Fintype ι] [DecidableEq ι] in
theorem sampleHits_of_hit_at {State : Type*} (next : ℕ → ι) (step : ℕ → State → Bool → State)
    (hit : ℕ → State → Prop) (sample : ι → Bool) {k n t : ℕ} (s : State) (hk : k ≤ n)
    (hhit : hit (t + k) (runSample next step sample k t s)) : sampleHits next step hit sample n t s := by
  induction k generalizing n t s with
  | zero => cases n <;> simp_all [runSample, sampleHits]
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sampleHits]
    right
    apply ih _ (by omega)
    simpa only [show t + 1 + k = t + (k + 1) by omega, runSample] using hhit

omit [Fintype ι] in
theorem runSample_agrees {State : Type*} (revealed : ℕ → Finset ι) (next : ℕ → ι)
    (values : State → ι → Bool) (step : ℕ → State → Bool → State) (N : ℕ)
    (hempty : revealed 0 = ∅)
    (hreveal : ∀ t < N, revealed (t + 1) = insert (next t) (revealed t))
    (hvalues : ∀ t < N, ∀ s b, values (step t s b) = Function.update (values s) (next t) b)
    (sample : ι → Bool) (s : State) {k : ℕ} (hk : k ≤ N) :
    agrees (revealed k) (values (runSample next step sample k 0 s)) sample := by
  induction k with
  | zero => simp [agrees, hempty]
  | succ k ih =>
    have ht : k < N := by omega
    rw [runSample_succ_last, Nat.zero_add, hvalues k ht, hreveal k ht]
    intro j hj
    by_cases hjk : j = next k
    · subst j
      simp
    · rw [Function.update_of_ne hjk]
      exact ih (by omega) j ((Finset.mem_insert.mp hj).resolve_left hjk)

/-- The recursive branch probability is exactly the probability of the same
event on a single conditional product sample. Other state fields may carry
any deterministic quantities computed as bits are exposed. -/
theorem hittingProbability_eq_expectation {State : Type*}
    (p : ι → ℝ) (revealed : ℕ → Finset ι) (next : ℕ → ι) (values : State → ι → Bool)
    (step : ℕ → State → Bool → State) (hit : ℕ → State → Prop) (N : ℕ)
    (hfresh : ∀ t < N, next t ∉ revealed t)
    (hreveal : ∀ t < N, revealed (t + 1) = insert (next t) (revealed t))
    (hvalues : ∀ t < N, ∀ s b, values (step t s b) = Function.update (values s) (next t) b)
    (n t : ℕ) (s : State) (horizon : t + n ≤ N) :
    FiniteFreedman.hittingProbability (fun k x => kernel p (revealed k) (values x))
      (fun k x a => step k x (a (next k))) hit n t s =
      expectation p (revealed t) (values s)
        (fun a => if sampleHits next step hit a n t s then 1 else 0) := by
  classical
  induction n generalizing t s with
  | zero =>
    rw [FiniteFreedman.hittingProbability_zero]
    by_cases hh : hit t s <;> simp [sampleHits, hh, expectation, kernel_sum]
  | succ n ih =>
    rw [FiniteFreedman.hittingProbability_succ]
    by_cases hh : hit t s
    · simp [sampleHits, hh, expectation, kernel_sum]
    have ht : t < N := by omega
    let g (a : ι → Bool) : ℝ :=
      if sampleHits next step hit a n (t + 1) (step t s (a (next t))) then 1 else 0
    simp only [hh, ite_false, sampleHits, false_or]
    change _ = expectation p (revealed t) (values s) g
    rw [mean_of_fresh_bit p (revealed t) (values s) (hfresh t ht) (fun b =>
          FiniteFreedman.hittingProbability (fun k x => kernel p (revealed k) (values x))
            (fun k x a => step k x (a (next k))) hit n (t + 1) (step t s b)),
      expectation_split p (revealed t) (values s) (hfresh t ht)]
    have hchild (b : Bool) :
        FiniteFreedman.hittingProbability (fun k x => kernel p (revealed k) (values x))
          (fun k x a => step k x (a (next k))) hit n (t + 1) (step t s b) =
          onBit p (revealed t) (values s) (next t) b g := by
      rw [ih (t + 1) (step t s b) (by omega), hreveal t ht, hvalues t ht]
      unfold onBit
      apply expectation_congr_on_agrees
      intro a ha
      have hb := ha (next t) (Finset.mem_insert_self _ _)
      simp only [Function.update_self] at hb
      simp only [g, hb]
    rw [hchild true, hchild false]

/-- For the two predictable stopping tests in Lemma 4.0, the chance of
stopping before all `N` coordinates are exposed is at most
`(1 / cutoff + 1) * γ`, where `γ` is the bad mass at time zero. -/
theorem stopProbability_le (p : ι → ℝ) (revealed : ℕ → Finset ι) (next : ℕ → ι)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] {cutoff : ℝ} (hcutoff : 0 < cutoff)
    (N : ℕ) (a : ι → Bool) (hempty : revealed 0 = ∅)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hfresh : ∀ t < N, next t ∉ revealed t)
    (hreveal : ∀ t < N, revealed (t + 1) = insert (next t) (revealed t))
    (hdown : ∀ {x y}, support x ⊆ support y → tight y → tight x) :
    FiniteFreedman.hittingProbability (fun t x => kernel p (revealed t) x)
      (fun t x b => Function.update x (next t) (b (next t)))
      (fun t x => t < N ∧ trigger p (revealed t) x tight cutoff) N 0 a ≤
        (1 / cutoff + 1) * (∑ x ∈ Finset.univ.filter (fun x => ¬ tight x), law p x) := by
  let weight (t : ℕ) (x : ι → Bool) := kernel p (revealed t) x
  let advance (t : ℕ) (x sample : ι → Bool) := Function.update x (next t) (sample (next t))
  let Y (t : ℕ) (x : ι → Bool) := badProbability p (revealed t) x tight
  let badPrefix (t : ℕ) (x : ι → Bool) := t < N ∧ ¬ tight (zeroFill (revealed t) x)
  let largeConditional (t : ℕ) (x : ι → Bool) := t < N ∧ cutoff < Y t x
  have hnonneg : ∀ t < N, ∀ x b, 0 ≤ weight t x b := fun t _ x b =>
    kernel_nonneg p (revealed t) x b h0 h1
  have hYnonneg t x : 0 ≤ Y t x := by
    unfold Y badProbability expectation
    apply Finset.sum_nonneg
    intro b _
    exact mul_nonneg (kernel_nonneg p (revealed t) x b h0 h1) (by
      dsimp only
      split_ifs <;> norm_num)
  have hstep t (ht : t < N) x :
      FiniteFreedman.mean (weight t x) (fun b => Y (t + 1) (advance t x b)) ≤ Y t x := by
    dsimp only [weight, Y, advance]
    rw [hreveal t ht, badProbability_step p (revealed t) x tight (hfresh t ht)]
  have hprefix := FiniteFreedman.hittingProbability_mul_le weight advance badPrefix Y 1 N
    hnonneg hYnonneg (fun t x hx =>
      (badProbability_eq_one_of_bad_zeroFill p (revealed t) x tight (@hdown) hx.2).ge)
    hstep N 0 a (by simp)
  rw [mul_one] at hprefix
  have hlarge := FiniteFreedman.hittingProbability_mul_le weight advance largeConditional Y cutoff N
    hnonneg hYnonneg (fun _ _ hx => hx.2.le) hstep N 0 a (by simp)
  have hlarge' := (le_div_iff₀ hcutoff).mpr hlarge
  have hhit : (fun t x => t < N ∧ trigger p (revealed t) x tight cutoff) =
      fun t x => badPrefix t x ∨ largeConditional t x := by
    funext t x
    apply propext
    exact and_or_left
  rw [hhit]
  change FiniteFreedman.hittingProbability weight advance
    (fun t x => badPrefix t x ∨ largeConditional t x) N 0 a ≤ _
  apply (FiniteFreedman.hittingProbability_or_le weight advance badPrefix largeConditional N
    hnonneg N 0 a (by simp)).trans
  calc
    _ ≤ Y 0 a + Y 0 a / cutoff := add_le_add hprefix hlarge'
    _ = _ := by
      dsimp only [Y]
      rw [hempty, badProbability_empty]
      ring

private theorem law_nonneg (p : ι → ℝ) (x : ι → Bool)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) : 0 ≤ law p x := by
  simpa [kernel, coordinate, law] using kernel_nonneg p ∅ x x h0 h1

private theorem mass_le_expectation_indicator (p : ι → ℝ) (a : ι → Bool)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    {P Q : (ι → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x → Q x) :
    (∑ x ∈ Finset.univ.filter P, law p x) ≤ expectation p ∅ a (fun x => if Q x then 1 else 0) := by
  rw [expectation_empty, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : P x
  · simp [hx, h x hx]
  · by_cases hq : Q x <;> simp [hx, hq, law_nonneg p x h0 h1]

private theorem trigger_congr (p : ι → ℝ) (s : Finset ι) {a x : ι → Bool}
    (tight : (ι → Bool) → Prop) [DecidablePred tight] (cutoff : ℝ) (h : agrees s a x) :
    trigger p s a tight cutoff ↔ trigger p s x tight cutoff := by
  have hfill : zeroFill s a = zeroFill s x := by
    funext i
    by_cases hi : i ∈ s <;> simp [zeroFill, hi, h i]
  unfold trigger badProbability
  rw [hfill, expectation_congr p _ (fun i hi => (h i hi).symm)]

/-- The stopping bound expressed in the original, once-sampled product law. -/
theorem product_stop_mass_le (p : ι → ℝ) (revealed : ℕ → Finset ι) (next : ℕ → ι)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] {cutoff : ℝ} (hcutoff : 0 < cutoff)
    (N : ℕ) (a : ι → Bool) (hempty : revealed 0 = ∅)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hfresh : ∀ t < N, next t ∉ revealed t)
    (hreveal : ∀ t < N, revealed (t + 1) = insert (next t) (revealed t))
    (hdown : ∀ {x y}, support x ⊆ support y → tight y → tight x) :
    (∑ x ∈ Finset.univ.filter (fun x => ∃ t < N, trigger p (revealed t) x tight cutoff), law p x) ≤
      (1 / cutoff + 1) * (∑ x ∈ Finset.univ.filter (fun x => ¬ tight x), law p x) := by
  let step (t : ℕ) (x : ι → Bool) (b : Bool) := Function.update x (next t) b
  let hit (t : ℕ) (x : ι → Bool) := t < N ∧ trigger p (revealed t) x tight cutoff
  apply le_trans _ (stopProbability_le p revealed next tight hcutoff N a hempty h0 h1 hfresh hreveal (@hdown))
  change _ ≤ FiniteFreedman.hittingProbability (fun t x => kernel p (revealed t) x)
    (fun t x b => step t x (b (next t))) hit N 0 a
  have heq := hittingProbability_eq_expectation p revealed next id step hit N hfresh hreveal
    (fun _ _ _ _ => rfl) N 0 a (by simp)
  simp only [id_eq] at heq
  rw [heq, hempty]
  apply mass_le_expectation_indicator p a h0 h1
  intro x hx
  obtain ⟨t, ht, htrig⟩ := hx
  have hagree := runSample_agrees revealed next id step N hempty hreveal
    (fun _ _ _ _ => rfl) x a ht.le
  apply sampleHits_of_hit_at next step hit x a ht.le
  simp only [hit, Nat.zero_add]
  exact ⟨ht, (trigger_congr p (revealed t) tight cutoff hagree).mpr htrig⟩

/-- The stopped Doob exposure stepped by the fresh bit alone. -/
noncomputable def stoppedStep (p : ι → ℝ) (revealed : ℕ → Finset ι) (next : ℕ → ι)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] (cutoff : ℝ) (score : (ι → Bool) → ℝ)
    (t : ℕ) (s : State ι) (b : Bool) : State ι :=
  advance p revealed next (activeBefore p revealed tight cutoff) score t s (fun _ => b)

/-- With no trigger, the stopped increments telescope to the actual Doob
deviation for the completed product sample. -/
theorem stopped_total_eq_doob (p : ι → ℝ) (revealed : ℕ → Finset ι) (next : ℕ → ι)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] (cutoff : ℝ) (score : (ι → Bool) → ℝ)
    (N : ℕ) (sample : ι → Bool) (hmono : Monotone revealed) (hempty : revealed 0 = ∅)
    (hfresh : ∀ t < N, next t ∉ revealed t)
    (hreveal : ∀ t < N, revealed (t + 1) = insert (next t) (revealed t))
    (hnostop : ∀ t < N, ¬ trigger p (revealed t) sample tight cutoff)
    {k : ℕ} (hk : k ≤ N) :
    (runSample next (stoppedStep p revealed next tight cutoff score) sample k 0 initial).total =
      expectation p (revealed k) sample score - expectation p (revealed 0) sample score := by
  let step := stoppedStep p revealed next tight cutoff score
  induction k with
  | zero => simp [runSample, initial]
  | succ k ih =>
    have ht : k < N := by omega
    let s := runSample next step sample k 0 initial
    have hagree : agrees (revealed k) s.values sample :=
      runSample_agrees revealed next State.values step N hempty hreveal (fun _ _ _ _ => rfl)
        sample initial ht.le
    have hactiveSample : activeBefore p revealed tight cutoff k sample = true := by
      simp only [activeBefore, decide_eq_true_eq]
      intro j hj
      exact hnostop j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_lt ht)
    have hactive : activeBefore p revealed tight cutoff k s.values = true :=
      (activeBefore_predictable p revealed tight cutoff hmono k
        (fun j hj => (hagree j hj).symm)).trans hactiveSample
    have hgap : gap p (revealed k) s.values (next k) score =
        gap p (revealed k) sample (next k) score := by
      rw [gap_eq_expected_difference p (revealed k) s.values (hfresh k ht),
        gap_eq_expected_difference p (revealed k) sample (hfresh k ht)]
      exact expectation_congr p _ (fun j hj => (hagree j hj).symm) _
    change (runSample next step sample (k + 1) 0 initial).total = _
    rw [runSample_succ_last, Nat.zero_add, hreveal k ht]
    change (step k s (sample (next k))).total = _
    have hjump := centered_jump p (revealed k) sample (hfresh k ht) score
    calc
      _ = s.total + (bit (sample (next k)) - p (next k)) *
            gap p (revealed k) sample (next k) score := by
        simp [step, stoppedStep, advance, BernoulliVariance.increment, hactive, hgap]
      _ = _ := by
        have hprev : s.total = expectation p (revealed k) sample score -
            expectation p (revealed 0) sample score := ih ht.le
        linarith only [hprev, hjump]

/-- The product-law mass of a large terminal deviation on good samples with
no trigger, using a verified deterministic bound for their path variation. -/
theorem product_good_deviation_mass_le (p : ι → ℝ) (revealed : ℕ → Finset ι) (next : ℕ → ι)
    (tight : (ι → Bool) → Prop) [DecidablePred tight] (cutoff : ℝ) (score : (ι → Bool) → ℝ)
    (N : ℕ) {M boundary V : ℝ} (hM : 0 < M) (hboundary : 0 < boundary) (hV : 0 < V)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (hmono : Monotone revealed)
    (hempty : revealed 0 = ∅) (hfull : revealed N = Finset.univ)
    (hfresh : ∀ t < N, next t ∉ revealed t)
    (hreveal : ∀ t < N, revealed (t + 1) = insert (next t) (revealed t))
    (hflip : ∀ i x, |score (Function.update x i true) - score (Function.update x i false)| ≤ M)
    (good : (ι → Bool) → Prop)
    (hvariance : ∀ x, good x → (∀ t < N, ¬ trigger p (revealed t) x tight cutoff) →
      (runSample next (stoppedStep p revealed next tight cutoff score) x N 0 initial).variation ≤ V) :
    (∑ x ∈ Finset.univ.filter (fun x => good x ∧
      (∀ t < N, ¬ trigger p (revealed t) x tight cutoff) ∧
      boundary ≤ |score x - ∑ y, law p y * score y|), law p x) ≤
    2 * Real.exp (-(min (boundary ^ 2 / V) (boundary / M)) / 4) := by
  let step := stoppedStep p revealed next tight cutoff score
  let hit (_ : ℕ) (s : State ι) := boundary ≤ |s.total| ∧ s.variation ≤ V
  apply le_trans _ (two_sided_stopped_bound p revealed next tight cutoff score N
    hM hboundary hV h0 h1 hfresh hflip)
  change _ ≤ FiniteFreedman.hittingProbability (fun t s => kernel p (revealed t) s.values)
    (fun t s x => step t s (x (next t))) hit N 0 initial
  rw [hittingProbability_eq_expectation p revealed next State.values step hit N hfresh hreveal
    (fun _ _ _ _ => rfl) N 0 initial (by simp), hempty]
  apply mass_le_expectation_indicator p initial.values h0 h1
  intro x hx
  obtain ⟨hgood, hnostop, hdev⟩ := hx
  have htotal := stopped_total_eq_doob p revealed next tight cutoff score N x hmono hempty
    hfresh hreveal hnostop (Nat.le_refl N)
  rw [hempty, hfull, expectation_empty, expectation_full] at htotal
  apply sampleHits_of_hit_at next step hit x initial (Nat.le_refl N)
  exact ⟨htotal.symm ▸ hdev, hvariance x hgood hnostop⟩

private theorem mass_le_three {X : Type*} [Fintype X] (mass : X → ℝ)
    (h0 : ∀ x, 0 ≤ mass x) (P A B C : X → Prop)
    [DecidablePred P] [DecidablePred A] [DecidablePred B] [DecidablePred C]
    (h : ∀ x, P x → A x ∨ B x ∨ C x) :
    (∑ x ∈ Finset.univ.filter P, mass x) ≤
      (∑ x ∈ Finset.univ.filter A, mass x) + (∑ x ∈ Finset.univ.filter B, mass x) +
        (∑ x ∈ Finset.univ.filter C, mass x) := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have ha : 0 ≤ (if A x then mass x else 0) := by split_ifs <;> simp [h0 x]
  have hb : 0 ≤ (if B x then mass x else 0) := by split_ifs <;> simp [h0 x]
  have hc : 0 ≤ (if C x then mass x else 0) := by split_ifs <;> simp [h0 x]
  by_cases hp : P x
  · rw [ite_eq_left hp]
    rcases h x hp with hA | hB | hC
    · rw [ite_eq_left hA]
      linarith only [hb, hc]
    · rw [ite_eq_left hB]
      linarith only [ha, hc]
    · rw [ite_eq_left hC]
      linarith only [ha, hb]
  · rw [ite_eq_right hp]
    exact add_nonneg (add_nonneg ha hb) hc

/-- An unconditional, original-mean deviation bound for one round. Charge
the bad event, the predictable stop, and the good no-stop deviation. The
deterministic path variance bound is an input. -/
theorem product_extension_deviation_mass_le (p : ι → ℝ) (revealed : ℕ → Finset ι)
    (next : ℕ → ι) (tight : (ι → Bool) → Prop) [DecidablePred tight] {cutoff : ℝ}
    (hcutoff : 0 < cutoff) (hnonempty : ∃ x, good x) (N : ℕ) {M F boundary V : ℝ}
    (hM : 0 < M) (hboundary : 0 < boundary) (hV : 0 < V)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (hmono : Monotone revealed)
    (hempty : revealed 0 = ∅) (hfull : revealed N = Finset.univ)
    (hfresh : ∀ t < N, next t ∉ revealed t)
    (hreveal : ∀ t < N, revealed (t + 1) = insert (next t) (revealed t))
    (hdown : ∀ {x y}, support x ⊆ support y → good y → good x)
    (htightdown : ∀ {x y}, support x ⊆ support y → tight y → tight x)
    (hsub : ∀ x, tight x → good x) (hbounded : ∀ x, |f x| ≤ F)
    (hflip : ∀ x, good x → ∀ i,
      |f (Function.update x i true) - f (Function.update x i false)| ≤ M)
    (hvariance : ∀ x, good x → (∀ t < N, ¬ trigger p (revealed t) x tight cutoff) →
      (runSample next (stoppedStep p revealed next tight cutoff (extension f good hnonempty M))
        x N 0 initial).variation ≤ V) :
    let γ := ∑ x ∈ Finset.univ.filter (fun x => ¬ tight x), law p x
    (∑ x ∈ Finset.univ.filter (fun x => boundary + γ * (2 * F + (Fintype.card ι : ℝ) * M) ≤
      |f x - ∑ y, law p y * f y|), law p x) ≤
      (1 / cutoff + 2) * γ + 2 * Real.exp (-(min (boundary ^ 2 / V) (boundary / M)) / 4) := by
  let γ := ∑ x ∈ Finset.univ.filter (fun x => ¬ tight x), law p x
  let score := extension f good hnonempty M
  let meanScore := ∑ y, law p y * score y
  let meanOriginal := ∑ y, law p y * f y
  let cost := 2 * F + (Fintype.card ι : ℝ) * M
  let bad x := ¬ tight x
  let stop x := ∃ t < N, trigger p (revealed t) x tight cutoff
  let crossing x := good x ∧ (∀ t < N, ¬ trigger p (revealed t) x tight cutoff) ∧
    boundary ≤ |score x - meanScore|
  have hgoodLip {x y} := lipschitz_on_good f good M (@hdown) hflip (x := x) (y := y)
  have hbias : |meanScore - meanOriginal| ≤ γ * cost :=
    extension_mean_error f good hnonempty hM.le (@hgoodLip) hbounded tight hsub (law p)
      (fun x => law_nonneg p x h0 h1)
  have hcover x (hx : boundary + γ * cost ≤ |f x - meanOriginal|) : bad x ∨ stop x ∨ crossing x := by
    by_cases ht : tight x
    swap
    · exact Or.inl ht
    by_cases hs : stop x
    · exact Or.inr (Or.inl hs)
    have hgood := hsub x ht
    have hnostop t (ht : t < N) := fun h => hs ⟨t, ht, h⟩
    refine Or.inr (Or.inr ⟨hgood, hnostop, ?_⟩)
    have heq : score x = f x := extension_eq_on_good f good hnonempty M (@hgoodLip) hgood
    have htriangle := abs_sub_le (f x) meanScore meanOriginal
    rw [← heq] at htriangle
    change boundary ≤ |score x - meanScore|
    rw [← heq] at hx
    linarith only [hx, htriangle, hbias]
  change (∑ x ∈ Finset.univ.filter (fun x => boundary + γ * cost ≤ |f x - meanOriginal|), law p x) ≤ _
  apply (mass_le_three (law p) (fun x => law_nonneg p x h0 h1) _ bad stop crossing hcover).trans
  have hstop := product_stop_mass_le p revealed next tight hcutoff N initial.values hempty
    h0 h1 hfresh hreveal (@htightdown)
  have htail := product_good_deviation_mass_le p revealed next tight cutoff score N
    hM hboundary hV h0 h1 hmono hempty hfull hfresh hreveal
    (fun i x => extension_flip_bound f good hnonempty hM.le x i) good hvariance
  change (∑ x ∈ Finset.univ.filter stop, law p x) ≤ (1 / cutoff + 1) * γ at hstop
  have htail' : (∑ x ∈ Finset.univ.filter crossing, law p x) ≤
      2 * Real.exp (-(min (boundary ^ 2 / V) (boundary / M)) / 4) := by
    convert htail using 1
    apply Finset.sum_congr
    · ext x
      simp [crossing, meanScore]
    · intro x _
      rfl
  change γ + (∑ x ∈ Finset.univ.filter stop, law p x) +
    (∑ x ∈ Finset.univ.filter crossing, law p x) ≤ _
  linarith only [hstop, htail']

end StopProbability

end TypicalLipschitzExtension
