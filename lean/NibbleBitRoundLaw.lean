import NibbleBitExposure

open RawNibbleProcess RawNibbleLaw NibbleGammaSystem BernoulliDoobExposure PrefixBernoulli
open NibbleBitExposure
open scoped BigOperators Classical

namespace NibbleBitRoundLaw

private theorem expectation_reveal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (s : Finset ι) (a : ι → Bool) (i : ι) (hi : i ∉ s)
    (f : (ι → Bool) → ℝ) :
    expectation p s a (fun x => expectation p (insert i s) (Function.update a i (x i)) f) =
      expectation p s a f := by
  let g := fun b => onBit p s a i b f
  have he (x : ι → Bool) : g (x i) = g false + bit (x i) * (g true - g false) := by
    cases x i <;> simp [bit]
  have hb (c : ℝ) : expectation p s a (fun x => bit (x i) * c) = p i * c := by
    unfold expectation
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, kernel_single, mean, ite_eq_right hi]
  have hc : expectation p s a (fun _ => g false) = g false := by
    rw [expectation, ← Finset.sum_mul, kernel_sum, one_mul]
  have ha (u w : (ι → Bool) → ℝ) : expectation p s a (fun x => u x + w x) =
      expectation p s a u + expectation p s a w := by
    simp only [expectation, mul_add, Finset.sum_add_distrib]
  change expectation p s a (fun x => g (x i)) = _
  simp only [he, ha, hc, hb]
  rw [expectation_split p s a hi f]
  change g false + p i * (g true - g false) = p i * g true + (1 - p i) * g false
  ring

noncomputable def bitExpectation (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (f : ExposureState sc → ℝ) : ℕ → ℕ → ExposureState sc → ℝ
  | 0, _, st => f st
  | m + 1, t, st => ∑ x : sc.grid → Bool, bitLaw sc order t st x *
      bitExpectation sc order hk active score f m (t + 1) (bitAdvance sc order hk active score t st x)

theorem bitExpectation_add_steps (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (f : ExposureState sc → ℝ) (l m t : ℕ) (st : ExposureState sc) :
    bitExpectation sc order hk active score f (l + m) t st =
      bitExpectation sc order hk active score
        (bitExpectation sc order hk active score f m (t + l)) l t st := by
  induction l generalizing t st with
  | zero => simp [bitExpectation]
  | succ l ih =>
    simp only [Nat.succ_add, bitExpectation]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih]
    rw [show t + 1 + l = t + (l + 1) by omega]

def prefixSet {sc : Schedule} {k : ℕ} (order : Fin k ≃ sc.grid) (j : ℕ) : Finset sc.grid :=
  Finset.univ.filter fun i => (order.symm i).val < j

theorem prefix_full {sc : Schedule} {k : ℕ} (order : Fin k ≃ sc.grid) :
    prefixSet order k = Finset.univ := by
  ext i
  simp [prefixSet]

theorem prefix_succ {sc : Schedule} {k : ℕ} (order : Fin k ≃ sc.grid)
    {j : ℕ} (hj : j < k) : prefixSet order (j + 1) = insert (order ⟨j, hj⟩) (prefixSet order j) := by
  ext i
  have he : i = order ⟨j, hj⟩ ↔ (order.symm i).val = j := by
    constructor
    · intro h
      simp [h]
    · intro h
      exact (order.apply_symm_apply i).symm.trans (congrArg order (Fin.ext h))
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, he]
  omega

private theorem bitExpectation_to_round_end (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (f : State → ℝ) (q m j : ℕ) (st : ExposureState sc) (hm : 0 < m) (hj : j + m = k) :
    bitExpectation sc order hk active score (fun out => f out.state) m (k * q + j) st =
      expectation (roundProbs sc q st.state) (prefixSet order j) st.bits (fun x => f (transition sc q st.state x)) := by
  induction m generalizing j st with
  | zero => omega
  | succ m ih =>
    have hjk : j < k := by omega
    have hd : (k * q + j) / k = q := by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hjk, Nat.add_zero]
    have hmj : (k * q + j) % k = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hjk]
    let i := order ⟨j, hjk⟩
    let p := roundProbs sc q st.state
    have hi : i ∉ prefixSet order j := by simp [prefixSet, i]
    rw [bitExpectation, ← expectation_reveal p _ st.bits i hi]
    change (∑ x : sc.grid → Bool, _ * _) = ∑ x : sc.grid → Bool,
      kernel p (prefixSet order j) st.bits x *
        expectation p (insert i (prefixSet order j)) (Function.update st.bits i (x i))
          (fun y => f (transition sc q st.state y))
    refine Finset.sum_congr rfl fun x _ => ?_
    have hp : bitLaw sc order (k * q + j) st x = kernel p (prefixSet order j) st.bits x := by
      rw [bitLaw, revealed, hd, hmj]
      rfl
    rw [hp]
    congr 1
    rw [← prefix_succ order hjk]
    cases m with
    | zero =>
      have he : j + 1 = k := by omega
      rw [he, prefix_full, expectation_full]
      simp [bitExpectation, bitAdvance, hd, hmj, NibbleBitExposure.coordinate, i, he]
    | succ m =>
      have he : j + 1 ≠ k := by omega
      rw [Nat.add_assoc, ih (j + 1) _ (Nat.succ_pos m) (by omega)]
      simp only [bitAdvance, hd, hmj, NibbleBitExposure.coordinate, i, he, ite_false]
      rfl

/-- Finishing the microsteps of one round gives the original product law,
even when the score and activity flag depend on the physical state. -/
theorem bitExpectation_one_round (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (f : State → ℝ) (q : ℕ) (st : ExposureState sc) :
    bitExpectation sc order hk active score (fun out => f out.state) k (k * q) st =
      ∑ x : sc.grid → Bool, roundLaw sc q st.state x * f (transition sc q st.state x) := by
  have h := bitExpectation_to_round_end sc order hk active score f q k 0 st hk (Nat.zero_add _)
  simpa [prefixSet, expectation_empty, roundLaw_eq_law] using h

theorem bitExpectation_rounds (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (f : State → ℝ) (R q : ℕ) (st : ExposureState sc) :
    bitExpectation sc order hk active score (fun out => f out.state) (k * R) (k * q) st =
      RawNibbleLaw.expectationFrom sc f R q st.state := by
  induction R generalizing q st with
  | zero => simp [bitExpectation, RawNibbleLaw.expectationFrom]
  | succ R ih =>
    rw [show k * (R + 1) = k + k * R by rw [Nat.mul_succ, Nat.add_comm], bitExpectation_add_steps]
    have ht : k * q + k = k * (q + 1) := (Nat.mul_succ k q).symm
    rw [ht]
    have he : bitExpectation sc order hk active score (fun out => f out.state) (k * R) (k * (q + 1)) =
        fun out => RawNibbleLaw.expectationFrom sc f R (q + 1) out.state := funext (ih (q + 1))
    rw [he]
    exact bitExpectation_one_round sc order hk active score
      (fun s => RawNibbleLaw.expectationFrom sc f R (q + 1) s) q st

def bitReachable (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ) :
    ℕ → ℕ → ExposureState sc → ExposureState sc → Prop
  | 0, _, st, out => out = st
  | m + 1, t, st, out => ∃ x, 0 < bitLaw sc order t st x ∧
      bitReachable sc order hk active score m (t + 1) (bitAdvance sc order hk active score t st x) out

private theorem bitLaw_nonneg (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (t : ℕ) (st : ExposureState sc) (x : sc.grid → Bool) : 0 ≤ bitLaw sc order t st x :=
  kernel_nonneg _ _ _ _ (roundProbs_nonneg sc _ st.state (hinc _) (hshort _) st.nonneg)
    (roundProbs_le_one sc _ st.state)

private theorem bitExpectation_le_one (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (f : State → ℝ) (hf : ∀ s, f s ≤ 1) (m t : ℕ) (st : ExposureState sc) :
    bitExpectation sc order hk active score (fun out => f out.state) m t st ≤ 1 := by
  induction m generalizing t st with
  | zero => exact hf _
  | succ m ih =>
    unfold bitExpectation
    calc
      _ ≤ ∑ x : sc.grid → Bool, bitLaw sc order t st x * 1 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih _ _) (bitLaw_nonneg sc order hinc hshort t st x)
      _ = _ := by simp only [mul_one, bitLaw, kernel_sum]

/-- A pathwise implication on the support suffices to transfer an actual
terminal event to a first crossing of the exposed martingale. -/
theorem bitExpectation_le_hitting (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (f : State → ℝ) (hf : ∀ s, f s ≤ 1) (hit : ℕ → ExposureState sc → Prop)
    (m t : ℕ) (st : ExposureState sc)
    (hterminal : ∀ out, bitReachable sc order hk active score m t st out →
      f out.state ≤ (if hit (t + m) out then 1 else 0)) :
    bitExpectation sc order hk active score (fun out => f out.state) m t st ≤
      FiniteFreedman.hittingProbability (bitLaw sc order) (bitAdvance sc order hk active score) hit m t st := by
  classical
  induction m generalizing t st with
  | zero =>
    rw [bitExpectation, FiniteFreedman.hittingProbability_zero]
    simpa only [Nat.add_zero] using hterminal st rfl
  | succ m ih =>
    rw [FiniteFreedman.hittingProbability_succ]
    by_cases ht : hit t st
    · rw [ite_eq_left ht]
      exact bitExpectation_le_one sc order hk active score hinc hshort f hf _ _ _
    · rw [ite_eq_right ht, bitExpectation, FiniteFreedman.mean]
      refine Finset.sum_le_sum fun x _ => ?_
      have hnn := bitLaw_nonneg sc order hinc hshort t st x
      by_cases hpos : 0 < bitLaw sc order t st x
      · refine mul_le_mul_of_nonneg_left (ih (t + 1) _ ?_) hnn
        intro out hr
        have h := hterminal out ⟨x, hpos, hr⟩
        rw [show t + 1 + m = t + (m + 1) by omega]
        exact h
      · rw [le_antisymm (le_of_not_gt hpos) hnn, zero_mul, zero_mul]

theorem round_terminal_probability_le_bit_hitting (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (f : State → ℝ) (hf : ∀ s, f s ≤ 1) (hit : ℕ → ExposureState sc → Prop) (R : ℕ)
    (hterminal : ∀ out, bitReachable sc order hk active score (k * R) 0 (initialExposure sc) out →
      f out.state ≤ (if hit (k * R) out then 1 else 0)) :
    expectationFrom sc f R 0 initial ≤
      FiniteFreedman.hittingProbability (bitLaw sc order) (bitAdvance sc order hk active score) hit
        (k * R) 0 (initialExposure sc) := by
  have he := bitExpectation_rounds sc order hk active score f R 0 (initialExposure sc)
  rw [Nat.mul_zero] at he
  change _ = expectationFrom sc f R 0 initial at he
  rw [← he]
  apply bitExpectation_le_hitting sc order hk active score hinc hshort f hf hit
  simpa only [Nat.zero_add] using hterminal

end NibbleBitRoundLaw
