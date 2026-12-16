import TypicalLipschitzExtension
import FiniteFreedman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Multi-round Lemma 4.0 concatenation:
1. Single-round conditional MGF bound for bounded-flip / Lipschitz-extended
   functions on finite Boolean product spaces.
2. Multi-round stopped exponential supermartingale and Freedman two-sided
   inequality for adaptive sequences of Boolean product rounds.
3. Full multi-round Lipschitz-extension deviation bound (combining per-round
   exceptional trigger mass, truncated mean shift, and concatenated Freedman tail). -/

open PrefixBernoulli BernoulliDoobExposure FiniteFreedman TypicalLipschitzExtension
open scoped BigOperators

namespace MultiRoundFreedman

section SingleRoundMGF

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem expectation_exp_shift_le (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (f : (ι → Bool) → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hflip : ∀ i x, |f (Function.update x i true) - f (Function.update x i false)| ≤ M)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθM : θ * M ≤ 1) :
    ∀ k : ℕ, ∀ s : Finset ι, (Finset.univ \ s).card = k → ∀ a : ι → Bool,
      expectation p s a (fun x => Real.exp (θ * (f x - expectation p s a f))) ≤
        Real.exp (θ ^ 2 * M ^ 2 * ∑ i ∈ Finset.univ \ s, p i * (1 - p i)) := by
  intro k
  induction k with
  | zero =>
    intro s hcard a
    have hempty : Finset.univ \ s = ∅ := Finset.card_eq_zero.mp hcard
    have hs_univ : s = Finset.univ := by
      ext i
      have hi : i ∉ Finset.univ \ s := by rw [hempty]; exact Finset.notMem_empty i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi
      exact ⟨fun _ => Finset.mem_univ i, fun _ => hi⟩
    subst hs_univ
    simp only [expectation_full, sub_self, mul_zero, Real.exp_zero, hempty, Finset.sum_empty]
    exact le_rfl
  | succ k ih =>
    intro s hcard a
    have hne : (Finset.univ \ s).Nonempty :=
      Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos k)
    obtain ⟨i, hi_mem⟩ := hne
    have hi : i ∉ s := (Finset.mem_sdiff.mp hi_mem).2
    let s' : Finset ι := insert i s
    have hrem : Finset.univ \ s' = (Finset.univ \ s).erase i := by
      ext j
      simp only [s', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, Finset.mem_insert,
        true_and]
      tauto
    have hcard' : (Finset.univ \ s').card = k := by
      rw [hrem, Finset.card_erase_of_mem hi_mem, hcard, Nat.add_sub_cancel]
    let aT := Function.update a i true
    let aF := Function.update a i false
    let μ := expectation p s a f
    let μT := onBit p s a i true f
    let μF := onBit p s a i false f
    have hμ_split : μ = p i * μT + (1 - p i) * μF :=
      expectation_split p s a hi f
    have ihT := ih s' hcard' aT
    have ihF := ih s' hcard' aF
    have hT_exp :
        onBit p s a i true (fun x => Real.exp (θ * (f x - μ))) ≤
          Real.exp (θ * (μT - μ)) *
            Real.exp (θ ^ 2 * M ^ 2 * ∑ j ∈ Finset.univ \ s', p j * (1 - p j)) := by
      have hcongr : onBit p s a i true (fun x => Real.exp (θ * (f x - μ))) =
          Real.exp (θ * (μT - μ)) *
            expectation p s' aT (fun x => Real.exp (θ * (f x - expectation p s' aT f))) := by
        have hμT : μT = expectation p s' aT f := rfl
        rw [← hμT]
        dsimp [onBit, expectation, s', aT]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hex : Real.exp (θ * (f x - μ)) =
            Real.exp (θ * (μT - μ)) * Real.exp (θ * (f x - μT)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hex]
        ring
      rw [hcongr]
      exact mul_le_mul_of_nonneg_left ihT (Real.exp_nonneg _)
    have hF_exp :
        onBit p s a i false (fun x => Real.exp (θ * (f x - μ))) ≤
          Real.exp (θ * (μF - μ)) *
            Real.exp (θ ^ 2 * M ^ 2 * ∑ j ∈ Finset.univ \ s', p j * (1 - p j)) := by
      have hcongr : onBit p s a i false (fun x => Real.exp (θ * (f x - μ))) =
          Real.exp (θ * (μF - μ)) *
            expectation p s' aF (fun x => Real.exp (θ * (f x - expectation p s' aF f))) := by
        have hμF : μF = expectation p s' aF f := rfl
        rw [← hμF]
        dsimp [onBit, expectation, s', aF]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hex : Real.exp (θ * (f x - μ)) =
            Real.exp (θ * (μF - μ)) * Real.exp (θ * (f x - μF)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hex]
        ring
      rw [hcongr]
      exact mul_le_mul_of_nonneg_left ihF (Real.exp_nonneg _)
    have hgap_le : |μT - μF| ≤ M := by
      change |gap p s a i f| ≤ M
      exact gap_le_of_flip_le p s a hp0 hp1 hi f M (hflip i)
    let w : Bool → ℝ := fun b => if b then p i else 1 - p i
    let j : Bool → ℝ := fun b => if b then μT - μ else μF - μ
    have hw0 : ∀ b, 0 ≤ w b := by
      intro b; cases b <;> simp [w, hp0 i, sub_nonneg.mpr (hp1 i)]
    have hw_sum : ∑ b : Bool, w b = 1 := by
      simp [w]
    have hj_mean : FiniteFreedman.mean w j = 0 := by
      simp [FiniteFreedman.mean, w, j]
      linarith [hμ_split]
    have hjT_eq : μT - μ = (1 - p i) * (μT - μF) := by
      rw [hμ_split]; ring
    have hjF_eq : μF - μ = - (p i * (μT - μF)) := by
      rw [hμ_split]; ring
    have hj_bound : ∀ b, |j b| ≤ M := by
      intro b
      cases b
      · dsimp [j]
        rw [hjF_eq, abs_neg, abs_mul, abs_of_nonneg (hp0 i)]
        calc
          p i * |μT - μF| ≤ 1 * M := mul_le_mul (hp1 i) hgap_le (abs_nonneg _) zero_le_one
          _ = M := one_mul M
      · dsimp [j]
        rw [hjT_eq, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hp1 i))]
        calc
          (1 - p i) * |μT - μF| ≤ 1 * M :=
            mul_le_mul (by linarith [hp0 i]) hgap_le (abs_nonneg _) zero_le_one
          _ = M := one_mul M
    have hsmall : ∀ b, |θ * j b| ≤ 1 := by
      intro b
      rw [abs_mul, abs_of_nonneg hθ]
      exact (mul_le_mul_of_nonneg_left (hj_bound b) hθ).trans hθM
    have hsecond : FiniteFreedman.mean w (fun b => (j b) ^ 2) ≤ p i * (1 - p i) * M ^ 2 := by
      have hsq : FiniteFreedman.mean w (fun b => (j b) ^ 2) =
          p i * (1 - p i) * (μT - μF) ^ 2 := by
        simp only [FiniteFreedman.mean, Fintype.sum_bool, w, j, ↓reduceIte, Bool.false_eq_true]
        rw [hjT_eq, hjF_eq]
        ring
      rw [hsq]
      have hsq_le : (μT - μF) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (μT - μF)]
        exact pow_le_pow_left₀ (abs_nonneg _) hgap_le 2
      exact mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (hp0 i) (sub_nonneg.mpr (hp1 i)))
    have hstep := exp_potential_step w j θ 0 0 (p i * (1 - p i) * M ^ 2)
      hw0 hw_sum hj_mean hsmall hsecond
    have hstep' : p i * Real.exp (θ * (μT - μ)) + (1 - p i) * Real.exp (θ * (μF - μ)) ≤
        Real.exp (θ ^ 2 * (p i * (1 - p i) * M ^ 2)) := by
      have h1 : FiniteFreedman.mean w (fun b => Real.exp (θ * (0 + j b) - θ ^ 2 * (0 + p i * (1 - p i) * M ^ 2))) =
          (p i * Real.exp (θ * (μT - μ)) + (1 - p i) * Real.exp (θ * (μF - μ))) *
            Real.exp (-(θ ^ 2 * (p i * (1 - p i) * M ^ 2))) := by
        simp only [FiniteFreedman.mean, Fintype.sum_bool, w, j, ↓reduceIte, Bool.false_eq_true,
          zero_add, sub_eq_add_neg, Real.exp_add]
        ring
      rw [h1, mul_zero, mul_zero, sub_zero, Real.exp_zero, Real.exp_neg,
        mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at hstep
      exact hstep
    have hmain :
        expectation p s a (fun x => Real.exp (θ * (f x - μ))) ≤
          (p i * Real.exp (θ * (μT - μ)) + (1 - p i) * Real.exp (θ * (μF - μ))) *
            Real.exp (θ ^ 2 * M ^ 2 * ∑ j ∈ Finset.univ \ s', p j * (1 - p j)) := by
      rw [expectation_split p s a hi]
      have hsum1 := add_le_add
        (mul_le_mul_of_nonneg_left hT_exp (hp0 i))
        (mul_le_mul_of_nonneg_left hF_exp (sub_nonneg.mpr (hp1 i)))
      refine hsum1.trans_eq ?_
      ring
    refine hmain.trans ?_
    have hprod_le := mul_le_mul_of_nonneg_right hstep'
      (Real.exp_nonneg (θ ^ 2 * M ^ 2 * ∑ j ∈ Finset.univ \ s', p j * (1 - p j)))
    refine hprod_le.trans_eq ?_
    rw [← Real.exp_add, hrem]
    congr 1
    have hsum_ins : ∑ j ∈ Finset.univ \ s, p j * (1 - p j) =
        p i * (1 - p i) + ∑ j ∈ (Finset.univ \ s).erase i, p j * (1 - p j) :=
      (Finset.add_sum_erase (Finset.univ \ s) (fun j => p j * (1 - p j)) hi_mem).symm
    rw [hsum_ins]
    ring

theorem flip_bound_exp_moment_le (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (f : (ι → Bool) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hflip : ∀ i x, |f (Function.update x i true) - f (Function.update x i false)| ≤ M)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθM : θ * M ≤ 1) :
    (∑ x : ι → Bool, law p x * Real.exp (θ * (f x - ∑ y : ι → Bool, law p y * f y))) ≤
      Real.exp (θ ^ 2 * M ^ 2 * ∑ i : ι, p i * (1 - p i)) := by
  have h := expectation_exp_shift_le p hp0 hp1 f M hM hflip θ hθ hθM (Fintype.card ι)
    ∅ (by simp) (fun _ => false)
  simpa [expectation_empty, Finset.sdiff_empty] using h

theorem lipschitz_exp_moment_le (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (f : (ι → Bool) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hLip : ∀ x y, |f x - f y| ≤ M * (hammingDist x y : ℝ))
    (θ : ℝ) (hθ : 0 ≤ θ) (hθM : θ * M ≤ 1) :
    (∑ x : ι → Bool, law p x * Real.exp (θ * (f x - ∑ y : ι → Bool, law p y * f y))) ≤
      Real.exp (θ ^ 2 * M ^ 2 * ∑ i : ι, p i * (1 - p i)) := by
  refine flip_bound_exp_moment_le p hp0 hp1 f M hM (fun i x => ?_) θ hθ hθM
  have hhd : hammingDist (Function.update x i true) (Function.update x i false) = 1 := by
    unfold hammingDist
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  simpa [hhd] using hLip (Function.update x i true) (Function.update x i false)

end SingleRoundMGF

section MultiRoundMarkov

variable {ι State : Type*} [Fintype ι] [DecidableEq ι]

private theorem law_eq_kernel_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (x : ι → Bool) :
    law p x = kernel p ∅ (fun _ => false) x := by
  have he := expectation_empty p (fun _ => false) (fun y => if y = x then (1 : ℝ) else 0)
  dsimp [expectation] at he
  simpa using he.symm

private theorem law_nonneg' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (x : ι → Bool) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    0 ≤ law p x := by
  rw [law_eq_kernel_empty p x]
  exact kernel_nonneg p ∅ (fun _ => false) x hp0 hp1

/-- Multi-round expectation over `k` consecutive Boolean product rounds starting
at round `r` and state `s`. -/
noncomputable def roundExpectation (probs : ℕ → State → ι → ℝ)
    (step : ℕ → State → (ι → Bool) → State) (F : State → ℝ) :
    ℕ → ℕ → State → ℝ
  | 0, _, s => F s
  | k + 1, r, s =>
    ∑ x : ι → Bool, law (probs r s) x * roundExpectation probs step F k (r + 1) (step r s x)

theorem roundExpectation_nonneg (probs : ℕ → State → ι → ℝ)
    (step : ℕ → State → (ι → Bool) → State) (F : State → ℝ) (R : ℕ)
    (hp0 : ∀ r < R, ∀ s i, 0 ≤ probs r s i)
    (hp1 : ∀ r < R, ∀ s i, probs r s i ≤ 1)
    (hF : ∀ s, 0 ≤ F s) :
    ∀ k r : ℕ, r + k ≤ R → ∀ s : State, 0 ≤ roundExpectation probs step F k r s := by
  intro k
  induction k with
  | zero => intro r _ s; exact hF s
  | succ k ih =>
    intro r hr s
    unfold roundExpectation
    refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ (ih (r + 1) (by omega) (step r s x))
    exact law_nonneg' (probs r s) x (hp0 r (by omega) s) (hp1 r (by omega) s)

theorem roundExpectation_le_of_le (probs : ℕ → State → ι → ℝ)
    (step : ℕ → State → (ι → Bool) → State) (F G : State → ℝ) (R : ℕ)
    (hp0 : ∀ r < R, ∀ s i, 0 ≤ probs r s i)
    (hp1 : ∀ r < R, ∀ s i, probs r s i ≤ 1)
    (hFG : ∀ s, F s ≤ G s) :
    ∀ k r : ℕ, r + k ≤ R → ∀ s : State,
      roundExpectation probs step F k r s ≤ roundExpectation probs step G k r s := by
  intro k
  induction k with
  | zero => intro r _ s; exact hFG s
  | succ k ih =>
    intro r hr s
    unfold roundExpectation
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (ih (r + 1) (by omega) (step r s x))
      (law_nonneg' (probs r s) x (hp0 r (by omega) s) (hp1 r (by omega) s))

theorem roundExpectation_add (probs : ℕ → State → ι → ℝ)
    (step : ℕ → State → (ι → Bool) → State) (F G : State → ℝ) :
    ∀ k r : ℕ, ∀ s : State,
      roundExpectation probs step (fun st => F st + G st) k r s =
        roundExpectation probs step F k r s + roundExpectation probs step G k r s := by
  intro k
  induction k with
  | zero => intro r s; rfl
  | succ k ih =>
    intro r s
    simp only [roundExpectation, ih, mul_add, Finset.sum_add_distrib]

theorem roundExpectation_supermartingale (probs : ℕ → State → ι → ℝ)
    (step : ℕ → State → (ι → Bool) → State) (pot : ℕ → State → ℝ) (R : ℕ)
    (hp0 : ∀ r < R, ∀ s i, 0 ≤ probs r s i)
    (hp1 : ∀ r < R, ∀ s i, probs r s i ≤ 1)
    (hstep : ∀ r < R, ∀ s,
      (∑ x : ι → Bool, law (probs r s) x * pot (r + 1) (step r s x)) ≤ pot r s) :
    ∀ k r : ℕ, r + k = R → ∀ s : State,
      roundExpectation probs step (pot R) k r s ≤ pot r s := by
  intro k
  induction k with
  | zero =>
    intro r hr s
    obtain rfl : r = R := by omega
    exact le_rfl
  | succ k ih =>
    intro r hr s
    unfold roundExpectation
    have h1 : ∀ x : ι → Bool,
        law (probs r s) x * roundExpectation probs step (pot R) k (r + 1) (step r s x) ≤
          law (probs r s) x * pot (r + 1) (step r s x) := by
      intro x
      exact mul_le_mul_of_nonneg_left (ih (r + 1) (by omega) (step r s x))
        (law_nonneg' (probs r s) x (hp0 r (by omega) s) (hp1 r (by omega) s))
    exact (Finset.sum_le_sum fun x _ => h1 x).trans (hstep r (by omega) s)

theorem roundExpectation_markov_exp (probs : ℕ → State → ι → ℝ)
    (step : ℕ → State → (ι → Bool) → State) (R : ℕ)
    (hp0 : ∀ r < R, ∀ s i, 0 ≤ probs r s i)
    (hp1 : ∀ r < R, ∀ s i, probs r s i ≤ 1)
    (pot : ℕ → State → ℝ) (hpot_nn : ∀ r s, 0 ≤ pot r s)
    (hstep : ∀ r < R, ∀ s,
      (∑ x : ι → Bool, law (probs r s) x * pot (r + 1) (step r s x)) ≤ pot r s)
    (E : State → Prop) [DecidablePred E] {c : ℝ} (hc : 0 < c)
    (hE : ∀ out, E out → c ≤ pot R out) (s₀ : State) :
    roundExpectation probs step (fun out => if E out then (1 : ℝ) else 0) R 0 s₀ ≤
      pot 0 s₀ / c := by
  have hpoint : ∀ out, (if E out then (1 : ℝ) else 0) ≤ pot R out / c := by
    intro out
    split_ifs with h
    · exact (one_le_div hc).mpr (hE out h)
    · exact div_nonneg (hpot_nn R out) hc.le
  have hle := roundExpectation_le_of_le probs step _ (fun out => pot R out / c) R
    hp0 hp1 hpoint R 0 (zero_add R).le s₀
  have hdiv : roundExpectation probs step (fun out => pot R out / c) R 0 s₀ =
      roundExpectation probs step (pot R) R 0 s₀ / c := by
    have hgen : ∀ k r s, roundExpectation probs step (fun out => pot R out / c) k r s =
        roundExpectation probs step (pot R) k r s / c := by
      intro k
      induction k with
      | zero => intro r s; rfl
      | succ k ih =>
        intro r s
        simp only [roundExpectation, ih]
        rw [div_eq_mul_inv]
        simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    exact hgen R 0 s₀
  rw [hdiv] at hle
  have hsm := roundExpectation_supermartingale probs step pot R hp0 hp1 hstep R 0 (zero_add R) s₀
  exact hle.trans (div_le_div_of_nonneg_right hsm hc.le)

end MultiRoundMarkov

section MultiRoundFreedmanTheorem

variable {ι State : Type*} [Fintype ι] [DecidableEq ι]

private theorem law_sum_one (p : ι → ℝ) :
    (∑ x : ι → Bool, law p x) = 1 := by
  simp_rw [law_eq_kernel_empty]
  exact kernel_sum p ∅ (fun _ => false)

open scoped Classical in
/-- Multi-round two-sided Freedman inequality for any adaptive sequence of rounds
whose stopped/extended round increments satisfy the conditional exponential moment
bound with Lipschitz constant M and predictable round variance bound roundVar. -/
theorem multi_round_freedman_two_sided (probs : ℕ → State → ι → ℝ)
    (step : ℕ → State → (ι → Bool) → State) (R : ℕ)
    (hp0 : ∀ r < R, ∀ s i, 0 ≤ probs r s i)
    (hp1 : ∀ r < R, ∀ s i, probs r s i ≤ 1)
    (acc varAcc : State → ℝ) (roundVar : ℕ → State → ℝ)
    (active : ℕ → State → Prop)
    (M threshold V : ℝ) (hthreshold : 0 < threshold) (hV : 0 < V) (hM : 0 < M)
    (hacc_step : ∀ r < R, ∀ s x,
      acc (step r s x) = acc s +
        (if active r s ∧ varAcc s + roundVar r s ≤ V then acc (step r s x) - acc s else 0))
    (hvar_step : ∀ r < R, ∀ s x,
      varAcc (step r s x) = varAcc s +
        (if active r s ∧ varAcc s + roundVar r s ≤ V then roundVar r s else 0))
    (hmgf_pos : ∀ r < R, ∀ s, active r s → varAcc s + roundVar r s ≤ V →
      ∀ θ : ℝ, 0 ≤ θ → θ * M ≤ 1 →
        (∑ x : ι → Bool, law (probs r s) x * Real.exp (θ * (acc (step r s x) - acc s))) ≤
          Real.exp (θ ^ 2 * roundVar r s))
    (hmgf_neg : ∀ r < R, ∀ s, active r s → varAcc s + roundVar r s ≤ V →
      ∀ θ : ℝ, 0 ≤ θ → θ * M ≤ 1 →
        (∑ x : ι → Bool, law (probs r s) x * Real.exp (θ * -(acc (step r s x) - acc s))) ≤
          Real.exp (θ ^ 2 * roundVar r s))
    (s₀ : State) (hacc0 : acc s₀ = 0) (hvar0 : varAcc s₀ = 0) :
    roundExpectation probs step
        (fun out => if threshold ≤ |acc out| then (1 : ℝ) else 0) R 0 s₀ ≤
      2 * Real.exp (-(min (threshold ^ 2 / V) (threshold / M)) / 4) := by
  classical
  let θ : ℝ := min (threshold / (2 * V)) (1 / M)
  have hθ : 0 ≤ θ := le_min (by positivity) (by positivity)
  have hθM : θ * M ≤ 1 := by
    calc
      θ * M ≤ (1 / M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = 1 := div_mul_cancel₀ 1 hM.ne'
  have hbound_side : ∀ (sign : ℝ), (sign = 1 ∨ sign = -1) →
      roundExpectation probs step
          (fun out => if threshold ≤ sign * acc out then (1 : ℝ) else 0) R 0 s₀ ≤
        Real.exp (-(min (threshold ^ 2 / V) (threshold / M)) / 4) := by
    intro sign hsign
    let pot : ℕ → State → ℝ := fun _ s => Real.exp (θ * (sign * acc s) - θ ^ 2 * varAcc s)
    have hstep_pot : ∀ r < R, ∀ s,
        (∑ x : ι → Bool, law (probs r s) x * pot (r + 1) (step r s x)) ≤ pot r s := by
      intro r hr s
      by_cases hcond : active r s ∧ varAcc s + roundVar r s ≤ V
      · have hvar_eq : ∀ x, varAcc (step r s x) = varAcc s + roundVar r s := fun x => by
          simp only [hvar_step r hr s x, hcond, and_self, ↓reduceIte]
        have hsum_mgf :
            (∑ x : ι → Bool, law (probs r s) x *
                Real.exp (θ * (sign * (acc (step r s x) - acc s)))) ≤
              Real.exp (θ ^ 2 * roundVar r s) := by
          rcases hsign with rfl | rfl
          · simpa only [one_mul] using hmgf_pos r hr s hcond.1 hcond.2 θ hθ hθM
          · simpa only [neg_one_mul] using hmgf_neg r hr s hcond.1 hcond.2 θ hθ hθM
        calc
          ∑ x : ι → Bool, law (probs r s) x * pot (r + 1) (step r s x)
              = ∑ x : ι → Bool, law (probs r s) x *
                  (pot r s * Real.exp (θ * (sign * (acc (step r s x) - acc s))) *
                    Real.exp (-(θ ^ 2 * roundVar r s))) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                dsimp [pot]
                rw [hvar_eq x, ← Real.exp_add, ← Real.exp_add]
                congr 2
                ring
          _ = pot r s * Real.exp (-(θ ^ 2 * roundVar r s)) *
                ∑ x : ι → Bool, law (probs r s) x *
                  Real.exp (θ * (sign * (acc (step r s x) - acc s))) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by ring
          _ ≤ pot r s * Real.exp (-(θ ^ 2 * roundVar r s)) * Real.exp (θ ^ 2 * roundVar r s) := by
                refine mul_le_mul_of_nonneg_left hsum_mgf ?_
                exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
          _ = pot r s := by
                rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      · have hconst : ∀ x, pot (r + 1) (step r s x) = pot r s := by
          intro x
          dsimp [pot]
          have h1 := hacc_step r hr s x
          have h2 := hvar_step r hr s x
          simp only [hcond, ↓reduceIte, add_zero] at h1 h2
          rw [h1, h2]
        simp_rw [hconst]
        rw [← Finset.sum_mul, law_sum_one, one_mul]
    let E : State → Prop := fun out => threshold ≤ sign * acc out ∧ varAcc out ≤ V
    have hmarkov := roundExpectation_markov_exp probs step R hp0 hp1 pot
      (fun _ _ => Real.exp_nonneg _) hstep_pot E
      (Real.exp_pos (θ * threshold - θ ^ 2 * V))
      (fun out ⟨ha, hv⟩ => Real.exp_le_exp.mpr
        (sub_le_sub (mul_le_mul_of_nonneg_left ha hθ) (mul_le_mul_of_nonneg_left hv (sq_nonneg θ))))
      s₀
    have hreach : roundExpectation probs step
        (fun out => if threshold ≤ sign * acc out then (1 : ℝ) else 0) R 0 s₀ =
        roundExpectation probs step (fun out => if E out then (1 : ℝ) else 0) R 0 s₀ := by
      have hgen : ∀ k r s, r + k = R → varAcc s ≤ V →
          roundExpectation probs step
            (fun out => if threshold ≤ sign * acc out then (1 : ℝ) else 0) k r s =
          roundExpectation probs step (fun out => if E out then (1 : ℝ) else 0) k r s := by
        intro k
        induction k with
        | zero =>
          intro r s hr hvs
          obtain rfl : r = R := by omega
          simp [roundExpectation, E, hvs]
        | succ k ih =>
          intro r s hr hvs
          unfold roundExpectation
          refine Finset.sum_congr rfl fun x _ => ?_
          have hvnext : varAcc (step r s x) ≤ V := by
            rw [hvar_step r (by omega) s x]
            split_ifs with hcond
            · exact hcond.2
            · linarith
          rw [ih (r + 1) (step r s x) (by omega) hvnext]
      exact hgen R 0 s₀ (zero_add R) (by rw [hvar0]; exact hV.le)
    rw [hreach]
    refine hmarkov.trans ?_
    have hpot0 : pot 0 s₀ = 1 := by
      dsimp [pot]
      rw [hacc0, hvar0, mul_zero, mul_zero, mul_zero, sub_zero, Real.exp_zero]
    rw [hpot0, one_div, ← Real.exp_neg]
    have hexp_opt : -(θ * threshold - θ ^ 2 * V) ≤
        -(min (threshold ^ 2 / V) (threshold / M)) / 4 := by
      rw [neg_sub]
      by_cases hcmp : threshold / (2 * V) ≤ 1 / M
      · have hθ_eq : θ = threshold / (2 * V) := min_eq_left hcmp
        have hcalc : θ ^ 2 * V - θ * threshold = -(threshold ^ 2 / V) / 4 := by
          rw [hθ_eq]; field_simp; ring
        rw [hcalc]
        linarith [min_le_left (threshold ^ 2 / V) (threshold / M)]
      · have hθ_eq : θ = 1 / M := min_eq_right (le_of_not_ge hcmp)
        have hh : θ ≤ threshold / (2 * V) := min_le_left _ _
        have hV' : 0 < 2 * V := by positivity
        have hsq : θ ^ 2 * V ≤ θ * threshold / 2 := by
          have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hV').mp hh) hθ
          nlinarith only [hmul]
        have hprod : θ * threshold = threshold / M := by
          rw [hθ_eq, div_mul_eq_mul_div, one_mul]
        linarith [min_le_right (threshold ^ 2 / V) (threshold / M),
          show 0 ≤ threshold / M by positivity]
    exact Real.exp_le_exp.mpr hexp_opt
  have hunion : ∀ out, (if threshold ≤ |acc out| then (1 : ℝ) else 0) ≤
      (if threshold ≤ 1 * acc out then (1 : ℝ) else 0) +
        (if threshold ≤ (-1) * acc out then (1 : ℝ) else 0) := by
    intro out
    rcases le_total 0 (acc out) with h | h
    · rw [abs_of_nonneg h]
      split_ifs <;> linarith
    · rw [abs_of_nonpos h]
      split_ifs <;> linarith
  have hle := roundExpectation_le_of_le probs step _ _ R hp0 hp1 hunion R 0 (zero_add R).le s₀
  rw [roundExpectation_add] at hle
  have hp := hbound_side 1 (Or.inl rfl)
  have hn := hbound_side (-1) (Or.inr rfl)
  linarith

end MultiRoundFreedmanTheorem

section FullLemma4_0

variable {ι State : Type*} [Fintype ι] [DecidableEq ι]

theorem roundExpectation_union_bad_le (probs : ℕ → State → ι → ℝ)
    (step : ℕ → State → (ι → Bool) → State) (R : ℕ)
    (hp0 : ∀ r < R, ∀ s i, 0 ≤ probs r s i)
    (hp1 : ∀ r < R, ∀ s i, probs r s i ≤ 1)
    (bad : ℕ → State → (ι → Bool) → Bool)
    (ε : ℕ → ℝ)
    (hε : ∀ r < R, ∀ s,
      (∑ x : ι → Bool, law (probs r s) x * (if bad r s x then (1 : ℝ) else 0)) ≤ ε r)
    (s₀ : State) :
    roundExpectation (fun r (st : State × Bool) => probs r st.1)
        (fun r st x => (step r st.1 x, st.2 || bad r st.1 x))
        (fun st => if st.2 then (1 : ℝ) else 0) R 0 (s₀, false) ≤
      ∑ r ∈ Finset.range R, ε r := by
  let probs' : ℕ → State × Bool → ι → ℝ := fun r st => probs r st.1
  let step' : ℕ → State × Bool → (ι → Bool) → State × Bool :=
    fun r st x => (step r st.1 x, st.2 || bad r st.1 x)
  have hgen : ∀ k r : ℕ, r + k = R → ∀ st : State × Bool,
      roundExpectation probs' step' (fun st => if st.2 then (1 : ℝ) else 0) k r st ≤
        (if st.2 then (1 : ℝ) else 0) + ∑ j ∈ Finset.Ico r R, ε j := by
    intro k
    induction k with
    | zero =>
      intro r hr st
      obtain rfl : r = R := by omega
      simp [roundExpectation]
    | succ k ih =>
      intro r hr st
      have hrR : r < R := by omega
      unfold roundExpectation
      have h1 :
          (∑ x : ι → Bool, law (probs' r st) x *
              roundExpectation probs' step' (fun u => if u.2 then (1 : ℝ) else 0)
                k (r + 1) (step' r st x)) ≤
            ∑ x : ι → Bool, law (probs' r st) x *
              ((if st.2 then (1 : ℝ) else 0) +
                (if bad r st.1 x then (1 : ℝ) else 0) +
                ∑ j ∈ Finset.Ico (r + 1) R, ε j) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hlaw0 : 0 ≤ law (probs' r st) x :=
          law_nonneg' (probs' r st) x (hp0 r hrR st.1) (hp1 r hrR st.1)
        refine mul_le_mul_of_nonneg_left ?_ hlaw0
        have hih := ih (r + 1) (by omega) (step' r st x)
        refine hih.trans ?_
        have hflag :
            (if (step' r st x).2 then (1 : ℝ) else 0) ≤
              (if st.2 then (1 : ℝ) else 0) + (if bad r st.1 x then (1 : ℝ) else 0) := by
          rcases st with ⟨s1, b1⟩
          dsimp [step']
          cases b1 <;> by_cases hb : bad r s1 x <;> simp [hb]
        linarith
      refine h1.trans ?_
      have hsum_one : (∑ x : ι → Bool, law (probs' r st) x) = 1 := law_sum_one (probs' r st)
      have hsplit :
          (∑ x : ι → Bool, law (probs' r st) x *
              ((if st.2 then (1 : ℝ) else 0) +
                (if bad r st.1 x then (1 : ℝ) else 0) +
                ∑ j ∈ Finset.Ico (r + 1) R, ε j)) =
            (if st.2 then (1 : ℝ) else 0) +
              (∑ x : ι → Bool, law (probs r st.1) x * (if bad r st.1 x then (1 : ℝ) else 0)) +
              ∑ j ∈ Finset.Ico (r + 1) R, ε j := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_one, one_mul]
        rfl
      rw [hsplit, Finset.sum_eq_sum_Ico_succ_bot hrR]
      linarith [hε r hrR st.1]
  have h0 := hgen R 0 (zero_add R) (s₀, false)
  simpa [Nat.Ico_zero_eq_range] using h0


structure AugState (State : Type*) where
  st : State
  rawAcc : ℝ
  extAcc : ℝ
  varAcc : ℝ
  anyBad : Bool

open scoped Classical in
noncomputable def extFun (delta : ℕ → State → (ι → Bool) → ℝ)
    (active : ℕ → State → Prop) (roundGood : ℕ → State → (ι → Bool) → Prop)
    (M : ℝ) (r : ℕ) (s : State) : (ι → Bool) → ℝ :=
  if h : active r s ∧ ∃ a, roundGood r s a
  then extension (delta r s) (roundGood r s) h.2 M
  else fun _ => 0

open scoped Classical in
noncomputable def augStep (probs : ℕ → State → ι → ℝ)
    (step : ℕ → State → (ι → Bool) → State)
    (delta : ℕ → State → (ι → Bool) → ℝ)
    (active : ℕ → State → Prop) (roundGood roundTight : ℕ → State → (ι → Bool) → Prop)
    (M V : ℝ) (r : ℕ) (st : AugState State) (x : ι → Bool) : AugState State :=
  let rvar := M ^ 2 * ∑ i : ι, probs r st.st i * (1 - probs r st.st i)
  if active r st.st ∧ st.varAcc + rvar ≤ V then
    ⟨step r st.st x,
     st.rawAcc + (delta r st.st x - ∑ y : ι → Bool, law (probs r st.st) y * delta r st.st y),
     st.extAcc + (extFun delta active roundGood M r st.st x -
       ∑ y : ι → Bool, law (probs r st.st) y * extFun delta active roundGood M r st.st y),
     st.varAcc + rvar,
     st.anyBad || decide (¬ roundTight r st.st x)⟩
  else
    ⟨step r st.st x, st.rawAcc, st.extAcc, st.varAcc, st.anyBad⟩

open scoped Classical in
/-- Full multi-round Lemma 4.0: Given R adaptive Boolean product rounds with a
predictable active predicate, good/tight round events on which delta is M-Lipschitz,
total variance cap V, per-round bad-mass cap ε_round and ε_fail, bounds the probability
that the stopped cumulative centered increment reaches threshold. -/
theorem multi_round_lipschitz_extension_deviation_le
    (probs : ℕ → State → ι → ℝ)
    (step : ℕ → State → (ι → Bool) → State) (R : ℕ)
    (hp0 : ∀ r < R, ∀ s i, 0 ≤ probs r s i)
    (hp1 : ∀ r < R, ∀ s i, probs r s i ≤ 1)
    (delta : ℕ → State → (ι → Bool) → ℝ)
    (active : ℕ → State → Prop)
    (roundGood roundTight : ℕ → State → (ι → Bool) → Prop)
    (hgood_ne : ∀ r < R, ∀ s, active r s → ∃ a, roundGood r s a)
    (htight_sub : ∀ r < R, ∀ s x, active r s → roundTight r s x → roundGood r s x)
    (M F V threshold ε_round : ℝ) (ε_fail : ℕ → ℝ)
    (hM : 0 < M) (hF : 0 ≤ F) (hV : 0 < V) (hε_nn : 0 ≤ ε_round)
    (hF_bound : ∀ r < R, ∀ s x, active r s → |delta r s x| ≤ F)
    (hgood_Lip : ∀ r < R, ∀ s, active r s →
      ∀ x y, roundGood r s x → roundGood r s y →
        |delta r s x - delta r s y| ≤ M * (hammingDist x y : ℝ))
    (hbad_round : ∀ r < R, ∀ s, active r s →
      (∑ x ∈ Finset.univ.filter (fun x => ¬ roundTight r s x), law (probs r s) x) ≤ ε_round)
    (hbad_fail : ∀ r < R, ∀ s,
      (∑ x ∈ Finset.univ.filter (fun x => active r s ∧ ¬ roundTight r s x),
        law (probs r s) x) ≤ ε_fail r)
    (hthreshold : (R : ℝ) * (ε_round * (2 * F + (Fintype.card ι : ℝ) * M)) < threshold)
    (s₀ : State) :
    let augProbs : ℕ → AugState State → ι → ℝ := fun r st => probs r st.st
    let augSt := augStep probs step delta active roundGood roundTight M V
    let threshold' := threshold - (R : ℝ) * (ε_round * (2 * F + (Fintype.card ι : ℝ) * M))
    roundExpectation augProbs augSt
        (fun out => if threshold ≤ |out.rawAcc| then (1 : ℝ) else 0) R 0 ⟨s₀, 0, 0, 0, false⟩ ≤
      (∑ r ∈ Finset.range R, ε_fail r) +
        2 * Real.exp (-(min (threshold' ^ 2 / V) (threshold' / M)) / 4) := by
  intro augProbs augSt threshold'
  let roundVar : ℕ → State → ℝ := fun r s => M ^ 2 * ∑ i : ι, probs r s i * (1 - probs r s i)
  let eFun := extFun delta active roundGood M
  have hAug_probs0 : ∀ r < R, ∀ st : AugState State, ∀ i, 0 ≤ augProbs r st i :=
    fun r hr st i => hp0 r hr st.st i
  have hAug_probs1 : ∀ r < R, ∀ st : AugState State, ∀ i, augProbs r st i ≤ 1 :=
    fun r hr st i => hp1 r hr st.st i
  let badPred : ℕ → State → (ι → Bool) → Prop :=
    fun r s x => active r s ∧ ¬ roundTight r s x
  have hshift_bound : ∀ r < R, ∀ s, active r s →
      |(∑ y : ι → Bool, law (probs r s) y * eFun r s y) -
        ∑ y : ι → Bool, law (probs r s) y * delta r s y| ≤
      ε_round * (2 * F + (Fintype.card ι : ℝ) * M) := by
    intro r hr s hact
    have hne := hgood_ne r hr s hact
    have hext : eFun r s = extension (delta r s) (roundGood r s) hne M := by
      simp [eFun, extFun, hact, hne]
    rw [hext]
    have hme := extension_mean_error (delta r s) (roundGood r s) hne hM.le
      (fun {x y} hx hy => hgood_Lip r hr s hact x y hx hy)
      (fun x => hF_bound r hr s x hact)
      (roundTight r s)
      (fun x hx => htight_sub r hr s x hact hx)
      (law (probs r s))
      (fun x => law_nonneg' (probs r s) x (hp0 r hr s) (hp1 r hr s))
    have hcost_nn : 0 ≤ 2 * F + (Fintype.card ι : ℝ) * M := by positivity
    exact hme.trans (mul_le_mul_of_nonneg_right (hbad_round r hr s hact) hcost_nn)
  have hgap_inv : ∀ k r : ℕ, r + k = R → ∀ st : AugState State,
      (¬ st.anyBad →
        |st.rawAcc - st.extAcc| ≤ (r : ℝ) * (ε_round * (2 * F + (Fintype.card ι : ℝ) * M))) →
      roundExpectation augProbs augSt
        (fun out => if !out.anyBad ∧ threshold ≤ |out.rawAcc| then (1 : ℝ) else 0) k r st ≤
        roundExpectation augProbs augSt
          (fun out => if threshold' ≤ |out.extAcc| then (1 : ℝ) else 0) k r st := by
    intro k
    induction k with
    | zero =>
      intro r hr st hinv
      obtain rfl : r = R := by omega
      dsimp [roundExpectation]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hdiff := hinv (by simpa using h1.1)
        have htri : |st.rawAcc| ≤ |st.extAcc| + |st.rawAcc - st.extAcc| := by
          have h1' := abs_add_le st.extAcc (st.rawAcc - st.extAcc)
          simpa [add_sub_cancel] using h1'
        dsimp [threshold'] at h2
        linarith [h1.2, htri, hdiff]
      · exact zero_le_one
      · exact le_rfl
    | succ k ih =>
      intro r hr st hinv
      have hrR : r < R := by omega
      unfold roundExpectation
      refine Finset.sum_le_sum fun x _ => ?_
      refine mul_le_mul_of_nonneg_left ?_
        (law_nonneg' (augProbs r st) x (hAug_probs0 r hrR st) (hAug_probs1 r hrR st))
      refine ih (r + 1) (by omega) (augSt r st x) ?_
      intro hnot_bad
      by_cases hcond : active r st.st ∧ st.varAcc + roundVar r st.st ≤ V
      · dsimp only [augSt, augStep] at hnot_bad ⊢
        split_ifs at hnot_bad ⊢ with hif
        · have hprev_not : ¬ st.anyBad := by
            intro hbad0
            simp [hbad0] at hnot_bad
          have htight_x : roundTight r st.st x := by
            by_contra hn
            simp [hn] at hnot_bad
          have hgood_x : roundGood r st.st x := htight_sub r hrR st.st x hcond.1 htight_x
          have hne := hgood_ne r hrR st.st hcond.1
          have hext_eq : extFun delta active roundGood M r st.st x = delta r st.st x := by
            simp only [extFun, hcond.1, hne, true_and, dite_true]
            exact extension_eq_on_good (delta r st.st) (roundGood r st.st) hne M
              (fun {a b} ha hb => hgood_Lip r hrR st.st hcond.1 a b ha hb) hgood_x
          have hprev_diff := hinv hprev_not
          have hshift := hshift_bound r hrR st.st hcond.1
          dsimp only
          rw [hext_eq]
          have heq :
              (st.rawAcc + (delta r st.st x - ∑ y, law (probs r st.st) y * delta r st.st y)) -
                (st.extAcc + (delta r st.st x -
                  ∑ y, law (probs r st.st) y * extFun delta active roundGood M r st.st y)) =
              (st.rawAcc - st.extAcc) +
                ((∑ y, law (probs r st.st) y * eFun r st.st y) -
                  ∑ y, law (probs r st.st) y * delta r st.st y) := by ring
          rw [heq]
          push_cast
          linarith [abs_add_le (st.rawAcc - st.extAcc)
            ((∑ y, law (probs r st.st) y * eFun r st.st y) -
              ∑ y, law (probs r st.st) y * delta r st.st y)]
        · exact absurd hcond (by simpa [roundVar] using hif)
      · dsimp only [augSt, augStep] at hnot_bad ⊢
        split_ifs at hnot_bad ⊢ with hif
        · exact absurd (by simpa [roundVar] using hif) hcond
        · have hprev_diff := hinv hnot_bad
          have hcost_nn : 0 ≤ ε_round * (2 * F + (Fintype.card ι : ℝ) * M) :=
            mul_nonneg hε_nn (by positivity)
          push_cast
          linarith
  have hbad_dom :
      roundExpectation augProbs augSt (fun out => if out.anyBad then (1 : ℝ) else 0)
          R 0 ⟨s₀, 0, 0, 0, false⟩ ≤
        roundExpectation (fun r (st : State × Bool) => probs r st.1)
          (fun r st x => (step r st.1 x, st.2 || decide (badPred r st.1 x)))
          (fun st => if st.2 then (1 : ℝ) else 0) R 0 (s₀, false) := by
    let probs' : ℕ → State × Bool → ι → ℝ := fun r st => probs r st.1
    let step' : ℕ → State × Bool → (ι → Bool) → State × Bool :=
      fun r st x => (step r st.1 x, st.2 || decide (badPred r st.1 x))
    have hgen : ∀ k r : ℕ, r + k = R → ∀ (st : AugState State) (b : Bool),
        (st.anyBad → b) →
        roundExpectation augProbs augSt (fun out => if out.anyBad then (1 : ℝ) else 0) k r st ≤
          roundExpectation probs' step' (fun u => if u.2 then (1 : ℝ) else 0) k r (st.st, b) := by
      intro k
      induction k with
      | zero =>
        intro r hr st b hle
        obtain rfl : r = R := by omega
        dsimp [roundExpectation]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hle h1) h2
        · exact zero_le_one
        · exact le_rfl
      | succ k ih =>
        intro r hr st b hle
        have hrR : r < R := by omega
        unfold roundExpectation
        refine Finset.sum_le_sum fun x _ => ?_
        refine mul_le_mul_of_nonneg_left ?_
          (law_nonneg' (augProbs r st) x (hAug_probs0 r hrR st) (hAug_probs1 r hrR st))
        have hstep_b : (augSt r st x).anyBad → (step' r (st.st, b) x).2 := by
          intro hnext
          dsimp [augSt, augStep] at hnext
          split_ifs at hnext with hcond
          · simp only [step', Bool.or_eq_true, decide_eq_true_eq]
            rcases Bool.or_eq_true_iff.mp hnext with h0 | h1
            · exact Or.inl (hle h0)
            · right
              rw [decide_eq_true_eq] at h1
              exact ⟨hcond.1, h1⟩
          · simp only [step', Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inl (hle hnext)
        have hst1 : (augSt r st x).st = (step' r (st.st, b) x).1 := by
          dsimp [augSt, augStep, step']
          split_ifs <;> rfl
        have hih := ih (r + 1) (by omega) (augSt r st x) (step' r (st.st, b) x).2 hstep_b
        rwa [hst1] at hih
    exact hgen R 0 (zero_add R) ⟨s₀, 0, 0, 0, false⟩ false (fun h => h)
  have hbad_le :
      roundExpectation augProbs augSt (fun out => if out.anyBad then (1 : ℝ) else 0)
          R 0 ⟨s₀, 0, 0, 0, false⟩ ≤
        ∑ r ∈ Finset.range R, ε_fail r := by
    refine hbad_dom.trans (roundExpectation_union_bad_le probs step R hp0 hp1
      (fun r s x => decide (badPred r s x)) ε_fail (fun r hr s => ?_) s₀)
    have hf := hbad_fail r hr s
    rw [Finset.sum_filter] at hf
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) hf
    by_cases hb : badPred r s x
    · have hb' : active r s ∧ ¬ roundTight r s x := hb
      simp [hb, hb']
    · have hb' : ¬ (active r s ∧ ¬ roundTight r s x) := hb
      simp [hb, hb']
  have hfreedman :
      roundExpectation augProbs augSt
          (fun out => if threshold' ≤ |out.extAcc| then (1 : ℝ) else 0)
          R 0 ⟨s₀, 0, 0, 0, false⟩ ≤
        2 * Real.exp (-(min (threshold' ^ 2 / V) (threshold' / M)) / 4) := by
    refine multi_round_freedman_two_sided augProbs augSt R hAug_probs0 hAug_probs1
      (fun st => st.extAcc) (fun st => st.varAcc) (fun r st => roundVar r st.st)
      (fun r st => active r st.st) M threshold' V (sub_pos.mpr hthreshold) hV hM
      ?_ ?_ ?_ ?_ ⟨s₀, 0, 0, 0, false⟩ rfl rfl
    · intro r hr st x
      dsimp [augSt, augStep, roundVar]
      split_ifs <;> ring
    · intro r hr st x
      dsimp [augSt, augStep, roundVar]
      split_ifs <;> ring
    · intro r hr st hact hvar θ hθ hθM
      have hne := hgood_ne r hr st.st hact
      have hlip_e : ∀ x y, |eFun r st.st x - eFun r st.st y| ≤ M * (hammingDist x y : ℝ) := by
        intro x y
        dsimp [eFun, extFun]
        split_ifs with hd
        · exact extension_lipschitz (delta r st.st) (roundGood r st.st) hd.2 hM.le x y
        · exact absurd ⟨hact, hne⟩ hd
      have hdiff_eq : ∀ x, (augSt r st x).extAcc - st.extAcc =
          eFun r st.st x - ∑ y : ι → Bool, law (probs r st.st) y * eFun r st.st y := by
        intro x
        dsimp [augSt, augStep]
        split_ifs with hif
        · dsimp [eFun]; ring
        · exact absurd (And.intro hact hvar) hif
      simp_rw [hdiff_eq]
      have hmom := lipschitz_exp_moment_le (probs r st.st) (hp0 r hr st.st) (hp1 r hr st.st)
        (eFun r st.st) M hM.le hlip_e θ hθ hθM
      refine hmom.trans_eq ?_
      dsimp [roundVar]
      rw [mul_assoc]
    · intro r hr st hact hvar θ hθ hθM
      have hne := hgood_ne r hr st.st hact
      have hlip_e : ∀ x y, |(-eFun r st.st x) - (-eFun r st.st y)| ≤ M * (hammingDist x y : ℝ) := by
        intro x y
        dsimp [eFun, extFun]
        split_ifs with hd
        · rw [show -extension (delta r st.st) (roundGood r st.st) hd.2 M x -
                -extension (delta r st.st) (roundGood r st.st) hd.2 M y =
              -(extension (delta r st.st) (roundGood r st.st) hd.2 M x -
                extension (delta r st.st) (roundGood r st.st) hd.2 M y) by ring, abs_neg]
          exact extension_lipschitz (delta r st.st) (roundGood r st.st) hd.2 hM.le x y
        · exact absurd ⟨hact, hne⟩ hd
      have hdiff_eq : ∀ x, -((augSt r st x).extAcc - st.extAcc) =
          (-eFun r st.st x) - ∑ y : ι → Bool, law (probs r st.st) y * (-eFun r st.st y) := by
        intro x
        dsimp [augSt, augStep]
        split_ifs with hif
        · simp [eFun, mul_neg, Finset.sum_neg_distrib]; ring
        · exact absurd (And.intro hact hvar) hif
      simp_rw [hdiff_eq]
      have hmom := lipschitz_exp_moment_le (probs r st.st) (hp0 r hr st.st) (hp1 r hr st.st)
        (fun x => -eFun r st.st x) M hM.le hlip_e θ hθ hθM
      refine hmom.trans_eq ?_
      dsimp [roundVar]
      rw [mul_assoc]
  have hunion_out : ∀ out : AugState State,
      (if threshold ≤ |out.rawAcc| then (1 : ℝ) else 0) ≤
        (if out.anyBad then (1 : ℝ) else 0) +
          (if !out.anyBad ∧ threshold ≤ |out.rawAcc| then (1 : ℝ) else 0) := by
    intro out
    cases out.anyBad <;> by_cases hth : threshold ≤ |out.rawAcc| <;> simp [hth]
  have hmain := roundExpectation_le_of_le augProbs augSt _ _ R hAug_probs0 hAug_probs1
    hunion_out R 0 (zero_add R).le ⟨s₀, 0, 0, 0, false⟩
  rw [roundExpectation_add] at hmain
  have hgap := hgap_inv R 0 (zero_add R) ⟨s₀, 0, 0, 0, false⟩ (by simp)
  linarith

end FullLemma4_0

end MultiRoundFreedman
