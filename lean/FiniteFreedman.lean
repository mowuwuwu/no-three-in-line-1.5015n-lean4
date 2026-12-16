import BernoulliVariance
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace FiniteFreedman

variable {Branch State : Type*} [Fintype Branch]

/-- The mean of a function under a finite law given by its point masses. -/
noncomputable def mean (weight f : Branch → ℝ) : ℝ :=
  ∑ b, weight b * f b

theorem mean_mul_const (weight f : Branch → ℝ) (c : ℝ) :
    mean weight (fun b => f b * c) = mean weight f * c := by
  simp only [mean, Finset.sum_mul, mul_assoc]

/-- For `|θ * jump| ≤ 1` the quadratic remainder of the exponential
bounds the conditional moment-generating function of a centered jump. -/
theorem mean_exp_le (weight jump : Branch → ℝ) (θ : ℝ)
    (hnonneg : ∀ b, 0 ≤ weight b) (hnorm : ∑ b, weight b = 1)
    (hcenter : mean weight jump = 0) (hsmall : ∀ b, |θ * jump b| ≤ 1) :
    mean weight (fun b => Real.exp (θ * jump b)) ≤
      Real.exp (θ ^ 2 * mean weight (fun b => jump b ^ 2)) := by
  have hpoint b : Real.exp (θ * jump b) ≤ 1 + θ * jump b + θ ^ 2 * jump b ^ 2 := by
    have h := (le_abs_self (Real.exp (θ * jump b) - 1 - θ * jump b)).trans
      (Real.abs_exp_sub_one_sub_id_le (hsmall b))
    rw [mul_pow] at h
    linarith
  calc
    _ ≤ mean weight (fun b => 1 + θ * jump b + θ ^ 2 * jump b ^ 2) :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpoint b) (hnonneg b)
    _ = 1 + θ ^ 2 * mean weight (fun b => jump b ^ 2) := by
      unfold mean at hcenter ⊢
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp_rw [mul_one, mul_left_comm (weight _) θ, mul_left_comm (weight _) (θ ^ 2)]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hnorm, hcenter]
      ring
    _ ≤ _ := by linarith [Real.add_one_le_exp (θ ^ 2 * mean weight (fun b => jump b ^ 2))]

/-- The exponential potential loses no more than the predictable variance
correction in a single conditional expectation. -/
theorem exp_potential_step (weight jump : Branch → ℝ) (θ x w v : ℝ)
    (hnonneg : ∀ b, 0 ≤ weight b) (hnorm : ∑ b, weight b = 1)
    (hcenter : mean weight jump = 0) (hsmall : ∀ b, |θ * jump b| ≤ 1)
    (hvariance : mean weight (fun b => jump b ^ 2) ≤ v) :
    mean weight (fun b => Real.exp (θ * (x + jump b) - θ ^ 2 * (w + v))) ≤
      Real.exp (θ * x - θ ^ 2 * w) := by
  calc
    _ = mean weight (fun b => Real.exp (θ * jump b)) *
        Real.exp (θ * x - θ ^ 2 * w - θ ^ 2 * v) := by
      rw [← mean_mul_const]
      apply Finset.sum_congr rfl
      intro b _
      dsimp only
      rw [← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (θ ^ 2 * v) * Real.exp (θ * x - θ ^ 2 * w - θ ^ 2 * v) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply (mean_exp_le weight jump θ hnonneg hnorm hcenter hsmall).trans
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvariance (sq_nonneg θ))
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Probability of encountering `hit` within `n` transitions, including
the current state. Both the child state and its probability may depend on
time and the current state, which may carry the full revealed history. -/
noncomputable def hittingProbability (weight : ℕ → State → Branch → ℝ)
    (next : ℕ → State → Branch → State) (hit : ℕ → State → Prop) :
    ℕ → ℕ → State → ℝ := by
  classical
  exact fun n => Nat.rec (fun t s => if hit t s then 1 else 0)
    (fun _ prev t s => if hit t s then 1 else
      mean (weight t s) (fun b => prev (t + 1) (next t s b))) n

open scoped Classical in
theorem hittingProbability_zero (weight : ℕ → State → Branch → ℝ)
    (next : ℕ → State → Branch → State) (hit : ℕ → State → Prop) (t : ℕ) (s : State) :
    hittingProbability weight next hit 0 t s = (if hit t s then 1 else 0) := by
  classical
  rfl

open scoped Classical in
theorem hittingProbability_succ (weight : ℕ → State → Branch → ℝ)
    (next : ℕ → State → Branch → State) (hit : ℕ → State → Prop)
    (n t : ℕ) (s : State) :
    hittingProbability weight next hit (n + 1) t s = (if hit t s then 1 else
      mean (weight t s) (fun b => hittingProbability weight next hit n (t + 1) (next t s b))) := by
  classical
  rfl

theorem hittingProbability_nonneg (weight : ℕ → State → Branch → ℝ)
    (next : ℕ → State → Branch → State) (hit : ℕ → State → Prop) (N : ℕ)
    (hnonneg : ∀ t < N, ∀ s b, 0 ≤ weight t s b)
    (n t : ℕ) (s : State) (horizon : t + n ≤ N) :
    0 ≤ hittingProbability weight next hit n t s := by
  classical
  induction n generalizing t s with
  | zero => rw [hittingProbability_zero]; split_ifs <;> norm_num
  | succ n ih =>
    rw [hittingProbability_succ]
    split_ifs
    · exact zero_le_one
    · apply Finset.sum_nonneg
      intro b _
      exact mul_nonneg (hnonneg t (by omega) s b) (ih (t + 1) (next t s b) (by omega))

/-- Union bound for two events occurring at possibly different times. -/
theorem hittingProbability_or_le (weight : ℕ → State → Branch → ℝ)
    (next : ℕ → State → Branch → State) (hit₁ hit₂ : ℕ → State → Prop) (N : ℕ)
    (hnonneg : ∀ t < N, ∀ s b, 0 ≤ weight t s b)
    (n t : ℕ) (s : State) (horizon : t + n ≤ N) :
    hittingProbability weight next (fun k x => hit₁ k x ∨ hit₂ k x) n t s ≤
      hittingProbability weight next hit₁ n t s + hittingProbability weight next hit₂ n t s := by
  classical
  induction n generalizing t s with
  | zero =>
    by_cases h₁ : hit₁ t s <;> by_cases h₂ : hit₂ t s <;>
      simp [hittingProbability_zero, h₁, h₂]
  | succ n ih =>
    have hone (hit : ℕ → State → Prop) (h : hit t s) :
        hittingProbability weight next hit (n + 1) t s = 1 := by
      simp [hittingProbability_succ, h]
    by_cases h₁ : hit₁ t s
    · rw [hone _ (Or.inl h₁), hone _ h₁]
      exact le_add_of_nonneg_right
        (hittingProbability_nonneg weight next hit₂ N hnonneg (n + 1) t s horizon)
    by_cases h₂ : hit₂ t s
    · rw [hone _ (Or.inr h₂), hone _ h₂]
      exact le_add_of_nonneg_left
        (hittingProbability_nonneg weight next hit₁ N hnonneg (n + 1) t s horizon)
    simp only [hittingProbability_succ, h₁, h₂, or_self, ite_false, mean, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ih (t + 1) (next t s b) (by omega))
      (hnonneg t (by omega) s b)

/-- Finite maximal inequality for a nonnegative supermartingale potential. -/
theorem hittingProbability_mul_le (weight : ℕ → State → Branch → ℝ)
    (next : ℕ → State → Branch → State) (hit : ℕ → State → Prop)
    (potential : ℕ → State → ℝ) (c : ℝ) (N : ℕ)
    (hnonneg : ∀ t < N, ∀ s b, 0 ≤ weight t s b) (hpotential : ∀ t s, 0 ≤ potential t s)
    (hhit : ∀ t s, hit t s → c ≤ potential t s)
    (hstep : ∀ t < N, ∀ s,
      mean (weight t s) (fun b => potential (t + 1) (next t s b)) ≤ potential t s)
    (n t : ℕ) (s : State) (horizon : t + n ≤ N) :
    hittingProbability weight next hit n t s * c ≤ potential t s := by
  classical
  induction n generalizing t s with
  | zero =>
    rw [hittingProbability_zero]
    split_ifs with h
    · simpa only [one_mul] using hhit t s h
    · simpa only [zero_mul] using hpotential t s
  | succ n ih =>
    rw [hittingProbability_succ]
    split_ifs with h
    · simpa only [one_mul] using hhit t s h
    · rw [← mean_mul_const]
      have ht : t < N := by omega
      apply le_trans _ (hstep t ht s)
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
        (ih (t + 1) (next t s b) (by omega)) (hnonneg t ht s b)

/-- An edge adds a centered bounded increment to `value`, and its conditional
second moment is bounded by the predictable increase of `variation`. -/
structure BoundedProcess (weight : ℕ → State → Branch → ℝ)
    (next : ℕ → State → Branch → State) (value variation : ℕ → State → ℝ)
    (N : ℕ) (M : ℝ) : Prop where
  nonneg : ∀ t < N, ∀ s b, 0 ≤ weight t s b
  norm : ∀ t < N, ∀ s, (∑ b, weight t s b) = 1
  centered : ∀ t < N, ∀ s,
    mean (weight t s) (fun b => value (t + 1) (next t s b) - value t s) = 0
  jump : ∀ t < N, ∀ s b, |value (t + 1) (next t s b) - value t s| ≤ M
  variance : ∀ t < N, ∀ s, ∃ v,
    (∀ b, variation (t + 1) (next t s b) = variation t s + v) ∧
    mean (weight t s) (fun b => (value (t + 1) (next t s b) - value t s) ^ 2) ≤ v

/-- First crossing of `threshold` while the predictable variation is at most `V`,
for any nonnegative exponential parameter satisfying `θ * M ≤ 1`. -/
theorem freedman_parametric {weight : ℕ → State → Branch → ℝ}
    {next : ℕ → State → Branch → State} {value variation : ℕ → State → ℝ}
    {N : ℕ} {M : ℝ} (proc : BoundedProcess weight next value variation N M)
    {s : State} (hvalue : value 0 s = 0) (hvariation : variation 0 s = 0)
    (threshold V θ : ℝ) (hθ : 0 ≤ θ) (hθM : θ * M ≤ 1) :
    hittingProbability weight next (fun t x => threshold ≤ value t x ∧ variation t x ≤ V) N 0 s ≤
      Real.exp (-(θ * threshold) + θ ^ 2 * V) := by
  let potential t x := Real.exp (θ * value t x - θ ^ 2 * variation t x)
  have hstep t (ht : t < N) x :
      mean (weight t x) (fun b => potential (t + 1) (next t x b)) ≤ potential t x := by
    obtain ⟨v, hvar, hsecond⟩ := proc.variance t ht x
    let jump b := value (t + 1) (next t x b) - value t x
    have hsmall b : |θ * jump b| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hθ]
      exact (mul_le_mul_of_nonneg_left (proc.jump t ht x b) hθ).trans hθM
    have h := exp_potential_step (weight t x) jump θ (value t x) (variation t x) v
      (proc.nonneg t ht x) (proc.norm t ht x) (proc.centered t ht x) hsmall hsecond
    have hjump b : value t x + jump b = value (t + 1) (next t x b) := by
      dsimp only [jump]
      ring
    simpa only [potential, hjump, hvar] using h
  have hhit t x (hh : threshold ≤ value t x ∧ variation t x ≤ V) :
      Real.exp (θ * threshold - θ ^ 2 * V) ≤ potential t x := by
    apply Real.exp_le_exp.mpr
    exact sub_le_sub (mul_le_mul_of_nonneg_left hh.1 hθ)
      (mul_le_mul_of_nonneg_left hh.2 (sq_nonneg θ))
  have h := hittingProbability_mul_le weight next _ potential _ N proc.nonneg
      (fun t x => (Real.exp_pos _).le) hhit hstep N 0 s (by simp)
  dsimp only [potential] at h
  rw [hvalue, hvariation, mul_zero, mul_zero, sub_zero, Real.exp_zero] at h
  refine ((le_div_iff₀ (Real.exp_pos (θ * threshold - θ ^ 2 * V))).mpr h).trans ?_
  apply le_of_eq
  rw [one_div, ← Real.exp_neg]
  congr 1
  ring

/-- For positive `threshold`, `V`, and `M`, the parameter-free bound has the usual
Freedman exponent up to a universal factor of four. -/
theorem freedman {weight : ℕ → State → Branch → ℝ}
    {next : ℕ → State → Branch → State} {value variation : ℕ → State → ℝ}
    {N : ℕ} {M : ℝ} (proc : BoundedProcess weight next value variation N M)
    {s : State} (hvalue : value 0 s = 0) (hvariation : variation 0 s = 0)
    {threshold V : ℝ} (hthreshold : 0 < threshold) (hV : 0 < V) (hM : 0 < M) :
    hittingProbability weight next (fun t x => threshold ≤ value t x ∧ variation t x ≤ V) N 0 s ≤
      Real.exp (-(min (threshold ^ 2 / V) (threshold / M)) / 4) := by
  let θ := min (threshold / (2 * V)) (1 / M)
  have hθ : 0 ≤ θ := le_min (by positivity) (by positivity)
  have hθM : θ * M ≤ 1 := by
    calc
      _ ≤ (1 / M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = _ := div_mul_cancel₀ 1 hM.ne'
  apply (freedman_parametric proc hvalue hvariation threshold V θ hθ hθM).trans
  apply Real.exp_le_exp.mpr
  by_cases h : threshold / (2 * V) ≤ 1 / M
  · have hcalc : -(threshold / (2 * V) * threshold) + (threshold / (2 * V)) ^ 2 * V = -(threshold ^ 2 / V) / 4 := by
      field_simp
      ring
    rw [show θ = threshold / (2 * V) from min_eq_left h, hcalc]
    linarith [min_le_left (threshold ^ 2 / V) (threshold / M)]
  · have hh : θ ≤ threshold / (2 * V) := min_le_left _ _
    have hV' : 0 < 2 * V := by positivity
    have hsq : θ ^ 2 * V ≤ θ * threshold / 2 := by
      have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hV').mp hh) hθ
      nlinarith only [hmul]
    have hprod : θ * threshold = threshold / M := by
      rw [show θ = 1 / M from min_eq_right (le_of_not_ge h), div_mul_eq_mul_div, one_mul]
    linarith [min_le_right (threshold ^ 2 / V) (threshold / M), show 0 ≤ threshold / M by positivity]

/-- Reversing the martingale preserves each jump's absolute value and each
conditional second moment. -/
theorem boundedProcess_neg {weight : ℕ → State → Branch → ℝ}
    {next : ℕ → State → Branch → State} {value variation : ℕ → State → ℝ}
    {N : ℕ} {M : ℝ} (proc : BoundedProcess weight next value variation N M) :
    BoundedProcess weight next (fun t s => -value t s) variation N M := by
  have hneg t s b : -value (t + 1) (next t s b) - -value t s =
      -(value (t + 1) (next t s b) - value t s) := by ring
  refine ⟨proc.nonneg, proc.norm, ?_, ?_, ?_⟩
  · intro t ht s
    simp only [hneg, mean, mul_neg, Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr (proc.centered t ht s)
  · intro t ht s b
    simpa only [hneg, abs_neg] using proc.jump t ht s b
  · intro t ht s
    simpa only [hneg, neg_sq] using proc.variance t ht s

/-- Two-sided finite Freedman inequality, with the same variance budget for
each tail and a factor of two for the union of the crossings. -/
theorem freedman_two_sided {weight : ℕ → State → Branch → ℝ}
    {next : ℕ → State → Branch → State} {value variation : ℕ → State → ℝ}
    {N : ℕ} {M : ℝ} (proc : BoundedProcess weight next value variation N M)
    {s : State} (hvalue : value 0 s = 0) (hvariation : variation 0 s = 0)
    {threshold V : ℝ} (hthreshold : 0 < threshold) (hV : 0 < V) (hM : 0 < M) :
    hittingProbability weight next
      (fun t x => (threshold ≤ value t x ∧ variation t x ≤ V) ∨
        (threshold ≤ -value t x ∧ variation t x ≤ V)) N 0 s ≤
      2 * Real.exp (-(min (threshold ^ 2 / V) (threshold / M)) / 4) := by
  apply (hittingProbability_or_le weight next _ _ N proc.nonneg N 0 s (by simp)).trans
  have h₁ := freedman proc hvalue hvariation hthreshold hV hM
  have h₂ := freedman (boundedProcess_neg proc) (show -value 0 s = 0 by simp [hvalue])
    hvariation hthreshold hV hM
  linarith only [h₁, h₂]

variable {Coordinate : Type*} [Fintype Coordinate] [DecidableEq Coordinate]

/-- The Bernoulli kernel gives a bounded process whenever the state transition
adds the prescribed stopped increment and its predictable variance. The law,
revealed coordinates, and active flag may all depend on the past state. -/
theorem boundedProcess_prefixBernoulli
    (probability : ℕ → State → Coordinate → ℝ)
    (revealed : ℕ → State → Finset Coordinate) (assignment : ℕ → State → Coordinate → Bool)
    (coordinate : ℕ → State → Coordinate) (active : ℕ → State → Bool)
    (gap : ℕ → State → ℝ) (next : ℕ → State → (Coordinate → Bool) → State)
    (value variation : ℕ → State → ℝ) (N : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hprob₀ : ∀ t < N, ∀ s i, 0 ≤ probability t s i)
    (hprob₁ : ∀ t < N, ∀ s i, probability t s i ≤ 1)
    (hfresh : ∀ t < N, ∀ s, coordinate t s ∉ revealed t s)
    (hgap : ∀ t < N, ∀ s, |gap t s| ≤ M)
    (hvalue : ∀ t < N, ∀ s x, value (t + 1) (next t s x) = value t s +
      BernoulliVariance.increment (active t s) (probability t s (coordinate t s)) (gap t s)
        (x (coordinate t s)))
    (hvariation : ∀ t < N, ∀ s x, variation (t + 1) (next t s x) = variation t s +
      if active t s then probability t s (coordinate t s) *
        (1 - probability t s (coordinate t s)) * (gap t s) ^ 2 else 0) :
    BoundedProcess (fun t s => PrefixBernoulli.kernel (probability t s) (revealed t s) (assignment t s))
      next value variation N M := by
  have hincrement t (ht : t < N) s x : value (t + 1) (next t s x) - value t s =
      BernoulliVariance.increment (active t s) (probability t s (coordinate t s)) (gap t s)
        (x (coordinate t s)) := by
    rw [hvalue t ht s x]
    ring
  have hmoments t (ht : t < N) s := BernoulliVariance.conditional_moments
    (probability t s) (revealed t s) (assignment t s) (coordinate t s) (hfresh t ht s)
    (active t s) (gap t s)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht s x
    exact PrefixBernoulli.kernel_nonneg _ _ _ x (hprob₀ t ht s) (hprob₁ t ht s)
  · intro t _ s
    exact PrefixBernoulli.kernel_sum (probability t s) (revealed t s) (assignment t s)
  · intro t ht s
    simpa only [mean, hincrement t ht] using (hmoments t ht s).1
  · intro t ht s x
    rw [hincrement t ht s x]
    unfold BernoulliVariance.increment
    split_ifs
    · rw [abs_mul]
      have hbit : |PrefixBernoulli.bit (x (coordinate t s)) - probability t s (coordinate t s)| ≤ 1 := by
        have h0 := hprob₀ t ht s (coordinate t s)
        have h1 := hprob₁ t ht s (coordinate t s)
        cases x (coordinate t s)
        · simpa [PrefixBernoulli.bit, abs_of_nonneg h0] using h1
        · simpa [PrefixBernoulli.bit, abs_of_nonneg (sub_nonneg.mpr h1)] using
            (show 1 - probability t s (coordinate t s) ≤ 1 by linarith)
      exact (mul_le_of_le_one_left (abs_nonneg _) hbit).trans (hgap t ht s)
    · simpa using hM
  · intro t ht s
    refine ⟨_, hvariation t ht s, ?_⟩
    simpa only [mean, hincrement t ht] using (hmoments t ht s).2.le

end FiniteFreedman
