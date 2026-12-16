import SubPoissonDominance
import GridCodegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Propositions 4.2 and 4.3: Moment and probability closures via multi-round
sub-Poisson upper dominance (`SubPoissonDominance`), codegree sum bounds
(`GridCodegreeSum`), and primitive line hitting bounds (`PrimitiveLineHitting`). -/

open GridLineSupports RawNibbleProcess RawNibbleLaw RawNibbleOverlap
open PrimitiveLineDivisors PrimitiveLineHarmonic PrimitiveLineHitting
open SubPoissonDominance GridCodegreeSum GridCodegreeGrouping
open scoped BigOperators

namespace SubPoissonMomentClosures

section ReachabilityAndRawSet

theorem expectationFrom_le_of_le (sc : Schedule) (f g : State → ℝ) (n t : ℕ) (s : State)
    (hinc : ∀ r, t ≤ r → r < t + n → 0 ≤ sc.increment r)
    (hshort : ∀ r, t ≤ r → r < t + n → ∀ v, 0 ≤ sc.shortSurvival r v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hfg : ∀ out, f out ≤ g out) :
    expectationFrom sc f n t s ≤ expectationFrom sc g n t s := by
  induction n generalizing t s with
  | zero => exact hfg s
  | succ n ih =>
    unfold expectationFrom
    refine Finset.sum_le_sum fun bits _ => ?_
    have hlaw : 0 ≤ roundLaw sc t s bits :=
      roundLaw_nonneg sc t s bits (hinc t (le_refl t) (by omega))
        (hshort t (le_refl t) (by omega)) hlong
    have hlong' : ∀ v, 0 ≤ (transition sc t s bits).longSurvival v :=
      transition_longSurvival_nonneg sc t s hlong bits
    refine mul_le_mul_of_nonneg_left (ih (t + 1) (transition sc t s bits)
      (fun r hr1 hr2 => hinc r (by omega) (by omega))
      (fun r hr1 hr2 => hshort r (by omega) (by omega)) hlong') hlaw

theorem expectationFrom_add (sc : Schedule) (f g : State → ℝ) (n t : ℕ) (s : State) :
    expectationFrom sc (fun out => f out + g out) n t s =
      expectationFrom sc f n t s + expectationFrom sc g n t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    simp only [expectationFrom, ih, mul_add, Finset.sum_add_distrib]

theorem expectationFrom_const_mul (sc : Schedule) (c : ℝ) (f : State → ℝ) (n t : ℕ) (s : State) :
    expectationFrom sc (fun out => c * f out) n t s =
      c * expectationFrom sc f n t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    simp only [expectationFrom, ih]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun bits _ => by ring

theorem expectationFrom_sum {α : Type*} (sc : Schedule) (S : Finset α)
    (f : α → State → ℝ) (n t : ℕ) (s : State) :
    expectationFrom sc (fun out => ∑ a ∈ S, f a out) n t s =
      ∑ a ∈ S, expectationFrom sc (f a) n t s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∀ n t s, expectationFrom sc (fun _ => (0 : ℝ)) n t s = 0 := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro t s
        simp only [expectationFrom, ih, mul_zero, Finset.sum_const_zero]
    simp [h0]
  | @insert a S ha ih =>
    have hfun : (fun out => ∑ b ∈ insert a S, f b out) =
        fun out => f a out + ∑ b ∈ S, f b out := by
      funext out
      exact Finset.sum_insert ha
    rw [hfun, expectationFrom_add, ih, Finset.sum_insert ha]

theorem reachable_arrival_bounds (sc : Schedule) :
    ∀ n t : ℕ, ∀ s out : State, Reachable sc n t s out →
      (∀ u ∈ s.raw, 1 ≤ s.arrival u ∧ s.arrival u ≤ t) →
      ∀ u ∈ out.raw, 1 ≤ out.arrival u ∧ out.arrival u ≤ t + n := by
  intro n
  induction n with
  | zero =>
    intro t s out hreach hs u hu
    change out = s at hreach
    subst hreach
    simpa using hs u hu
  | succ n ih =>
    intro t s out hreach hs u hu
    rcases hreach with ⟨bits, _, hnext⟩
    have htrans : ∀ w ∈ (transition sc t s bits).raw,
        1 ≤ (transition sc t s bits).arrival w ∧ (transition sc t s bits).arrival w ≤ t + 1 := by
      intro w hw
      change w ∈ s.raw ∪ drawn sc t s (liftBits sc.grid bits) at hw
      rcases Finset.mem_union.mp hw with hraw | hdraw
      · change 1 ≤ (advance sc t s (liftBits sc.grid bits)).arrival w ∧
            (advance sc t s (liftBits sc.grid bits)).arrival w ≤ t + 1
        rw [advance_arrival_of_raw sc t s (liftBits sc.grid bits) hraw]
        exact ⟨(hs w hraw).1, (hs w hraw).2.trans (Nat.le_succ t)⟩
      · change 1 ≤ (advance sc t s (liftBits sc.grid bits)).arrival w ∧
            (advance sc t s (liftBits sc.grid bits)).arrival w ≤ t + 1
        rw [advance_arrival_of_drawn sc t s (liftBits sc.grid bits) hdraw]
        exact ⟨Nat.succ_pos t, le_rfl⟩
    have hres := ih (t + 1) (transition sc t s bits) out hnext htrans u hu
    simpa [Nat.add_assoc, Nat.add_comm 1 n] using hres

theorem reachable_longSurvival_nonneg (sc : Schedule) :
    ∀ n t : ℕ, ∀ s out : State, Reachable sc n t s out →
      (∀ v, 0 ≤ s.longSurvival v) →
      ∀ v, 0 ≤ out.longSurvival v := by
  intro n
  induction n with
  | zero =>
    intro t s out hreach hs v
    change out = s at hreach
    subst hreach
    exact hs v
  | succ n ih =>
    intro t s out hreach hs v
    rcases hreach with ⟨bits, _, hnext⟩
    have hlong' : ∀ w, 0 ≤ (transition sc t s bits).longSurvival w :=
      transition_longSurvival_nonneg sc t s hs bits
    exact ih (t + 1) (transition sc t s bits) out hnext hlong' v

theorem expectationFrom_congr_reachable (sc : Schedule) (f g : State → ℝ) (n t : ℕ) (s : State)
    (hinc : ∀ r, t ≤ r → r < t + n → 0 ≤ sc.increment r)
    (hshort : ∀ r, t ≤ r → r < t + n → ∀ v, 0 ≤ sc.shortSurvival r v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hfg : ∀ out, Reachable sc n t s out → f out = g out) :
    expectationFrom sc f n t s = expectationFrom sc g n t s := by
  induction n generalizing t s with
  | zero => exact hfg s rfl
  | succ n ih =>
    unfold expectationFrom
    refine Finset.sum_congr rfl fun bits _ => ?_
    have hlaw : 0 ≤ roundLaw sc t s bits :=
      roundLaw_nonneg sc t s bits (hinc t (le_refl t) (by omega))
        (hshort t (le_refl t) (by omega)) hlong
    by_cases hpos : 0 < roundLaw sc t s bits
    · congr 1
      exact ih (t + 1) (transition sc t s bits)
        (fun r hr1 hr2 => hinc r (by omega) (by omega))
        (fun r hr1 hr2 => hshort r (by omega) (by omega))
        (transition_longSurvival_nonneg sc t s hlong bits)
        fun out hreach => hfg out ⟨bits, hpos, hreach⟩
    · have hzero : roundLaw sc t s bits = 0 := le_antisymm (not_lt.mp hpos) hlaw
      simp [hzero]

open scoped Classical in
/-- Sub-Poisson dominance over all arrival round assignments for `T ⊆ out.raw`,
with `hcap` and `hoverlap` restricted to `Reachable` states from `(0, initial)`. -/
theorem dominance_raw_set_le_reachable (sc : Schedule) (q : ℕ) (T U : Finset Point)
    (active : ℕ → State → Prop) (C0 : ℝ) (E_bound : ℕ → ℝ)
    (hdisj : Disjoint T U)
    (hC0 : 0 < C0) (hside : 0 < sc.side)
    (hinc : ∀ r < q, 0 ≤ sc.increment r)
    (hshort : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshortCap : ∀ r < q, ∀ u ∈ T, C0⁻¹ ≤ sc.shortSurvival r u)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (hoverlap : ∀ roundOf : Point → ℕ, (∀ u ∈ T, roundOf u < q) →
      ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
        roundOverlapCost sc r s (takeAt T roundOf r) (openAt T U roundOf (r + 1)) ≤ E_bound r) :
    expectationFrom sc (fun out =>
        if active q out ∧ T ⊆ out.raw ∧
            (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
        then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) q 0 initial ≤
      ((C0 * (∑ r ∈ Finset.range q, sc.increment r) / sc.side) ^ T.card) *
        Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
  let S : Finset (T → Finset.range q) := Finset.univ
  let roundOfFun : (T → Finset.range q) → (Point → ℕ) := fun f u =>
    if hu : u ∈ T then (f ⟨u, hu⟩).val else 0
  have hrounds : ∀ f : T → Finset.range q, ∀ u ∈ T, roundOfFun f u < q := by
    intro f u hu
    dsimp only [roundOfFun]
    split_ifs
    exact Finset.mem_range.mp (f ⟨u, hu⟩).2
  have hterm_nonneg_of_reach : ∀ out : State, Reachable sc q 0 initial out →
      ∀ f : T → Finset.range q,
        0 ≤ (if active q out ∧
            (∀ u ∈ T, u ∈ out.raw ∧ out.arrival u = roundOfFun f u + 1) ∧
            (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
          then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) := by
    intro out hreach f
    have hlong_out := reachable_longSurvival_nonneg sc q 0 initial out hreach
      (fun _ => zero_le_one)
    split_ifs
    · exact Finset.prod_nonneg fun x _ => inv_nonneg.mpr (hlong_out x)
    · exact le_rfl
  have hpoint : ∀ out : State, Reachable sc q 0 initial out →
      (if active q out ∧ T ⊆ out.raw ∧
          (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
       then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) ≤
      ∑ f ∈ S,
        (if active q out ∧
            (∀ u ∈ T, u ∈ out.raw ∧ out.arrival u = roundOfFun f u + 1) ∧
            (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
         then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) := by
    intro out hreach
    have harr := reachable_arrival_bounds sc q 0 initial out hreach
      (fun u hu => by simp [initial] at hu)
    split_ifs with hcond
    · let f₀ : T → Finset.range q := fun u =>
        ⟨out.arrival u.1 - 1, Finset.mem_range.mpr (by
          have ha := harr u.1 (hcond.2.1 u.2)
          omega)⟩
      have hf₀_match : active q out ∧
          (∀ u ∈ T, u ∈ out.raw ∧ out.arrival u = roundOfFun f₀ u + 1) ∧
          (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x) := by
        refine ⟨hcond.1, fun u hu => ⟨hcond.2.1 hu, ?_⟩, hcond.2.2⟩
        have hEq : roundOfFun f₀ u = (f₀ ⟨u, hu⟩).val := by
          dsimp only [roundOfFun]
          split_ifs
          rfl
        rw [hEq]
        have ha := harr u (hcond.2.1 hu)
        dsimp [f₀]
        omega
      have hf₀_le := Finset.single_le_sum (fun f _ => hterm_nonneg_of_reach out hreach f)
        (Finset.mem_univ f₀)
      have hf₀_val :
          (if active q out ∧
              (∀ u ∈ T, u ∈ out.raw ∧ out.arrival u = roundOfFun f₀ u + 1) ∧
              (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
           then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) =
            ∏ x ∈ U, (out.longSurvival x)⁻¹ := by
        split_ifs
        rfl
      exact hf₀_val.symm.trans_le hf₀_le
    · exact Finset.sum_nonneg fun f _ => hterm_nonneg_of_reach out hreach f
  let rhsFn : State → ℝ := fun out =>
    ∑ f ∈ S,
      if active q out ∧
          (∀ u ∈ T, u ∈ out.raw ∧ out.arrival u = roundOfFun f u + 1) ∧
          (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
      then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0
  have hreach_lhs :
      expectationFrom sc (fun out =>
          if active q out ∧ T ⊆ out.raw ∧
              (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
          then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) q 0 initial =
        expectationFrom sc (fun out =>
          if Reachable sc q 0 initial out then
            if active q out ∧ T ⊆ out.raw ∧
                (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
            then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0
          else 0) q 0 initial := by
    refine expectationFrom_congr_reachable sc _ _ q 0 initial
      (fun r _ hr => hinc r (by omega))
      (fun r _ hr v => (hshort r (by omega) v).le)
      (fun _ => zero_le_one) fun out hreach => ?_
    simp [hreach]
  have hreach_rhs :
      expectationFrom sc rhsFn q 0 initial =
        expectationFrom sc (fun out => if Reachable sc q 0 initial out then rhsFn out else 0)
          q 0 initial := by
    refine expectationFrom_congr_reachable sc _ _ q 0 initial
      (fun r _ hr => hinc r (by omega))
      (fun r _ hr v => (hshort r (by omega) v).le)
      (fun _ => zero_le_one) fun out hreach => ?_
    simp [hreach]
  have hle_reach :
      expectationFrom sc (fun out =>
          if active q out ∧ T ⊆ out.raw ∧
              (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
          then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) q 0 initial ≤
        expectationFrom sc rhsFn q 0 initial := by
    rw [hreach_lhs, hreach_rhs]
    refine expectationFrom_le_of_le sc _ _ q 0 initial
      (fun r _ hr => hinc r (by omega))
      (fun r _ hr v => (hshort r (by omega) v).le)
      (fun _ => zero_le_one) ?_
    intro out
    by_cases hr : Reachable sc q 0 initial out
    · dsimp only [rhsFn]
      simpa [hr] using hpoint out hr
    · simp [hr]
  refine hle_reach.trans ?_
  rw [show expectationFrom sc rhsFn q 0 initial =
      ∑ f ∈ S, expectationFrom sc (fun out =>
        if active q out ∧
            (∀ u ∈ T, u ∈ out.raw ∧ out.arrival u = roundOfFun f u + 1) ∧
            (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
        then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) q 0 initial
    from expectationFrom_sum sc S _ q 0 initial]
  have hdom_each : ∀ f ∈ S,
      expectationFrom sc (fun out =>
        if active q out ∧
            (∀ u ∈ T, u ∈ out.raw ∧ out.arrival u = roundOfFun f u + 1) ∧
            (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
        then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) q 0 initial ≤
      (∏ u ∈ T, C0 * sc.increment (roundOfFun f u) / sc.side) *
        Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
    intro f _
    exact dominance_expectation_le_reachable sc q T U (roundOfFun f) active C0 E_bound hdisj
      (hrounds f) hC0 hside hinc hshort (fun u hu => hshortCap _ (hrounds f u hu) u hu)
      hactive_mono hcap (hoverlap (roundOfFun f) (hrounds f))
  refine (Finset.sum_le_sum hdom_each).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  let g : Finset.range q → ℝ := fun r => C0 * sc.increment r.1 / sc.side
  have hsum_prod :
      (∑ f : T → Finset.range q, ∏ u : T, g (f u)) =
        ∏ _u : T, ∑ r : Finset.range q, g r :=
    (Fintype.prod_sum (fun (_ : T) (r : Finset.range q) => g r)).symm
  have hLHS_eq :
      (∑ f ∈ S, ∏ u ∈ T, C0 * sc.increment (roundOfFun f u) / sc.side) =
        ∑ f : T → Finset.range q, ∏ u : T, g (f u) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.prod_coe_sort T (fun u => C0 * sc.increment (roundOfFun f u) / sc.side)]
    refine Finset.prod_congr rfl fun u _ => ?_
    dsimp only [g, roundOfFun]
    split_ifs with h
    · rfl
    · exact absurd u.2 h
  have hRHS_eq :
      (∏ _u : T, ∑ r : Finset.range q, g r) =
        (C0 * (∑ r ∈ Finset.range q, sc.increment r) / sc.side) ^ T.card := by
    have hrsum : (∑ r : Finset.range q, g r) =
        C0 * (∑ r ∈ Finset.range q, sc.increment r) / sc.side := by
      have h1 : (∑ r : Finset.range q, g r) =
          ∑ r ∈ Finset.range q, C0 * sc.increment r / sc.side := by
        rw [Finset.sum_coe_sort (Finset.range q) (fun r => C0 * sc.increment r / sc.side)]
      rw [h1]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hrsum, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [hLHS_eq, hsum_prod, hRHS_eq]

open scoped Classical in
/-- Unconditional sub-Poisson dominance over all arrival round assignments for `T ⊆ out.raw`. -/
theorem dominance_raw_set_le (sc : Schedule) (q : ℕ) (T U : Finset Point)
    (active : ℕ → State → Prop) (C0 : ℝ) (E_bound : ℕ → ℝ)
    (hdisj : Disjoint T U)
    (hC0 : 0 < C0) (hside : 0 < sc.side)
    (hinc : ∀ r < q, 0 ≤ sc.increment r)
    (hshort : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshortCap : ∀ r < q, ∀ u ∈ T, C0⁻¹ ≤ sc.shortSurvival r u)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, active r s → ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (hoverlap : ∀ roundOf : Point → ℕ, (∀ u ∈ T, roundOf u < q) →
      ∀ r < q, ∀ s, active r s →
        roundOverlapCost sc r s (takeAt T roundOf r) (openAt T U roundOf (r + 1)) ≤ E_bound r) :
    expectationFrom sc (fun out =>
        if active q out ∧ T ⊆ out.raw ∧
            (∀ x ∈ U, OpenFlipWitness.IsOpen (out.raw : Set Point) x)
        then ∏ x ∈ U, (out.longSurvival x)⁻¹ else 0) q 0 initial ≤
      ((C0 * (∑ r ∈ Finset.range q, sc.increment r) / sc.side) ^ T.card) *
        Real.exp (∑ j ∈ Finset.range q, E_bound j) :=
  dominance_raw_set_le_reachable sc q T U active C0 E_bound hdisj hC0 hside hinc hshort hshortCap
    hactive_mono (fun r hr s _ hact => hcap r hr s hact)
    (fun roundOf hround r hr s _ hact => hoverlap roundOf hround r hr s hact)

end ReachabilityAndRawSet

section MomentClosures

open scoped Classical in
/-- Proposition 4.3 (G2 / raw-ball k-th moment closure):
For any finite candidate set B and any exponent k, the k-th moment of `|(out.raw ∩ B)|`
on `active q out` is bounded by `(k + μ)^k * exp(E_tot)`, where `μ = C0 * Δ_q * B.card / side`. -/
theorem raw_set_moment_le (sc : Schedule) (q : ℕ) (B : Finset Point)
    (active : ℕ → State → Prop) (C0 : ℝ) (E_bound : ℕ → ℝ)
    (hC0 : 0 < C0) (hside : 0 < sc.side)
    (hinc : ∀ r < q, 0 ≤ sc.increment r)
    (hshort : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshortCap : ∀ r < q, ∀ u ∈ B, C0⁻¹ ≤ sc.shortSurvival r u)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (k : ℕ)
    (hoverlap : ∀ (T : Finset Point), T ⊆ B → T.card ≤ k → ∀ roundOf : Point → ℕ,
      (∀ u ∈ T, roundOf u < q) → ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
        roundOverlapCost sc r s (takeAt T roundOf r) (openAt T ∅ roundOf (r + 1)) ≤ E_bound r) :
    let p_rate := C0 * (∑ r ∈ Finset.range q, sc.increment r) / sc.side
    let μ := p_rate * (B.card : ℝ)
    expectationFrom sc (fun out =>
        if active q out then ((out.raw ∩ B).card : ℝ) ^ k else 0) q 0 initial ≤
      ((k : ℝ) + μ) ^ k * Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
  intro p_rate μ
  let kmax : ℕ := k
  have hp_nn : 0 ≤ p_rate := by
    refine div_nonneg (mul_nonneg hC0.le ?_) (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun r hr => hinc r (Finset.mem_range.mp hr)
  have hμ_nn : 0 ≤ μ := mul_nonneg hp_nn (Nat.cast_nonneg _)
  have hgen : ∀ (m : ℕ) (T : Finset Point), T ⊆ B → T.card + m ≤ k →
      expectationFrom sc (fun out =>
          if active q out ∧ T ⊆ out.raw then ((out.raw ∩ B).card : ℝ) ^ m else 0) q 0 initial ≤
        p_rate ^ T.card * ((T.card : ℝ) + (m : ℝ) + μ) ^ m *
          Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
    intro m
    induction m with
    | zero =>
      intro T hTB hcard
      have hdom := dominance_raw_set_le_reachable sc q T ∅ active C0 E_bound
        (Finset.disjoint_empty_right T)
        hC0 hside hinc hshort (fun r hr u hu => hshortCap r hr u (hTB hu))
        hactive_mono hcap (hoverlap T hTB
          (show T.card ≤ k by have : T.card + 0 ≤ k := hcard; omega))
      simpa [pow_zero] using hdom
    | succ m ih =>
      intro T hTB hcard
      have hpoint : ∀ out : State,
          (if active q out ∧ T ⊆ out.raw then ((out.raw ∩ B).card : ℝ) ^ (m + 1) else 0) ≤
            (T.card : ℝ) *
              (if active q out ∧ T ⊆ out.raw then ((out.raw ∩ B).card : ℝ) ^ m else 0) +
              ∑ u ∈ B \ T,
                (if active q out ∧ insert u T ⊆ out.raw
                 then ((out.raw ∩ B).card : ℝ) ^ m else 0) := by
        intro out
        split_ifs with hcond
        · have hcard_split : ((out.raw ∩ B).card : ℝ) ≤
              (T.card : ℝ) + ∑ u ∈ B \ T, (if u ∈ out.raw then (1 : ℝ) else 0) := by
            have hsub : out.raw ∩ B ⊆ T ∪ (out.raw ∩ (B \ T)) := by
              intro u hu
              rw [Finset.mem_inter] at hu
              by_cases huT : u ∈ T
              · exact Finset.mem_union_left _ huT
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu.1, Finset.mem_sdiff.mpr ⟨hu.2, huT⟩⟩)
            have hle := Finset.card_le_card hsub
            have hle' : ((out.raw ∩ B).card : ℝ) ≤ (T.card : ℝ) + ((out.raw ∩ (B \ T)).card : ℝ) := by
              exact_mod_cast hle.trans (Finset.card_union_le T (out.raw ∩ (B \ T)))
            have hsum_eq : ((out.raw ∩ (B \ T)).card : ℝ) =
                ∑ u ∈ B \ T, (if u ∈ out.raw then (1 : ℝ) else 0) := by
              rw [Finset.sum_boole, Finset.inter_comm]
              rfl
            rw [hsum_eq] at hle'
            exact hle'
          have hpow_nn : 0 ≤ ((out.raw ∩ B).card : ℝ) ^ m := by positivity
          calc
            ((out.raw ∩ B).card : ℝ) ^ (m + 1)
                = ((out.raw ∩ B).card : ℝ) * ((out.raw ∩ B).card : ℝ) ^ m := by ring
            _ ≤ ((T.card : ℝ) + ∑ u ∈ B \ T, (if u ∈ out.raw then (1 : ℝ) else 0)) *
                  ((out.raw ∩ B).card : ℝ) ^ m :=
                mul_le_mul_of_nonneg_right hcard_split hpow_nn
            _ = (T.card : ℝ) * ((out.raw ∩ B).card : ℝ) ^ m +
                  ∑ u ∈ B \ T, (if u ∈ out.raw then (1 : ℝ) else 0) *
                    ((out.raw ∩ B).card : ℝ) ^ m := by
                rw [add_mul, Finset.sum_mul]
            _ = _ := by
                congr 1
                refine Finset.sum_congr rfl fun u _ => ?_
                have hins : (active q out ∧ insert u T ⊆ out.raw) ↔ u ∈ out.raw := by
                  simp [hcond.1, hcond.2, Finset.insert_subset_iff]
                by_cases hu : u ∈ out.raw <;> simp [hins, hu]
        · rw [mul_zero, zero_add]
          refine Finset.sum_nonneg fun u _ => ?_
          split_ifs <;> positivity
      have hle_exp := expectationFrom_le_of_le sc _ _ q 0 initial
        (fun r _ hr => hinc r (by omega))
        (fun r _ hr v => (hshort r (by omega) v).le)
        (fun _ => zero_le_one) hpoint
      rw [expectationFrom_add, expectationFrom_const_mul, expectationFrom_sum] at hle_exp
      refine hle_exp.trans ?_
      have h1 := ih T hTB (by omega)
      have h2 : ∀ u ∈ B \ T,
          expectationFrom sc (fun out =>
            if active q out ∧ insert u T ⊆ out.raw
            then ((out.raw ∩ B).card : ℝ) ^ m else 0) q 0 initial ≤
          p_rate ^ (T.card + 1) * ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m *
            Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
        intro u hu
        have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
        have huT : u ∉ T := (Finset.mem_sdiff.mp hu).2
        have hins := ih (insert u T) (Finset.insert_subset_iff.mpr ⟨huB, hTB⟩)
          (by rw [Finset.card_insert_of_notMem huT]; omega)
        simpa [Finset.card_insert_of_notMem huT, Nat.cast_add, Nat.cast_one, add_assoc] using hins
      have hsum_le :
          (∑ u ∈ B \ T,
            expectationFrom sc (fun out =>
              if active q out ∧ insert u T ⊆ out.raw
              then ((out.raw ∩ B).card : ℝ) ^ m else 0) q 0 initial) ≤
          ((B \ T).card : ℝ) *
            (p_rate ^ (T.card + 1) * ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m *
              Real.exp (∑ j ∈ Finset.range q, E_bound j)) := by
        refine (Finset.sum_le_sum h2).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      have hpow_mono : ((T.card : ℝ) + (m : ℝ) + μ) ^ m ≤
          ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m := by
        refine pow_le_pow_left₀ (by positivity) (by linarith) m
      have hterm1_le :
          (T.card : ℝ) *
              (p_rate ^ T.card * ((T.card : ℝ) + (m : ℝ) + μ) ^ m *
                Real.exp (∑ j ∈ Finset.range q, E_bound j)) ≤
            (T.card : ℝ) *
              (p_rate ^ T.card * ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m *
                Real.exp (∑ j ∈ Finset.range q, E_bound j)) := by
        gcongr
      have hBT_le : ((B \ T).card : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset)
      have hterm2_le :
          ((B \ T).card : ℝ) *
              (p_rate ^ (T.card + 1) * ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m *
                Real.exp (∑ j ∈ Finset.range q, E_bound j)) ≤
            μ *
              (p_rate ^ T.card * ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m *
                Real.exp (∑ j ∈ Finset.range q, E_bound j)) := by
        have hrhs :
            μ * (p_rate ^ T.card * ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m *
                Real.exp (∑ j ∈ Finset.range q, E_bound j)) =
              (B.card : ℝ) *
                (p_rate ^ (T.card + 1) * ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m *
                  Real.exp (∑ j ∈ Finset.range q, E_bound j)) := by
          dsimp [μ]
          rw [pow_succ]
          ring
        rw [hrhs]
        refine mul_le_mul_of_nonneg_right hBT_le (by positivity)
      have hcomb :
          (T.card : ℝ) *
              (p_rate ^ T.card * ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m *
                Real.exp (∑ j ∈ Finset.range q, E_bound j)) +
            μ *
              (p_rate ^ T.card * ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m *
                Real.exp (∑ j ∈ Finset.range q, E_bound j)) ≤
          p_rate ^ T.card * ((T.card : ℝ) + ((m + 1 : ℕ) : ℝ) + μ) ^ (m + 1) *
            Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
        have hsum_fac :
            (T.card : ℝ) * (p_rate ^ T.card * ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m *
                Real.exp (∑ j ∈ Finset.range q, E_bound j)) +
              μ * (p_rate ^ T.card * ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m *
                Real.exp (∑ j ∈ Finset.range q, E_bound j)) =
            p_rate ^ T.card *
              (((T.card : ℝ) + μ) * ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m) *
              Real.exp (∑ j ∈ Finset.range q, E_bound j) := by ring
        rw [hsum_fac]
        have hle1 : (T.card : ℝ) + μ ≤ (T.card : ℝ) + 1 + (m : ℝ) + μ := by linarith
        have hpow_eq : ((T.card : ℝ) + ((m + 1 : ℕ) : ℝ) + μ) ^ (m + 1) =
            ((T.card : ℝ) + 1 + (m : ℝ) + μ) * ((T.card : ℝ) + 1 + (m : ℝ) + μ) ^ m := by
          rw [show ((T.card : ℝ) + ((m + 1 : ℕ) : ℝ) + μ) =
              (T.card : ℝ) + 1 + (m : ℝ) + μ by push_cast; ring, pow_succ']
        rw [hpow_eq]
        gcongr
      calc
        _ ≤ (T.card : ℝ) *
              (p_rate ^ T.card * ((T.card : ℝ) + (m : ℝ) + μ) ^ m *
                Real.exp (∑ j ∈ Finset.range q, E_bound j)) +
              (∑ u ∈ B \ T,
                expectationFrom sc (fun out =>
                  if active q out ∧ insert u T ⊆ out.raw
                  then ((out.raw ∩ B).card : ℝ) ^ m else 0) q 0 initial) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) le_rfl
        _ ≤ _ := add_le_add hterm1_le (hsum_le.trans hterm2_le)
        _ ≤ _ := hcomb
  have h0 := hgen k ∅ (Finset.empty_subset B) (by simp)
  simpa using h0

open scoped Classical in
/-- Markov tail bound from `raw_set_moment_le`: for `0 < threshold` and `0 < k`,
`Prob(active q out ∧ threshold ≤ (out.raw ∩ B).card) ≤ ((k + μ) / threshold) ^ k * exp(E_tot)`. -/
theorem raw_set_tail_le (sc : Schedule) (q : ℕ) (B : Finset Point)
    (active : ℕ → State → Prop) (C0 : ℝ) (E_bound : ℕ → ℝ)
    (hC0 : 0 < C0) (hside : 0 < sc.side)
    (hinc : ∀ r < q, 0 ≤ sc.increment r)
    (hshort : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshortCap : ∀ r < q, ∀ u ∈ B, C0⁻¹ ≤ sc.shortSurvival r u)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
      ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (k : ℕ)
    (hoverlap : ∀ (T : Finset Point), T ⊆ B → T.card ≤ k → ∀ roundOf : Point → ℕ,
      (∀ u ∈ T, roundOf u < q) → ∀ r < q, ∀ s, Reachable sc r 0 initial s → active r s →
        roundOverlapCost sc r s (takeAt T roundOf r) (openAt T ∅ roundOf (r + 1)) ≤ E_bound r)
    {threshold : ℝ} (hthresh : 0 < threshold) :
    let p_rate := C0 * (∑ r ∈ Finset.range q, sc.increment r) / sc.side
    let μ := p_rate * (B.card : ℝ)
    expectationFrom sc (fun out =>
        if active q out ∧ threshold ≤ ((out.raw ∩ B).card : ℝ) then (1 : ℝ) else 0) q 0 initial ≤
      (((k : ℝ) + μ) / threshold) ^ k * Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
  intro p_rate μ
  have hmom := raw_set_moment_le sc q B active C0 E_bound hC0 hside hinc hshort hshortCap
    hactive_mono hcap k hoverlap
  have hpoint : ∀ out : State,
      (if active q out ∧ threshold ≤ ((out.raw ∩ B).card : ℝ) then (1 : ℝ) else 0) ≤
        (if active q out then ((out.raw ∩ B).card : ℝ) ^ k else 0) / threshold ^ k := by
    intro out
    by_cases h1 : active q out <;> by_cases h2 : threshold ≤ ((out.raw ∩ B).card : ℝ) <;>
      simp [h1, h2]
    · rw [one_le_div (pow_pos hthresh k)]
      exact pow_le_pow_left₀ hthresh.le h2 k
    · exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hthresh.le k)
  have hle := expectationFrom_le_of_le sc _ _ q 0 initial
    (fun r _ hr => hinc r (by omega))
    (fun r _ hr v => (hshort r (by omega) v).le)
    (fun _ => zero_le_one) hpoint
  have hdiv :
      expectationFrom sc
          (fun out => (if active q out then ((out.raw ∩ B).card : ℝ) ^ k else 0) / threshold ^ k)
          q 0 initial =
        expectationFrom sc
          (fun out => if active q out then ((out.raw ∩ B).card : ℝ) ^ k else 0) q 0 initial /
          threshold ^ k := by
    simp_rw [div_eq_mul_inv, mul_comm _ (threshold ^ k)⁻¹]
    rw [expectationFrom_const_mul, mul_comm]
  rw [hdiv] at hle
  refine hle.trans ?_
  rw [div_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hmom (pow_nonneg hthresh.le k)

open scoped Classical in
/-- Proposition 4.2 (G1 off-axis codegree expectation closure):
Combines `dominance_raw_set_le` over witness pairs `(u, v) ∈ L1 z × L2 z` with `GridCodegreeSum.codegree_sum_sq_log_le`. -/
theorem offAxis_codegree_expectation_le (sc : Schedule) (q n : ℕ) (grid : Finset Point)
    (x1 x2 : Point) (L1 L2 : Point → Finset Point)
    (active : ℕ → State → Prop) (C0 : ℝ) (E_bound : ℕ → ℝ)
    (hn : 1 ≤ n) (hside : sc.side = n)
    (hx1 : inGrid n x1) (hx2 : inGrid n x2) (hGrid : ∀ z ∈ grid, inGrid n z)
    (hC0 : 0 < C0)
    (hinc : ∀ r < q, 0 ≤ sc.increment r)
    (hshort : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshortCap : ∀ r < q, ∀ z ∈ offAxis grid x1 x2, ∀ u ∈ L1 z, C0⁻¹ ≤ sc.shortSurvival r u)
    (hshortCap2 : ∀ r < q, ∀ z ∈ offAxis grid x1 x2, ∀ v ∈ L2 z, C0⁻¹ ≤ sc.shortSurvival r v)
    (hactive_mono : ∀ r s bits, active (r + 1) (transition sc r s bits) → active r s)
    (hcap : ∀ r < q, ∀ s, active r s → ∀ w : sc.grid, sampling sc r s w.val ≤ 1 / 2)
    (hoverlap : ∀ z ∈ offAxis grid x1 x2, ∀ u ∈ L1 z, ∀ v ∈ L2 z, u ≠ v →
      ∀ roundOf : Point → ℕ, (∀ w ∈ ({u, v} : Finset Point), roundOf w < q) →
        ∀ r < q, ∀ s, active r s →
          roundOverlapCost sc r s (takeAt ({u, v} : Finset Point) roundOf r)
            (openAt ({u, v} : Finset Point) ∅ roundOf (r + 1)) ≤ E_bound r)
    (hne : ∀ z ∈ offAxis grid x1 x2, ∀ u ∈ L1 z, ∀ v ∈ L2 z, u ≠ v)
    (hcard1 : ∀ z ∈ offAxis grid x1 x2, ((L1 z).card : ℝ) ≤ (n : ℝ) * reciprocalStep x1 z)
    (hcard2 : ∀ z ∈ offAxis grid x1 x2, ((L2 z).card : ℝ) ≤ (n : ℝ) * reciprocalStep x2 z) :
    let deltaQ := ∑ r ∈ Finset.range q, sc.increment r
    expectationFrom sc (fun out =>
        if active q out then
          ∑ z ∈ offAxis grid x1 x2,
            (((out.raw ∩ L1 z).card : ℝ) * ((out.raw ∩ L2 z).card : ℝ))
        else 0) q 0 initial ≤
      120 * (C0 * deltaQ) ^ 2 * Real.exp (∑ j ∈ Finset.range q, E_bound j) *
        (tauMax (2 * n * n) : ℝ) * (1 + Real.log n) ^ 2 := by
  intro deltaQ
  have hside_pos : 0 < sc.side := by rw [hside]; omega
  have hDelta_nn : 0 ≤ deltaQ := Finset.sum_nonneg fun r hr => hinc r (Finset.mem_range.mp hr)
  have hpoint : ∀ out : State,
      (if active q out then
          ∑ z ∈ offAxis grid x1 x2,
            (((out.raw ∩ L1 z).card : ℝ) * ((out.raw ∩ L2 z).card : ℝ))
        else 0) =
      ∑ z ∈ offAxis grid x1 x2, ∑ u ∈ L1 z, ∑ v ∈ L2 z,
        if active q out ∧ ({u, v} : Finset Point) ⊆ out.raw then (1 : ℝ) else 0 := by
    intro out
    by_cases hact : active q out
    · simp only [hact, ↓reduceIte]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : ((out.raw ∩ L1 z).card : ℝ) =
          ∑ u ∈ L1 z, (if u ∈ out.raw then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole, Finset.inter_comm]; rfl
      have h2 : ((out.raw ∩ L2 z).card : ℝ) =
          ∑ v ∈ L2 z, (if v ∈ out.raw then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole, Finset.inter_comm]; rfl
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hu : u ∈ out.raw <;> by_cases hv : v ∈ out.raw <;>
        simp [hu, hv, Finset.insert_subset_iff]
    · simp only [hact, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun u _ =>
        Finset.sum_eq_zero fun v _ => by simp
  rw [show expectationFrom sc (fun out =>
        if active q out then
          ∑ z ∈ offAxis grid x1 x2,
            (((out.raw ∩ L1 z).card : ℝ) * ((out.raw ∩ L2 z).card : ℝ))
        else 0) q 0 initial =
      ∑ z ∈ offAxis grid x1 x2, ∑ u ∈ L1 z, ∑ v ∈ L2 z,
        expectationFrom sc (fun out =>
          if active q out ∧ ({u, v} : Finset Point) ⊆ out.raw then (1 : ℝ) else 0)
          q 0 initial by
    simp_rw [hpoint, expectationFrom_sum]]
  have hterm_le : ∀ z ∈ offAxis grid x1 x2, ∀ u ∈ L1 z, ∀ v ∈ L2 z,
      expectationFrom sc (fun out =>
        if active q out ∧ ({u, v} : Finset Point) ⊆ out.raw then (1 : ℝ) else 0)
        q 0 initial ≤
      (C0 * deltaQ / (n : ℝ)) ^ 2 * Real.exp (∑ j ∈ Finset.range q, E_bound j) := by
    intro z hz u hu v hv
    have huv := hne z hz u hu v hv
    have hcard : ({u, v} : Finset Point).card = 2 := Finset.card_pair huv
    have hdom := dominance_raw_set_le sc q {u, v} ∅ active C0 E_bound
      (Finset.disjoint_empty_right _) hC0 hside_pos hinc hshort
      (fun r hr w hw => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwu | hwv
        · rw [hwu]; exact hshortCap r hr z hz u hu
        · rw [hwv]; exact hshortCap2 r hr z hz v hv)
      hactive_mono hcap (hoverlap z hz u hu v hv huv)
    simpa [hcard, hside, deltaQ] using hdom
  have hz_le : ∀ z ∈ offAxis grid x1 x2,
      (∑ u ∈ L1 z, ∑ v ∈ L2 z,
        expectationFrom sc (fun out =>
          if active q out ∧ ({u, v} : Finset Point) ⊆ out.raw then (1 : ℝ) else 0)
          q 0 initial) ≤
      (C0 * deltaQ) ^ 2 * Real.exp (∑ j ∈ Finset.range q, E_bound j) *
        (reciprocalStep x1 z * reciprocalStep x2 z) := by
    intro z hz
    have hsum1 :
        (∑ u ∈ L1 z, ∑ v ∈ L2 z,
          expectationFrom sc (fun out =>
            if active q out ∧ ({u, v} : Finset Point) ⊆ out.raw then (1 : ℝ) else 0)
            q 0 initial) ≤
        ((L1 z).card : ℝ) * ((L2 z).card : ℝ) *
          ((C0 * deltaQ / (n : ℝ)) ^ 2 * Real.exp (∑ j ∈ Finset.range q, E_bound j)) := by
      calc
        _ ≤ ∑ _u ∈ L1 z, ∑ _v ∈ L2 z,
              ((C0 * deltaQ / (n : ℝ)) ^ 2 * Real.exp (∑ j ∈ Finset.range q, E_bound j)) :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hterm_le z hz u hu v hv
        _ = _ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hrec_nn : ∀ a b : Point, 0 ≤ reciprocalStep a b := fun a b => by
      unfold reciprocalStep PrimitiveLineHarmonic.distance
      positivity
    have hprod_steps :
        ((L1 z).card : ℝ) * ((L2 z).card : ℝ) ≤
          (n : ℝ) ^ 2 * (reciprocalStep x1 z * reciprocalStep x2 z) := by
      calc
        ((L1 z).card : ℝ) * ((L2 z).card : ℝ)
            ≤ ((n : ℝ) * reciprocalStep x1 z) * ((n : ℝ) * reciprocalStep x2 z) :=
          mul_le_mul (hcard1 z hz) (hcard2 z hz) (Nat.cast_nonneg _)
            (mul_nonneg hn_pos.le (hrec_nn x1 z))
        _ = (n : ℝ) ^ 2 * (reciprocalStep x1 z * reciprocalStep x2 z) := by ring
    calc
      (∑ u ∈ L1 z, ∑ v ∈ L2 z,
          expectationFrom sc (fun out =>
            if active q out ∧ ({u, v} : Finset Point) ⊆ out.raw then (1 : ℝ) else 0)
            q 0 initial)
          ≤ ((L1 z).card : ℝ) * ((L2 z).card : ℝ) *
              ((C0 * deltaQ / (n : ℝ)) ^ 2 * Real.exp (∑ j ∈ Finset.range q, E_bound j)) := hsum1
      _ ≤ (n : ℝ) ^ 2 * (reciprocalStep x1 z * reciprocalStep x2 z) *
            ((C0 * deltaQ / (n : ℝ)) ^ 2 * Real.exp (∑ j ∈ Finset.range q, E_bound j)) :=
        mul_le_mul_of_nonneg_right hprod_steps (by positivity)
      _ = (C0 * deltaQ) ^ 2 * Real.exp (∑ j ∈ Finset.range q, E_bound j) *
            (reciprocalStep x1 z * reciprocalStep x2 z) := by
        field_simp [hn_pos.ne']
  have hcodeg := codegree_sum_sq_log_le grid x1 x2 n hn hx1 hx2 hGrid
  calc
    _ ≤ ∑ z ∈ offAxis grid x1 x2,
          (C0 * deltaQ) ^ 2 * Real.exp (∑ j ∈ Finset.range q, E_bound j) *
            (reciprocalStep x1 z * reciprocalStep x2 z) := Finset.sum_le_sum hz_le
    _ = (C0 * deltaQ) ^ 2 * Real.exp (∑ j ∈ Finset.range q, E_bound j) *
          ∑ z ∈ offAxis grid x1 x2, reciprocalStep x1 z * reciprocalStep x2 z := by
        rw [← Finset.mul_sum]
    _ ≤ (C0 * deltaQ) ^ 2 * Real.exp (∑ j ∈ Finset.range q, E_bound j) *
          (120 * (tauMax (2 * n * n) : ℝ) * (1 + Real.log n) ^ 2) :=
        mul_le_mul_of_nonneg_left hcodeg (by positivity)
    _ = 120 * (C0 * deltaQ) ^ 2 * Real.exp (∑ j ∈ Finset.range q, E_bound j) *
          (tauMax (2 * n * n) : ℝ) * (1 + Real.log n) ^ 2 := by ring

theorem roundOverlapCost_eq_zero_of_singleton (sc : Schedule) (r : ℕ) (s : State)
    {takeSet openSet : Finset Point}
    (htake : takeSet = ∅ ∨ openSet = ∅) (hopen : openSet.card ≤ 1) :
    roundOverlapCost sc r s takeSet openSet = 0 := by
  unfold roundOverlapCost roundBlockerSets
  rcases htake with rfl | rfl
  · have hreq : liftGrid sc.grid ∅ = ∅ := by
      ext w; simp [liftGrid]
    rw [hreq]
    cases hlist : openSet.toList with
    | nil => simp [NibbleOverlapFactors.overlapCost]
    | cons a tail =>
      have hlen : openSet.toList.length = openSet.card := Finset.length_toList openSet
      rw [hlist] at hlen
      have htail : tail = [] := by
        cases tail with
        | nil => rfl
        | cons _ _ => simp at hlen; omega
      subst htail
      simp [NibbleOverlapFactors.overlapCost, NibbleOverlapFactors.unions]
  · simp [NibbleOverlapFactors.overlapCost]

open scoped Classical in
/-- Proposition 4.2 (G1 line-hitting expectation closure):
For a line `L` (`pointAt base direction`) and external point `w`, the expected number of
raw points falling in the hitting witness set `H = s.biUnion (witnesses ∘ pointAt base direction)`
is bounded via singleton sub-Poisson dominance (`E_bound = 0`) and `PrimitiveLineHitting.hitting_set_bound`. -/
theorem line_hitting_expectation_le (sc : Schedule) (n q : ℕ)
    (grid : Finset Point) (base direction w : Point) (s : Finset ℤ)
    (witnesses : Point → Finset Point)
    (active : ℕ → State → Prop) (C0 : ℝ)
    (hn : 1 ≤ n) (hside : sc.side = n)
    (hw : inGrid n w) (hGridAll : ∀ x ∈ grid, inGrid n x)
    (hPrim : Int.gcd direction.1 direction.2 = 1)
    (hNoncollinear : detFromLine base direction w ≠ 0)
    (hStep : 0 < PrimitiveLineHarmonic.step direction)
    (hGrid : ∀ k ∈ s, inGrid n (pointAt base direction k))
    (hWitness : ∀ k ∈ s, witnesses (pointAt base direction k) ⊆
      grid.filter fun x => x ≠ w ∧ det w (pointAt base direction k) x = 0)
    (hC0 : 0 < C0)
    (hinc : ∀ r < q, 0 ≤ sc.increment r)
    (hshort : ∀ r < q, ∀ v, 0 < sc.shortSurvival r v)
    (hshortCap : ∀ r < q, ∀ z ∈ s.biUnion (fun k =>
        witnesses (pointAt base direction k)), C0⁻¹ ≤ sc.shortSurvival r z)
    (hactive_mono : ∀ r s' bits, active (r + 1) (transition sc r s' bits) → active r s')
    (hcap : ∀ r < q, ∀ s', active r s' → ∀ pt : sc.grid, sampling sc r s' pt.val ≤ 1 / 2) :
    let H := s.biUnion fun k => witnesses (pointAt base direction k)
    let deltaQ := ∑ r ∈ Finset.range q, sc.increment r
    expectationFrom sc (fun out =>
        if active q out then
          ((out.raw ∩ H).card : ℝ)
        else 0) q 0 initial ≤
      2 * (C0 * deltaQ) *
        (((detFromLine base direction w).natAbs.divisors.card : ℝ) *
          (1 + (4 / (PrimitiveLineHarmonic.step direction : ℝ)) * (1 + Real.log n))) := by
  intro H deltaQ
  have hside_pos : 0 < sc.side := by rw [hside]; omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hDelta_nn : 0 ≤ deltaQ := Finset.sum_nonneg fun r hr => hinc r (Finset.mem_range.mp hr)
  have hpoint : ∀ out : State,
      (if active q out then ((out.raw ∩ H).card : ℝ) else 0) =
      ∑ z ∈ H, if active q out ∧ ({z} : Finset Point) ⊆ out.raw then (1 : ℝ) else 0 := by
    intro out
    by_cases hact : active q out
    · simp only [hact, ↓reduceIte]
      have hboole : ((out.raw ∩ H).card : ℝ) = ∑ z ∈ H, (if z ∈ out.raw then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole, Finset.inter_comm]; rfl
      rw [hboole]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp [Finset.singleton_subset_iff]
    · simp only [hact, ↓reduceIte]
      symm
      exact Finset.sum_eq_zero fun z _ => by simp
  rw [show expectationFrom sc (fun out => if active q out then ((out.raw ∩ H).card : ℝ) else 0)
        q 0 initial =
      ∑ z ∈ H, expectationFrom sc (fun out =>
        if active q out ∧ ({z} : Finset Point) ⊆ out.raw then (1 : ℝ) else 0) q 0 initial by
    simp_rw [hpoint, expectationFrom_sum]]
  have hterm_le : ∀ z ∈ H,
      expectationFrom sc (fun out =>
        if active q out ∧ ({z} : Finset Point) ⊆ out.raw then (1 : ℝ) else 0) q 0 initial ≤
      C0 * deltaQ / (n : ℝ) := by
    intro z hz
    have hdom := dominance_raw_set_le sc q {z} ∅ active C0 (fun _ => 0)
      (Finset.disjoint_empty_right {z}) hC0 hside_pos hinc hshort
      (fun r hr w' hw' => by
        rw [Finset.mem_singleton.mp hw']
        exact hshortCap r hr z hz)
      hactive_mono hcap ?_
    · simpa [deltaQ, hside] using hdom
    · intro roundOf _ r _ s' _
      have htake_disj : takeAt ({z} : Finset Point) roundOf r = ∅ ∨
          openAt ({z} : Finset Point) ∅ roundOf (r + 1) = ∅ := by
        by_cases hz_r : roundOf z = r
        · right
          ext x
          simp only [openAt, takeAfter, Finset.union_empty, Finset.notMem_empty, iff_false]
          intro hx
          have hmem := (Finset.mem_filter.mp hx).1
          rw [Finset.mem_singleton.mp hmem] at hx
          have hlt := (Finset.mem_filter.mp hx).2
          omega
        · left
          ext x
          simp only [takeAt, Finset.notMem_empty, iff_false]
          intro hx
          have hmem := (Finset.mem_filter.mp hx).1
          rw [Finset.mem_singleton.mp hmem] at hx
          exact hz_r (Finset.mem_filter.mp hx).2
      have hopen_card : (openAt ({z} : Finset Point) ∅ roundOf (r + 1)).card ≤ 1 := by
        have hsub : openAt ({z} : Finset Point) ∅ roundOf (r + 1) ⊆ {z} := by
          intro x hx
          simp only [openAt, takeAfter, Finset.union_empty] at hx
          exact (Finset.mem_filter.mp hx).1
        exact (Finset.card_le_card hsub).trans (by simp)
      exact (roundOverlapCost_eq_zero_of_singleton sc r s' htake_disj hopen_card).le
  have hsubH : H ⊆ s.biUnion fun k =>
      grid.filter fun x => x ≠ w ∧ det w (pointAt base direction k) x = 0 := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
    exact Finset.mem_biUnion.mpr ⟨k, hk, hWitness k hk hxk⟩
  have hhit_le : (H.card : ℝ) ≤
      ((s.biUnion fun k =>
        grid.filter fun x => x ≠ w ∧ det w (pointAt base direction k) x = 0).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubH
  have hhit := hhit_le.trans (hitting_set_bound grid base direction w s n hn hw hGridAll hGrid
    hPrim hNoncollinear hStep)
  calc
    _ ≤ ∑ _z ∈ H, (C0 * deltaQ / (n : ℝ)) := Finset.sum_le_sum hterm_le
    _ = (H.card : ℝ) * (C0 * deltaQ / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (n : ℝ) * (((detFromLine base direction w).natAbs.divisors.card : ℝ) *
          (1 + (4 / (PrimitiveLineHarmonic.step direction : ℝ)) * (1 + Real.log n)))) *
        (C0 * deltaQ / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hhit (by positivity)
    _ = 2 * (C0 * deltaQ) * (((detFromLine base direction w).natAbs.divisors.card : ℝ) *
          (1 + (4 / (PrimitiveLineHarmonic.step direction : ℝ)) * (1 + Real.log n))) := by
        field_simp [hn_pos.ne']

end MomentClosures

end SubPoissonMomentClosures
