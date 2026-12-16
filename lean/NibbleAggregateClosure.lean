import NibbleMainAssembly

/-! Aggregate first-failure probabilities for the original prefix argument.
The independent raw-count concentration estimates are included in the good
history and in the failure budget. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibbleRawStepClosure NibbleReplayHistory NibbleReachableExpectation
open NibbleRoundClosures NibbleClosuresG2Conflict NibbleGammaEventOne
open NibbleAsymptoticRates NibbleAsymptoticAssembly Filter
open scoped BigOperators Classical Topology

namespace NibbleAggregateClosure

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n
private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

private theorem reachable_from_run (sc : Schedule) (k t : ℕ) (bs : ℕ → Point → Bool)
    (out : State) (h : Reachable sc k t (run sc bs t) out) :
    ∃ cs, out = run sc cs (t + k) := by
  induction k generalizing t bs with
  | zero => exact ⟨bs, h⟩
  | succ k ih =>
    obtain ⟨bits, _, hpath⟩ := h
    let cs : ℕ → Point → Bool := fun j => if j = t then liftBits sc.grid bits else bs j
    have hnext : transition sc t (run sc bs t) bits = run sc cs (t + 1) := by
      simp only [transition, run]
      rw [run_congr sc bs cs t (fun j hj => by simp [cs, hj.ne])]
      simp [cs]
    rw [hnext] at hpath
    obtain ⟨ds, hds⟩ := ih (t + 1) cs hpath
    exact ⟨ds, by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hds⟩

theorem reachable_replay (sc : Schedule) (t : ℕ) (out : State)
    (h : Reachable sc t 0 initial out) : run sc (decode out) t = out := by
  obtain ⟨bs, he⟩ := reachable_from_run sc t 0 (fun _ _ => false) out h
  have ho : out = run sc bs t := by simpa using he
  rw [ho]
  exact replay_eq sc bs le_rfl

def stepAccept (n q : ℕ) (out : State) : Prop :=
  let t := q - 1
  let prev := run (sc₀ n) (decode out) t
  (prev.raw.card : ℝ) + (1 - deltaStep n) * roundExpTrunc n t prev ≤ (out.raw.card : ℝ)

def joint (n : ℕ) (P : ℕ → State → Prop) (q : ℕ) (s : State) : Prop :=
  P q s ∧ stepAccept n q s

theorem goodPrefix_joint_left (n : ℕ) (P : ℕ → State → Prop) {t : ℕ} {s : State}
    (h : GoodPrefix (sc₀ n) (joint n P) t s) : GoodPrefix (sc₀ n) P t s :=
  fun j hj => (h j hj).1

theorem stepAccept_transition_iff (n t : ℕ) (s : State) (bits : (sc₀ n).grid → Bool)
    (hs : Reachable (sc₀ n) t 0 initial s) :
    stepAccept n (t + 1) (transition (sc₀ n) t s bits) ↔
      (1 - deltaStep n) * roundExpTrunc n t s ≤
        ((drawn (sc₀ n) t s (liftBits (sc₀ n).grid bits)).card : ℝ) := by
  unfold stepAccept
  simp only [Nat.add_sub_cancel]
  rw [run_decode_transition_eq_of_le _ _ _ _ le_rfl, reachable_replay _ _ _ hs]
  change (_ + _ ≤ ((s.raw ∪ drawn (sc₀ n) t s (liftBits (sc₀ n).grid bits)).card : ℝ)) ↔ _
  rw [Finset.card_union_of_disjoint (drawn_disjoint_raw ..).symm, Nat.cast_add]
  exact add_le_add_iff_left _

theorem stepAccept_drawn (n t : ℕ) (bs : ℕ → Point → Bool)
    (h : stepAccept n (t + 1) (run (sc₀ n) bs (t + 1))) :
    (1 - deltaStep n) * roundExpTrunc n t (run (sc₀ n) bs t) ≤
      ((drawn (sc₀ n) t (run (sc₀ n) bs t) (bs t)).card : ℝ) := by
  unfold stepAccept at h
  simp only [Nat.add_sub_cancel, replay_eq _ _ (Nat.le_succ t)] at h
  change _ + _ ≤ (((run (sc₀ n) bs t).raw ∪ drawn (sc₀ n) t (run (sc₀ n) bs t) (bs t)).card : ℝ) at h
  rw [Finset.card_union_of_disjoint (drawn_disjoint_raw ..).symm, Nat.cast_add] at h
  exact (add_le_add_iff_left _).mp h

noncomputable def stepBudget (n : ℕ) : ℝ :=
  2 * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))

theorem step_failure_mass_le (n t : ℕ) (hn : 1 ≤ n)
    (hi : ∀ j, 0 ≤ (sc₀ n).increment j) (hs : ∀ j v, 0 ≤ (sc₀ n).shortSurvival j v) :
    expectationFrom (sc₀ n) (fun out => if stepAccept n (t + 1) out then (0 : ℝ) else 1)
      (t + 1) 0 initial ≤ stepBudget n := by
  rw [← expectationFrom_tower]
  have hconst : expectationFrom (sc₀ n) (fun _ => stepBudget n) t 0 initial = stepBudget n := by
    simpa only [mul_one, expectationFrom_one] using
      SubPoissonMomentClosures.expectationFrom_const_mul (sc₀ n) (stepBudget n) (fun _ => 1) t 0 initial
  rw [← hconst]
  apply expectationFrom_le_of_reachable _ _ _ _ _ _ (fun j _ _ => hi j)
    (fun j _ _ => hs j) (fun _ => zero_le_one)
  intro s hrs
  have hl : ∀ v, 0 ≤ s.longSurvival v := by
    rw [← reachable_replay _ _ _ hrs]
    exact run_longSurvival_nonneg _ _ _
  simp only [Nat.zero_add]
  unfold stepBudget
  convert step_concentration_tail_le n t s hn (hi t) (hs t) hl using 1
  refine Finset.sum_congr rfl fun bits _ => ?_
  rw [stepAccept_transition_iff n t s bits hrs]
  by_cases h : (1 - deltaStep n) * roundExpTrunc n t s ≤
      ((drawn (sc₀ n) t s (liftBits (sc₀ n).grid bits)).card : ℝ)
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h)]
  · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h)]

noncomputable def stoppedFailureMass (sc : Schedule) (P Q : ℕ → State → Prop) (t : ℕ) : ℝ :=
  expectationFrom sc (fun out => if GoodPrefix sc P t out ∧ ¬ Q (t + 1) out then (1 : ℝ) else 0)
    (t + 1) 0 initial

noncomputable def failureMass (n : ℕ) (P : ℕ → State → Prop) (t : ℕ) : ℝ :=
  stoppedFailureMass (certifiedSchedule cutoff0 eta0 n) P P t

theorem joint_failureMass_le (n t : ℕ) (P : ℕ → State → Prop) (hn : 1 ≤ n)
    (hi : ∀ j, 0 ≤ (sc₀ n).increment j) (hs : ∀ j v, 0 ≤ (sc₀ n).shortSurvival j v) :
    failureMass n (joint n P) t ≤ failureMass n P t + stepBudget n := by
  unfold failureMass stoppedFailureMass
  refine le_trans ?_ (add_le_add le_rfl (step_failure_mass_le n t hn hi hs))
  rw [← expectationFrom_add]
  apply expectationFrom_le_of_reachable _ _ _ _ _ _ (fun j _ _ => hi j)
    (fun j _ _ => hs j) (fun _ => zero_le_one)
  intro out _
  by_cases h : GoodPrefix (sc₀ n) (joint n P) t out ∧ ¬ joint n P (t + 1) out
  · have hg := goodPrefix_joint_left n P h.1
    by_cases hp : P (t + 1) out
    · have hr : ¬ stepAccept n (t + 1) out := fun hstep => h.2 ⟨hp, hstep⟩
      simp [h, hp, hr]
    · simp [h, hg, hp]
      split_ifs <;> norm_num
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

theorem joint_good_survival (n : ℕ) (P : ℕ → State → Prop) (hn : 1 ≤ n)
    (hi : ∀ j, 0 ≤ (sc₀ n).increment j) (hs : ∀ j v, 0 ≤ (sc₀ n).shortSurvival j v) :
    1 - ((∑ t ∈ Finset.range (R₀ n), failureMass n P t) + (R₀ n : ℝ) * stepBudget n) ≤
      expectationFrom (sc₀ n) (fun out => if GoodPrefix (sc₀ n) (joint n P) (R₀ n) out
        then (1 : ℝ) else 0) (R₀ n) 0 initial := by
  have hbase := expectationFrom_goodPrefix_ge_one_sub_sum (sc₀ n) (joint n P) hi hs (R₀ n)
  have hsum : (∑ t ∈ Finset.range (R₀ n), failureMass n (joint n P) t) ≤
      ∑ t ∈ Finset.range (R₀ n), (failureMass n P t + stepBudget n) :=
    Finset.sum_le_sum fun t _ => joint_failureMass_le n t P hn hi hs
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  exact (sub_le_sub_left hsum 1).trans hbase

noncomputable def truncationLoss (n : ℕ) : ℝ :=
  (R₀ n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) / (144193 / 96000 : ℝ)

theorem truncationLoss_tendsto_zero : Tendsto truncationLoss atTop (𝓝 0) := by
  have h := certified_round_budget_tendsto_zero (η := eta0) (C := 1) (b := 1 / 2)
    eta0_pos (by norm_num) (by norm_num [eta0])
    (fun n _ => (n : ℝ) ^ (-(1 / 2 : ℝ))) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (Eventually.of_forall fun n t ht => by simp only [add_zero]; positivity)
    (Eventually.of_forall fun n t ht => by simp)
  have h' : Tendsto (fun n => (R₀ n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
  unfold truncationLoss
  simpa only [zero_div] using h'.div_const (144193 / 96000 : ℝ)

theorem joint_raw_card (n : ℕ) (P : ℕ → State → Prop) (out : State) {δ : ℝ}
    (hn : 1 ≤ n) (hδ : 0 ≤ δ) (hgood : GoodPrefix (sc₀ n) (joint n P) (R₀ n) out)
    (hplan : (1 - δ) * (144193 / 96000 : ℝ) * n ≤
      ∑ t ∈ Finset.range (R₀ n),
        ∑ v ∈ candidates (sc₀ n) t (run (sc₀ n) (decode out) t),
          sampling (sc₀ n) t (run (sc₀ n) (decode out) t) v) :
    (1 - (deltaStep n + (δ + truncationLoss n))) * (144193 / 96000 : ℝ) * n ≤ (out.raw.card : ℝ) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos := zero_lt_one.trans_le hnR
  have hd0 : 0 ≤ deltaStep n := Real.rpow_nonneg hnPos.le _
  have hd1 : deltaStep n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num)
  have hl0 : 0 ≤ truncationLoss n := by unfold truncationLoss; positivity
  have hpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * n = (n : ℝ) ^ (1 / 2 : ℝ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hnPos]
    norm_num
  have hmass : truncationLoss n * (144193 / 96000 : ℝ) * n =
      (R₀ n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    unfold truncationLoss
    rw [div_mul_cancel₀ _ (by norm_num), mul_assoc, hpow]
  have hsum := sum_roundExpTrunc_ge_sub_sqrt n (fun t => run (sc₀ n) (decode out) t)
  have hplan' : (1 - (δ + truncationLoss n)) * (144193 / 96000 : ℝ) * n ≤
      ∑ t ∈ Finset.range (R₀ n), roundExpTrunc n t (run (sc₀ n) (decode out) t) := by
    calc
      _ = (1 - δ) * (144193 / 96000 : ℝ) * n - (R₀ n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← hmass]
        ring
      _ ≤ _ := (sub_le_sub_right hplan _).trans hsum
  exact certified_raw_card_of_step_and_plan n out _ hd0 (add_nonneg hδ hl0) hd1
    (fun t ht => stepAccept_drawn n t (decode out) (hgood t ht).2) hplan'

/-- The original stopped estimates enter as unconditional first-failure
masses. The raw-round Chernoff bound and the truncation loss contribute no
additional hypotheses. -/
theorem certified_target_of_aggregate_estimates
    (P : ℕ → ℕ → State → Prop) (pBad δplan : ℕ → ℝ) {Cw : ℝ} (hCw : 0 ≤ Cw)
    (hBadLimit : Tendsto pBad atTop (𝓝 0)) (hPlanLimit : Tendsto δplan atTop (𝓝 0))
    (hBad : ∀ᶠ n in atTop, (∑ t ∈ Finset.range (R₀ n), failureMass n (P n) t) ≤ pBad n)
    (hPlan : ∀ᶠ n in atTop, 0 ≤ δplan n ∧ ∀ out : State,
      GoodPrefix (sc₀ n) (P n) (R₀ n) out →
        (1 - δplan n) * (144193 / 96000 : ℝ) * n ≤
          ∑ t ∈ Finset.range (R₀ n),
            ∑ v ∈ candidates (sc₀ n) t (run (sc₀ n) (decode out) t),
              sampling (sc₀ n) t (run (sc₀ n) (decode out) t) v)
    (hWeights : ∀ᶠ n in atTop, ∀ t < R₀ n, ∀ s,
      Reachable (sc₀ n) t 0 initial s → GoodPrefix (sc₀ n) (P n) t s →
      ∃ D Q : ℝ, 0 ≤ D ∧ 0 ≤ Q ∧ D + Q ≤ Cw * Real.log (n : ℝ) ∧
        (∀ w ∈ candidates (sc₀ n) t s, candidateActiveWeight (sc₀ n) t s w ≤ D) ∧
        (∀ w ∈ candidates (sc₀ n) t s, candidateCodegreeWeight (sc₀ n) t s w ≤ Q) ∧
        hittingWeight (sc₀ n) t s ((sc₀ n).rectangle t) ≤ 2 * (n : ℝ)) :
    ∀ᶠ n in atTop, GridDensityTarget.target n := by
  have hsetup := certifiedSchedule_setup cutoff0 eta0
  let good (n : ℕ) (t : ℕ) := GoodPrefix (sc₀ n) (joint n (P n)) t
  let totalBad n := pBad n + (R₀ n : ℝ) * stepBudget n
  let rawLoss n := deltaStep n + (δplan n + truncationLoss n)
  let delLoss (n : ℕ) := 2 * B0 * (Cw * Real.log (n : ℝ)) * (n : ℝ) ^ (-eta0 / 5)
  have htBad : Tendsto totalBad atTop (𝓝 0) := by
    simpa only [totalBad, stepBudget, add_zero] using hBadLimit.add step_concentration_sum_tendsto_zero
  have htRaw : Tendsto rawLoss atTop (𝓝 0) := by
    have hstep : Tendsto deltaStep atTop (𝓝 0) := tendsto_natCast_rpow_neg_atTop (by norm_num)
    simpa only [rawLoss, add_zero] using hstep.add (hPlanLimit.add truncationLoss_tendsto_zero)
  have htDel : Tendsto delLoss atTop (𝓝 0) := by
    have he : delLoss = fun (n : ℕ) => (2 * B0 * Cw) * ((n : ℝ) ^ (-eta0 / 5) * Real.log n) := by
      funext n
      dsimp only [delLoss]
      ring
    rw [he]
    exact deletion_error_tendsto_zero eta0_pos
  refine eventually_target_of_estimates sc₀ R₀ (fun n => good n (R₀ n))
    totalBad rawLoss delLoss htBad htRaw htDel hsetup ?_ ?_ ?_
  · filter_upwards [hsetup, hBad, eventually_ge_atTop (1 : ℕ)] with n hs hb hn
    exact (sub_le_sub_left (add_le_add hb le_rfl) 1).trans
      (joint_good_survival n (P n) hn hs.2.2.1 hs.2.2.2)
  · filter_upwards [hPlan, eventually_ge_atTop (1 : ℕ)] with n hp hn
    intro out hg
    exact joint_raw_card n (P n) out hn hp.1 hg (hp.2 out (goodPrefix_joint_left n (P n) hg))
  · filter_upwards [hsetup, hWeights, certifiedSchedule_mass_le_B0, eventually_ge_atTop (1 : ℕ)] with
      n hs hw hm hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact certified_deleted_expectation_le cutoff0 n hnR eta0_pos B0_nonneg hCw (good n)
      hs.2.2.1 hs.2.2.2 (goodPrefix_mono (sc₀ n) (joint n (P n))) hm
      (fun t ht s hr hg => hw t ht s hr (goodPrefix_joint_left n (P n) hg))

end NibbleAggregateClosure
