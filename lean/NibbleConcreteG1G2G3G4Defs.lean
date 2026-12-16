import NibbleRawCountClosure
import CertificateChordIntegral

/-! Concrete schedule parameters, unconditional backward-monotone `GoodPrefix`
history predicates, and multi-round `expectationFrom` union bounds for
`(G1, G2, G3, G4)` on `CertificateScheduleSetup.certifiedSchedule`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw RawNibbleOutputHistory
open NibbleReplayHistory NibbleGlobalStop NibbleReachableExpectation
open NibbleConcreteInstantiation CertificateScheduleSetup NibblePlanBounds
open NibbleRoundClosures NibbleRawCountClosure NibbleAsymptoticAssembly
open Filter
open scoped BigOperators Topology Classical

namespace NibbleConcreteG1G2G3G4Defs

section ConcreteScheduleParameters

noncomputable def eta0 : ℝ := 1 / 1000

/-- Exact upper density of the M96 certificate. -/
noncomputable def densityBound0 : ℝ := 1459 / 500

/-- One more than the required ceiling at `eta0`, giving strict exponent slack. -/
def cutoff0 : ℕ := 291800000001

noncomputable def aStar0 (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (eta0 / 4)⌉₊

noncomputable def B0 : ℝ := (certifiedStages.map NibbleRectanglePlan.RectangleStage.density).sum

theorem eta0_pos : 0 < eta0 := by
  unfold eta0
  norm_num

theorem cutoff0_excess_exponent_gt : (20 : ℝ) < eta0 ^ 2 * cutoff0 / (5000 * densityBound0) := by
  norm_num [eta0, cutoff0, densityBound0]

theorem eventually_cutoff0_le_aStar0 : ∀ᶠ n : ℕ in atTop, cutoff0 ≤ aStar0 n := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (eta0 / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by unfold eta0; norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_atTop.mp hlim (cutoff0 : ℝ)] with n hn
  exact_mod_cast hn.trans (Nat.le_ceil ((n : ℝ) ^ (eta0 / 4)))

theorem aStar0_le_side {n : ℕ} (hn : 1 ≤ n) : aStar0 n ≤ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply Nat.ceil_le.mpr
  calc
    _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num [eta0])
    _ = _ := Real.rpow_one _

theorem alpha_le_one_sub_eta0 : (249 : ℝ) / 250 ≤ 1 - eta0 := by
  unfold eta0
  norm_num

theorem B0_nonneg : 0 ≤ B0 :=
  List.sum_nonneg fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact certifiedStages_density_nonneg r hr

theorem certifiedSchedule_mass_le_B0 :
    ∀ᶠ n in atTop,
      (∑ t ∈ Finset.range (certifiedRounds eta0 n),
        (certifiedSchedule cutoff0 eta0 n).increment t) ≤ B0 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have h := subdividedSchedule_clock_le (certifiedStages.map (NibbleRectanglePlan.latticeStage n))
    cutoff0 (η := eta0) n (certifiedRounds eta0 n) hn1 (fun s hs => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      exact certifiedStages_density_nonneg r hr)
  simpa only [List.map_map, Function.comp_def, B0, certifiedSchedule, certifiedStages,
    NibbleRectanglePlan.rectangleSchedule, NibbleRectanglePlan.latticeStage] using h

end ConcreteScheduleParameters

section GoodPrefixReplay

/-- Prefix-good predicate using `decode s`: holds at `(t, s)` iff `P (r + 1)`
holds on the replayed prefix `run sc (decode s) (r + 1)` for every `r < t`. -/
def GoodPrefix (sc : Schedule) (P : ℕ → State → Prop) (t : ℕ) (s : State) : Prop :=
  ∀ r < t, P (r + 1) (run sc (decode s) (r + 1))

theorem goodPrefix_zero (sc : Schedule) (P : ℕ → State → Prop) :
    GoodPrefix sc P 0 initial := by
  intro r hr
  exact absurd hr (Nat.not_lt_zero r)

/-- `decode (transition sc t s bits)` agrees with `decode s` on every round `j < t`,
unconditionally for all `s : State` (even unreachable states). -/
theorem decode_transition_eq_of_lt (sc : Schedule) (t : ℕ) (s : State)
    (bits : sc.grid → Bool) {j : ℕ} (hj : j < t) :
    decode (transition sc t s bits) j = decode s j := by
  funext v
  unfold decode transition advance
  dsimp only
  by_cases hv : v ∈ drawn sc t s (liftBits sc.grid bits)
  · have hnot : v ∉ s.raw :=
      Finset.disjoint_left.mp (drawn_disjoint_raw sc t s (liftBits sc.grid bits)) hv
    have hne : t + 1 ≠ j := by omega
    have hne2 : t ≠ j := by omega
    simp [hv, hnot, hne2]
  · simp [hv]

theorem run_decode_transition_eq_of_le (sc : Schedule) (t : ℕ) (s : State)
    (bits : sc.grid → Bool) {k : ℕ} (hk : k ≤ t) :
    run sc (decode (transition sc t s bits)) k = run sc (decode s) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < t := hk
    change advance sc k (run sc (decode (transition sc t s bits)) k)
        (decode (transition sc t s bits) k) =
      advance sc k (run sc (decode s) k) (decode s k)
    rw [ih hk_lt.le, decode_transition_eq_of_lt sc t s bits hk_lt]

/-- Unconditional backward monotonicity of `GoodPrefix` for all `t, s, bits`. -/
theorem goodPrefix_mono (sc : Schedule) (P : ℕ → State → Prop) (t : ℕ) (s : State)
    (bits : sc.grid → Bool)
    (h : GoodPrefix sc P (t + 1) (transition sc t s bits)) :
    GoodPrefix sc P t s := by
  intro r hr
  have hr1 : r + 1 ≤ t := hr
  have h1 := h r (Nat.lt_succ_of_lt hr)
  rwa [run_decode_transition_eq_of_le sc t s bits hr1] at h1

/-- At the target round the guard checks only preceding rounds, so paths
whose first failure is at the target remain in the event being estimated. -/
def goodBefore (sc : Schedule) (P : ℕ → State → Prop) (target t : ℕ) (s : State) : Prop :=
  GoodPrefix sc P (min t (target - 1)) s

theorem goodBefore_mono (sc : Schedule) (P : ℕ → State → Prop) (target t : ℕ) (s : State)
    (bits : sc.grid → Bool) (h : goodBefore sc P target (t + 1) (transition sc t s bits)) :
    goodBefore sc P target t s := by
  intro r hr
  have hrt : r + 1 ≤ t := hr.trans_le (min_le_left _ _)
  have hstep := h r (hr.trans_le (min_le_min (Nat.le_succ _) le_rfl))
  rwa [run_decode_transition_eq_of_le sc t s bits hrt] at hstep

theorem goodBefore_of_lt (sc : Schedule) (P : ℕ → State → Prop) {target t : ℕ} (ht : t < target)
    (s : State) : goodBefore sc P target t s ↔ GoodPrefix sc P t s := by
  unfold goodBefore
  rw [min_eq_left (by omega)]

theorem goodBefore_target (sc : Schedule) (P : ℕ → State → Prop) (target : ℕ) (s : State) :
    goodBefore sc P target target s ↔ GoodPrefix sc P (target - 1) s := by
  unfold goodBefore
  rw [min_eq_right (Nat.sub_le _ _)]

/-- Every point drawn in the replayed prefix `run sc (decode out) k` belongs to `out.raw`. -/
theorem run_decode_raw_subset (sc : Schedule) (out : State) (k : ℕ) :
    (run sc (decode out) k).raw ⊆ out.raw := by
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih =>
    intro v hv
    change v ∈ (run sc (decode out) k).raw ∪ drawn sc k (run sc (decode out) k) (decode out k) at hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact ih hv
    · have hbit : decode out k v = true := (Finset.mem_filter.mp hv).2
      unfold decode at hbit
      exact (decide_eq_true_eq.mp hbit).1

end GoodPrefixReplay

section ExpectationUnionBound

theorem expectationFrom_add (sc : Schedule) (f g : State → ℝ) (n t : ℕ) (s : State) :
    expectationFrom sc (fun out => f out + g out) n t s =
      expectationFrom sc f n t s + expectationFrom sc g n t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    unfold expectationFrom
    simp_rw [ih, mul_add, Finset.sum_add_distrib]

theorem expectationFrom_tower (sc : Schedule) (f : State → ℝ) (q t : ℕ) (s : State) :
    expectationFrom sc (fun s_q =>
        ∑ bits : sc.grid → Bool, roundLaw sc (t + q) s_q bits * f (transition sc (t + q) s_q bits))
        q t s =
      expectationFrom sc f (q + 1) t s := by
  induction q generalizing t s with
  | zero =>
    simp [expectationFrom]
  | succ q ih =>
    change (∑ bits0 : sc.grid → Bool, roundLaw sc t s bits0 *
      expectationFrom sc (fun s_q =>
        ∑ bits : sc.grid → Bool, roundLaw sc (t + (q + 1)) s_q bits *
          f (transition sc (t + (q + 1)) s_q bits)) q (t + 1) (transition sc t s bits0)) = _
    have hcongr : ∀ bits0 : sc.grid → Bool,
        expectationFrom sc (fun s_q =>
          ∑ bits : sc.grid → Bool, roundLaw sc (t + (q + 1)) s_q bits *
            f (transition sc (t + (q + 1)) s_q bits)) q (t + 1) (transition sc t s bits0) =
        expectationFrom sc f (q + 1) (t + 1) (transition sc t s bits0) := by
      intro bits0
      simpa only [Nat.add_assoc, Nat.add_comm 1 q] using ih (t + 1) (transition sc t s bits0)
    simp_rw [hcongr]
    rfl

/-- Multi-round `expectationFrom` union bound for `GoodPrefix`:
`1 - ∑ q < R, P(GoodPrefix q ∧ ¬ P (q+1)) ≤ P(GoodPrefix R)`. -/
theorem expectationFrom_goodPrefix_ge_one_sub_sum (sc : Schedule) (P : ℕ → State → Prop)
    (hinc : ∀ t, 0 ≤ sc.increment t) (hshort : ∀ t v, 0 ≤ sc.shortSurvival t v)
    (R : ℕ) :
    1 - ∑ q ∈ Finset.range R,
        expectationFrom sc (fun out =>
          if GoodPrefix sc P q out ∧ ¬ P (q + 1) out then (1 : ℝ) else 0) (q + 1) 0 initial ≤
      expectationFrom sc (fun out => if GoodPrefix sc P R out then (1 : ℝ) else 0) R 0 initial := by
  have hcomp : ∀ r : ℕ,
      expectationFrom sc (fun out => if GoodPrefix sc P r out then (0 : ℝ) else 1) r 0 initial ≤
        ∑ q ∈ Finset.range r,
          expectationFrom sc (fun out =>
            if GoodPrefix sc P q out ∧ ¬ P (q + 1) out then (1 : ℝ) else 0) (q + 1) 0 initial := by
    intro r
    induction r with
    | zero =>
      simp [expectationFrom, goodPrefix_zero]
    | succ r ih =>
      rw [Finset.sum_range_succ]
      have hstep :
          expectationFrom sc (fun out => if GoodPrefix sc P (r + 1) out then (0 : ℝ) else 1)
              (r + 1) 0 initial ≤
            expectationFrom sc (fun out => if GoodPrefix sc P r out then (0 : ℝ) else 1) r 0 initial +
            expectationFrom sc (fun out =>
              if GoodPrefix sc P r out ∧ ¬ P (r + 1) out then (1 : ℝ) else 0) (r + 1) 0 initial := by
        rw [← expectationFrom_tower sc (fun out => if GoodPrefix sc P (r + 1) out then (0 : ℝ) else 1) r 0 initial]
        rw [← expectationFrom_tower sc (fun out => if GoodPrefix sc P r out ∧ ¬ P (r + 1) out then (1 : ℝ) else 0) r 0 initial]
        rw [← expectationFrom_add]
        refine expectationFrom_le_of_reachable sc _ _ r 0 initial
          (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one) ?_
        intro s hs
        have hs_run : ∃ bs, s = run sc bs r := by
          have hgen : ∀ n t bs0 out, Reachable sc n t (run sc bs0 t) out →
              ∃ bs, out = run sc bs (t + n) := by
            intro n
            induction n with
            | zero =>
              intro t bs0 out hout
              exact ⟨bs0, hout⟩
            | succ n ihn =>
              intro t bs0 out ⟨b, _, hnext⟩
              let bs1 : ℕ → Point → Bool := fun k => if k = t then liftBits sc.grid b else bs0 k
              have htr : transition sc t (run sc bs0 t) b = run sc bs1 (t + 1) := by
                simp only [transition, run]
                rw [run_congr sc bs0 bs1 t (fun k hk => by simp [bs1, hk.ne])]
                simp [bs1]
              rw [htr] at hnext
              obtain ⟨bs, hbs⟩ := ihn (t + 1) bs1 out hnext
              exact ⟨bs, by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hbs⟩
          simpa only [Nat.zero_add] using hgen r 0 (fun _ _ => false) s hs
        have hlong_s : ∀ v, 0 ≤ s.longSurvival v := by
          rcases hs_run with ⟨bs, rfl⟩
          exact run_longSurvival_nonneg sc bs r
        have hsum_eq : (if GoodPrefix sc P r s then (0 : ℝ) else 1) =
            ∑ bits : sc.grid → Bool, roundLaw sc (0 + r) s bits *
              (if GoodPrefix sc P r s then (0 : ℝ) else 1) := by
          rw [← Finset.sum_mul, roundLaw_sum, one_mul]
        rw [hsum_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun bits _ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_
          (roundLaw_nonneg sc (0 + r) s bits (hinc (0 + r)) (hshort (0 + r)) hlong_s)
        simp only [Nat.zero_add]
        by_cases hgr : GoodPrefix sc P r s
        · by_cases hp : P (r + 1) (transition sc r s bits)
          · have hgr1 : GoodPrefix sc P (r + 1) (transition sc r s bits) := by
              intro j hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
              · have h1 := hgr j hj_lt
                rwa [run_decode_transition_eq_of_le sc r s bits (by omega)]
              · rw [hj_eq]
                rcases hs_run with ⟨bs, rfl⟩
                let bs' : ℕ → Point → Bool := fun k =>
                  if k = r then liftBits sc.grid bits else bs k
                have htrans : transition sc r (run sc bs r) bits = run sc bs' (r + 1) := by
                  simp only [transition, run]
                  rw [run_congr sc bs bs' r (fun k hk => by simp [bs', hk.ne])]
                  simp [bs']
                rw [htrans, replay_eq sc bs' (le_refl (r + 1)), ← htrans]
                exact hp
            simp only [hgr1, ↓reduceIte, hgr, zero_add]
            split_ifs <;> norm_num
          · have hgr_tr : GoodPrefix sc P r (transition sc r s bits) := by
              intro j hj
              have h1 := hgr j hj
              rwa [run_decode_transition_eq_of_le sc r s bits (by omega)]
            simp only [hgr_tr, hp, not_false_eq_true, and_self, ↓reduceIte, hgr, zero_add]
            split_ifs <;> norm_num
        · simp only [hgr, ↓reduceIte]
          split_ifs <;> norm_num
      exact hstep.trans (add_le_add ih le_rfl)
  have hone : expectationFrom sc (fun out => if GoodPrefix sc P R out then (1 : ℝ) else 0) R 0 initial +
      expectationFrom sc (fun out => if GoodPrefix sc P R out then (0 : ℝ) else 1) R 0 initial = 1 := by
    rw [← expectationFrom_add]
    convert expectationFrom_one sc R 0 initial using 2
    funext out
    by_cases h : GoodPrefix sc P R out <;> simp [h]
  linarith [hcomp R]

end ExpectationUnionBound

section RawStepAndPlanClosures

theorem certified_sampling_eq_ratio (n t : ℕ) (s : State) (v : Point)
    (hn : 1 ≤ (n : ℝ)) (hv : v ∈ candidates (certifiedSchedule cutoff0 eta0 n) t s)
    (hZ : (n : ℝ) ^ (-((249 : ℝ) / 250) - eta0 / 10) ≤
      compensator (certifiedSchedule cutoff0 eta0 n) t s v) :
    sampling (certifiedSchedule cutoff0 eta0 n) t s v =
        (certifiedSchedule cutoff0 eta0 n).increment t /
          ((n : ℝ) * compensator (certifiedSchedule cutoff0 eta0 n) t s v) ∧
      sampling (certifiedSchedule cutoff0 eta0 n) t s v ≤ (n : ℝ) ^ (-(11 * eta0 / 10)) := by
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
    exact_mod_cast this
  have hside : (certifiedSchedule cutoff0 eta0 n).side = n := rfl
  have hinc := certifiedSchedule_increment_le cutoff0 eta0 n t hn_pos
  have hres := NibbleSamplingScale.sampling_unclipped_and_le
    (certifiedSchedule cutoff0 eta0 n) t s v hv
    (by simpa only [hside] using hn) eta0_pos alpha_le_one_sub_eta0
    (by simpa only [hside] using hinc)
    (by simpa only [hside] using hZ)
  simpa only [hside] using hres

/-- Reconstructs the terminal raw cardinality density bound `(1 - (δ_step + δ_plan)) * (144193 / 96000) * n ≤ out.raw.card`
from per-round `drawn.card` lower bounds on `run sc (decode out) t` and the plan sum lower bound. -/
theorem certified_raw_card_of_step_and_plan (n : ℕ) (out : State)
    {δ_step δ_plan : ℝ} (roundExp : ℕ → ℝ)
    (hstep0 : 0 ≤ δ_step) (hplan0 : 0 ≤ δ_plan) (hstep1 : δ_step ≤ 1)
    (hround : ∀ t < certifiedRounds eta0 n,
      (1 - δ_step) * roundExp t ≤
        ((drawn (certifiedSchedule cutoff0 eta0 n) t
          (run (certifiedSchedule cutoff0 eta0 n) (decode out) t) (decode out t)).card : ℝ))
    (hplan : (1 - δ_plan) * (144193 / 96000 : ℝ) * n ≤
      ∑ t ∈ Finset.range (certifiedRounds eta0 n), roundExp t) :
    (1 - (δ_step + δ_plan)) * (144193 / 96000 : ℝ) * n ≤ (out.raw.card : ℝ) := by
  let sc := certifiedSchedule cutoff0 eta0 n
  let R := certifiedRounds eta0 n
  have hsum_le : ∑ t ∈ Finset.range R, (1 - δ_step) * roundExp t ≤
      ((run sc (decode out) R).raw.card : ℝ) := by
    have h1 := NibbleRawCountBridge.raw_card_ge_sum_of_reachable sc (decode out) R
      (fun t => (1 - δ_step) * roundExp t) (fun t ht => hround t ht)
    exact h1
  have hcard_le : ((run sc (decode out) R).raw.card : ℝ) ≤ (out.raw.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (run_decode_raw_subset sc out R)
  have hraw_ge : (1 - δ_step) * (∑ t ∈ Finset.range R, roundExp t) ≤ (out.raw.card : ℝ) := by
    rw [Finset.mul_sum]
    exact hsum_le.trans hcard_le
  exact raw_card_density_of_step_and_plan_errors hstep0 hplan0 hstep1 hraw_ge hplan

end RawStepAndPlanClosures

end NibbleConcreteG1G2G3G4Defs
