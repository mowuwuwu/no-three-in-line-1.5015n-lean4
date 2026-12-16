import NibbleG4FirstFailure
import NibbleBitCentering
import NibbleG4FreedmanRates

/-! Unified stopping-time Freedman first-failure engine for Section 4.4–4.6:
1. `eventually_stoppedFailureMass_le_of_bitExposure`: packages
   `NibbleG4FirstFailure.stoppedFailureMass_le_freedman_add`,
   `NibbleBitCentering.roundExposurePath_value` / `_variation_le`,
   `NibbleBitCentering.accumulated_drift_le`, and
   `NibbleG4FreedmanRates.eventually_g4_tail_of_variation_rates` into a single
   first-failure tail `≤ 2 * n^(-25) + P(exception)` for any observable whose
   centered bit-exposure martingale satisfies a cumulative drift bound and
   a predictable weighted variation bound along good histories.
2. `stoppedFailureMass_le_of_union_bound`: bridges `NibbleFirstFailureUnion`
   (`stoppedFailureMass_le_finset`) for family-indexed predicates with a uniform
   cardinality cap.
3. `eventually_sum_componentMass_le_of_per_round`: sums a per-round
   `O(n^(-A))` bound over `t < certifiedRounds eta0 n` and proves convergence to `0`. -/

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleGammaSystem
open NibbleBitExposure NibbleBitRoundLaw NibbleBitCentering
open NibbleG4FirstFailure NibbleG4FreedmanRates NibbleFirstFailureUnion NibbleAggregateClosure
open NibbleConcreteInstantiation CertificateScheduleSetup NibbleAsymptoticRates
open NibbleReplayHistory NibbleConcreteG1G2G3G4Defs
open Filter
open scoped BigOperators Topology Classical

namespace NibbleFreedmanFirstFailure

attribute [local irreducible] certifiedSchedule

section BitExposureEngine

/-- Full-round state evolution along `roundExposurePath`: after `k` bit steps,
the physical state is `transition sc q st.state bits`, and `longSurvival` remains
nonnegative. -/
theorem roundExposurePath_nonneg (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (q : ℕ) (st : ExposureState sc) (x : sc.grid → Bool) :
    ∀ v, 0 ≤ (roundExposurePath sc order hk active score q st x k).state.longSurvival v :=
  (roundExposurePath sc order hk active score q st x k).nonneg

/-- **Unified Bit-Exposure Freedman First-Failure Theorem.**
Given a schedule `sc`, round `t`, common good prefix `P`, target check `Q`,
and a predictable bit-exposure martingale `(active, score)` with flip bound `M`,
predictable variation budget `V`, and deviation threshold `boundary > 0`:
if on every reachable exposure path `out` of `t + 1` rounds where `GoodPrefix sc P t out.state`,
`¬ Q (t + 1) out.state`, and `¬ exception out.state` all hold, we have
`|out.value| ≥ boundary` and `out.variation ≤ V`, then
`stoppedFailureMass sc P Q t ≤ 2 * exp(-min(boundary^2 / V, boundary / M) / 4) + P(exception)`.

This directly wraps `NibbleG4FirstFailure.stoppedFailureMass_le_freedman_add` with
clean hypotheses tailored to `certifiedSchedule cutoff0 eta0 n`. -/
theorem stoppedFailureMass_le_of_bitExposure (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (P Q : ℕ → State → Prop) (exception : State → Prop)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (t : ℕ) (M V boundary : ℝ) (hM : 0 < M) (hV : 0 < V) (hb : 0 < boundary)
    (hflip : ∀ r s i x, |score r s (Function.update x i true) -
      score r s (Function.update x i false)| ≤ M)
    (hpath : ∀ out, bitReachable sc order hk active score (k * (t + 1)) 0
        (initialExposure sc) out →
      GoodPrefix sc P t out.state → ¬ Q (t + 1) out.state → ¬ exception out.state →
      boundary ≤ |out.value| ∧ out.variation ≤ V) :
    stoppedFailureMass sc P Q t ≤
      2 * Real.exp (-(min (boundary ^ 2 / V) (boundary / M)) / 4) +
      expectationFrom sc (fun out => if exception out then 1 else 0) (t + 1) 0 initial :=
  stoppedFailureMass_le_freedman_add sc order hk active score P Q exception
    hinc hshort t M V boundary hM hV hb hflip hpath

/-- Explicit-constant variant of `eventually_certified_stoppedFailureMass_le_of_bitExposure`,
allowing arbitrary positive constants `CM, CV > 0` in `M n ≤ CM * (log n)^jumpLogs * n^(-eta0/8)`
and `V n ≤ CV * (log n)^varLogs * n^(-eta0/8)`. -/
theorem eventually_certified_stoppedFailureMass_le_of_bitExposure_const
    (P Q : ℕ → ℕ → State → Prop) (exception : ℕ → ℕ → State → Prop)
    (active : ∀ n, ℕ → ExposureState (certifiedSchedule cutoff0 eta0 n) → Bool)
    (score : ∀ n, ℕ → State → ((certifiedSchedule cutoff0 eta0 n).grid → Bool) → ℝ)
    (M V boundary : ℕ → ℝ) (jumpLogs varLogs : ℕ) {CM CV c β : ℝ}
    (hc : 0 < c) (hβmax : β ≤ eta0 / 18)
    (hcaps : ∀ᶠ n : ℕ in atTop,
      0 < M n ∧ M n ≤ CM * (Real.log (n : ℝ)) ^ jumpLogs * (n : ℝ) ^ (-(eta0 / 8)) ∧
      0 < V n ∧ V n ≤ CV * (Real.log (n : ℝ)) ^ varLogs * (n : ℝ) ^ (-(eta0 / 8)) ∧
      c * (n : ℝ) ^ (-β) ≤ boundary n)
    (hflip : ∀ᶠ n : ℕ in atTop, ∀ r s i x,
      |score n r s (Function.update x i true) - score n r s (Function.update x i false)| ≤ M n)
    (hpath : ∀ᶠ n : ℕ in atTop, ∀ t < certifiedRounds eta0 n,
      ∀ (k : ℕ) (order : Fin k ≃ (certifiedSchedule cutoff0 eta0 n).grid) (hk : 0 < k),
        ∀ out, bitReachable (certifiedSchedule cutoff0 eta0 n) order hk (active n) (score n)
            (k * (t + 1)) 0 (initialExposure (certifiedSchedule cutoff0 eta0 n)) out →
          GoodPrefix (certifiedSchedule cutoff0 eta0 n) (P n) t out.state →
          ¬ Q n (t + 1) out.state → ¬ exception n t out.state →
          boundary n ≤ |out.value| ∧ out.variation ≤ V n) :
    ∀ᶠ n : ℕ in atTop, ∀ t < certifiedRounds eta0 n,
      stoppedFailureMass (certifiedSchedule cutoff0 eta0 n) (P n) (Q n) t ≤
        2 * (n : ℝ) ^ (-25 : ℝ) +
        expectationFrom (certifiedSchedule cutoff0 eta0 n)
          (fun out => if exception n t out then 1 else 0) (t + 1) 0 initial := by
  have htail := eventually_g4_tail_of_variation_rates M V boundary jumpLogs varLogs hc hβmax hcaps
  filter_upwards [htail, hcaps, hflip, hpath,
    certifiedSchedule_setup cutoff0 eta0, eventually_gt_atTop (1 : ℕ)]
    with n htail_n caps hflip_n hpath_n hs hn1
  obtain ⟨hM, _, hV, _, hbd⟩ := caps
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn1
  have hpos_pow : 0 < c * (n : ℝ) ^ (-β) :=
    mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans hnR) _)
  have hb_pos : 0 < boundary n := hpos_pow.trans_le hbd
  have hk_pos : 0 < (certifiedSchedule cutoff0 eta0 n).grid.card := by
    have hne : (certifiedSchedule cutoff0 eta0 n).grid.Nonempty := by
      have h0 : (0, 0) ∈ (certifiedSchedule cutoff0 eta0 n).grid := by
        rw [hs.2.1]
        simp [RawNibbleTarget.grid, Finset.mem_product]
        omega
      exact ⟨(0, 0), h0⟩
    exact Finset.card_pos.mpr hne
  let order : Fin (certifiedSchedule cutoff0 eta0 n).grid.card ≃
      (certifiedSchedule cutoff0 eta0 n).grid :=
    (Finset.equivFin (certifiedSchedule cutoff0 eta0 n).grid).symm
  intro t ht
  have hbase := stoppedFailureMass_le_of_bitExposure (certifiedSchedule cutoff0 eta0 n)
    order hk_pos (active n) (score n) (P n) (Q n) (exception n t)
    hs.2.2.1 hs.2.2.2 t (M n) (V n) (boundary n)
    hM hV hb_pos hflip_n (hpath_n t ht (certifiedSchedule cutoff0 eta0 n).grid.card order hk_pos)
  exact hbase.trans (add_le_add htail_n le_rfl)

/-- **Asymptotic Bit-Exposure First-Failure Bound (`O(n^(-25))` tail).**
Combines `stoppedFailureMass_le_of_bitExposure` with
`NibbleG4FreedmanRates.eventually_g4_tail_of_variation_rates` on `certifiedSchedule cutoff0 eta0 n`:
whenever `M n, V n ≤ O((log n)^m * n^(-eta0/8))` and `boundary n ≥ c * n^(-β)` (`β ≤ eta0/18`),
the Freedman exponential term is bounded by `2 * n^(-25)` uniformly over all `t < R₀ n`. -/
theorem eventually_certified_stoppedFailureMass_le_of_bitExposure
    (P Q : ℕ → ℕ → State → Prop) (exception : ℕ → ℕ → State → Prop)
    (active : ∀ n, ℕ → ExposureState (certifiedSchedule cutoff0 eta0 n) → Bool)
    (score : ∀ n, ℕ → State → ((certifiedSchedule cutoff0 eta0 n).grid → Bool) → ℝ)
    (M V boundary : ℕ → ℝ) (jumpLogs varLogs : ℕ) {c β : ℝ}
    (hc : 0 < c) (hβmax : β ≤ eta0 / 18)
    (hcaps : ∀ᶠ n : ℕ in atTop,
      0 < M n ∧ M n ≤ (Real.log (n : ℝ)) ^ jumpLogs * (n : ℝ) ^ (-(eta0 / 8)) ∧
      0 < V n ∧ V n ≤ (Real.log (n : ℝ)) ^ varLogs * (n : ℝ) ^ (-(eta0 / 8)) ∧
      c * (n : ℝ) ^ (-β) ≤ boundary n)
    (hflip : ∀ᶠ n : ℕ in atTop, ∀ r s i x,
      |score n r s (Function.update x i true) - score n r s (Function.update x i false)| ≤ M n)
    (hpath : ∀ᶠ n : ℕ in atTop, ∀ t < certifiedRounds eta0 n,
      ∀ (k : ℕ) (order : Fin k ≃ (certifiedSchedule cutoff0 eta0 n).grid) (hk : 0 < k),
        ∀ out, bitReachable (certifiedSchedule cutoff0 eta0 n) order hk (active n) (score n)
            (k * (t + 1)) 0 (initialExposure (certifiedSchedule cutoff0 eta0 n)) out →
          GoodPrefix (certifiedSchedule cutoff0 eta0 n) (P n) t out.state →
          ¬ Q n (t + 1) out.state → ¬ exception n t out.state →
          boundary n ≤ |out.value| ∧ out.variation ≤ V n) :
    ∀ᶠ n : ℕ in atTop, ∀ t < certifiedRounds eta0 n,
      stoppedFailureMass (certifiedSchedule cutoff0 eta0 n) (P n) (Q n) t ≤
        2 * (n : ℝ) ^ (-25 : ℝ) +
        expectationFrom (certifiedSchedule cutoff0 eta0 n)
          (fun out => if exception n t out then 1 else 0) (t + 1) 0 initial := by
  have hcaps' : ∀ᶠ n : ℕ in atTop,
      0 < M n ∧ M n ≤ 1 * (Real.log (n : ℝ)) ^ jumpLogs * (n : ℝ) ^ (-(eta0 / 8)) ∧
      0 < V n ∧ V n ≤ 1 * (Real.log (n : ℝ)) ^ varLogs * (n : ℝ) ^ (-(eta0 / 8)) ∧
      c * (n : ℝ) ^ (-β) ≤ boundary n := by
    filter_upwards [hcaps] with n h
    exact ⟨h.1, by simpa only [one_mul] using h.2.1, h.2.2.1,
      by simpa only [one_mul] using h.2.2.2.1, h.2.2.2.2⟩
  exact eventually_certified_stoppedFailureMass_le_of_bitExposure_const
    P Q exception active score M V boundary jumpLogs varLogs hc hβmax hcaps' hflip hpath

theorem bitExposure_bounded_of_active_gap (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (N : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (hgap : ∀ r st j, j < k → active (k * r + j) st = true →
      |BernoulliDoobExposure.gap (roundProbs sc r st.state) (revealed order (k * r + j)) st.bits
        (coordinate order hk (k * r + j)) (score r st.state)| ≤ M) :
    FiniteFreedman.BoundedProcess (bitLaw sc order) (bitAdvance sc order hk active score)
      (fun _ st => st.value) (fun _ st => st.variation) N M := by
  let p (t : ℕ) (st : ExposureState sc) := roundProbs sc (t / k) st.state
  let g (t : ℕ) (st : ExposureState sc) : ℝ :=
    if active t st then
      BernoulliDoobExposure.gap (p t st) (revealed order t) st.bits
        (coordinate order hk t) (score (t / k) st.state)
    else 0
  refine FiniteFreedman.boundedProcess_prefixBernoulli p (fun t _ => revealed order t)
    (fun _ st => st.bits) (fun t _ => coordinate order hk t) active g
    (bitAdvance sc order hk active score) (fun _ st => st.value) (fun _ st => st.variation)
    N M hM
    (fun t _ st => roundProbs_nonneg sc (t / k) st.state (hinc _) (hshort _) st.nonneg)
    (fun t _ st => roundProbs_le_one sc (t / k) st.state)
    (fun t _ _ => coordinate_fresh order hk t) ?_ ?_ ?_
  · intro t _ st
    dsimp only [g]
    by_cases ha : active t st = true
    · rw [ite_eq_left ha]
      have hdiv : k * (t / k) + t % k = t := Nat.div_add_mod t k
      have hlt : t % k < k := Nat.mod_lt t hk
      have h' := hgap (t / k) st (t % k) hlt (by simpa only [hdiv] using ha)
      simpa only [hdiv, p] using h'
    · rw [ite_eq_right ha, abs_zero]
      exact hM
  · intro t _ st x
    dsimp only [bitAdvance, g, p]
    by_cases ha : active t st = true
    · simp [ha]
    · simp [ha, BernoulliVariance.increment]
  · intro t _ st x
    dsimp only [bitAdvance, g, p]
    by_cases ha : active t st = true
    · simp [ha]
    · simp [ha]

/-- Variant of `stoppedFailureMass_le_of_bitExposure` where the one-bit `gap`
bound `≤ M` only needs to hold when `active (k * r + j) st = true`. -/
theorem stoppedFailureMass_le_of_active_gap (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool) (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (P Q : ℕ → State → Prop) (exception : State → Prop)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (t : ℕ) (M V boundary : ℝ) (hM : 0 < M) (hV : 0 < V) (hb : 0 < boundary)
    (hgap : ∀ r st j, j < k → active (k * r + j) st = true →
      |BernoulliDoobExposure.gap (roundProbs sc r st.state) (revealed order (k * r + j)) st.bits
        (coordinate order hk (k * r + j)) (score r st.state)| ≤ M)
    (hpath : ∀ out, bitReachable sc order hk active score (k * (t + 1)) 0
        (initialExposure sc) out →
      GoodPrefix sc P t out.state → ¬ Q (t + 1) out.state → ¬ exception out.state →
      boundary ≤ |out.value| ∧ out.variation ≤ V) :
    stoppedFailureMass sc P Q t ≤
      2 * Real.exp (-(min (boundary ^ 2 / V) (boundary / M)) / 4) +
      expectationFrom sc (fun out => if exception out then 1 else 0) (t + 1) 0 initial := by
  classical
  let event := fun out => (GoodPrefix sc P t out ∧ ¬ Q (t + 1) out) ∧ ¬ exception out
  let hit (_ : ℕ) (st : ExposureState sc) :=
    (boundary ≤ st.value ∧ st.variation ≤ V) ∨ (boundary ≤ -st.value ∧ st.variation ≤ V)
  have hterm (out : ExposureState sc)
      (hr : bitReachable sc order hk active score (k * (t + 1)) 0 (initialExposure sc) out) :
      (if event out.state then (1 : ℝ) else 0) ≤
        @ite ℝ (hit (k * (t + 1)) out) (Classical.propDecidable _) 1 0 := by
    by_cases he : event out.state
    · obtain ⟨hd, hv⟩ := hpath out hr he.1.1 he.1.2 he.2
      have hh : hit (k * (t + 1)) out := by
        by_cases h : 0 ≤ out.value
        · exact Or.inl ⟨by simpa only [abs_of_nonneg h] using hd, hv⟩
        · exact Or.inr ⟨by simpa only [abs_of_nonpos (le_of_not_ge h)] using hd, hv⟩
      simp [he, hh]
    · rw [ite_eq_right he]
      split <;> norm_num
  have hround := round_terminal_probability_le_bit_hitting sc order hk active score hinc hshort
    (fun out => if event out then 1 else 0) (fun _ => by split <;> norm_num) hit (t + 1) hterm
  have htail : expectationFrom sc (fun out => if event out then 1 else 0) (t + 1) 0 initial ≤
      2 * Real.exp (-(min (boundary ^ 2 / V) (boundary / M)) / 4) :=
    hround.trans (FiniteFreedman.freedman_two_sided
      (bitExposure_bounded_of_active_gap sc order hk active score (k * (t + 1)) M hM.le
        hinc hshort hgap)
      rfl rfl hb hV hM)
  refine le_trans ?_ (add_le_add htail (le_refl _))
  unfold stoppedFailureMass
  rw [← expectationFrom_add]
  apply NibbleReachableExpectation.expectationFrom_le_of_reachable sc _ _ (t + 1) 0 initial
    (fun j _ _ => hinc j) (fun j _ _ => hshort j) (fun _ => zero_le_one)
  intro out _
  by_cases hf : GoodPrefix sc P t out ∧ ¬ Q (t + 1) out <;>
    by_cases he : exception out <;> simp [event, hf, he]

/-- Explicit-constant asymptotic variant of `stoppedFailureMass_le_of_active_gap`. -/
theorem eventually_certified_stoppedFailureMass_le_of_active_gap_const
    (P Q : ℕ → ℕ → State → Prop) (exception : ℕ → ℕ → State → Prop)
    (active : ∀ n, ℕ → ExposureState (certifiedSchedule cutoff0 eta0 n) → Bool)
    (score : ∀ n, ℕ → State → ((certifiedSchedule cutoff0 eta0 n).grid → Bool) → ℝ)
    (M V boundary : ℕ → ℝ) (jumpLogs varLogs : ℕ) {CM CV c β : ℝ}
    (hc : 0 < c) (hβmax : β ≤ eta0 / 18)
    (hcaps : ∀ᶠ n : ℕ in atTop,
      0 < M n ∧ M n ≤ CM * (Real.log (n : ℝ)) ^ jumpLogs * (n : ℝ) ^ (-(eta0 / 8)) ∧
      0 < V n ∧ V n ≤ CV * (Real.log (n : ℝ)) ^ varLogs * (n : ℝ) ^ (-(eta0 / 8)) ∧
      c * (n : ℝ) ^ (-β) ≤ boundary n)
    (hgap : ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (order : Fin k ≃ (certifiedSchedule cutoff0 eta0 n).grid)
      (hk : 0 < k) r st j, j < k → active n (k * r + j) st = true →
        |BernoulliDoobExposure.gap (roundProbs (certifiedSchedule cutoff0 eta0 n) r st.state)
          (revealed order (k * r + j)) st.bits (coordinate order hk (k * r + j))
          (score n r st.state)| ≤ M n)
    (hpath : ∀ᶠ n : ℕ in atTop, ∀ t < certifiedRounds eta0 n,
      ∀ (k : ℕ) (order : Fin k ≃ (certifiedSchedule cutoff0 eta0 n).grid) (hk : 0 < k),
        ∀ out, bitReachable (certifiedSchedule cutoff0 eta0 n) order hk (active n) (score n)
            (k * (t + 1)) 0 (initialExposure (certifiedSchedule cutoff0 eta0 n)) out →
          GoodPrefix (certifiedSchedule cutoff0 eta0 n) (P n) t out.state →
          ¬ Q n (t + 1) out.state → ¬ exception n t out.state →
          boundary n ≤ |out.value| ∧ out.variation ≤ V n) :
    ∀ᶠ n : ℕ in atTop, ∀ t < certifiedRounds eta0 n,
      stoppedFailureMass (certifiedSchedule cutoff0 eta0 n) (P n) (Q n) t ≤
        2 * (n : ℝ) ^ (-25 : ℝ) +
        expectationFrom (certifiedSchedule cutoff0 eta0 n)
          (fun out => if exception n t out then 1 else 0) (t + 1) 0 initial := by
  have htail := eventually_g4_tail_of_variation_rates M V boundary jumpLogs varLogs hc hβmax hcaps
  filter_upwards [htail, hcaps, hgap, hpath,
    certifiedSchedule_setup cutoff0 eta0, eventually_gt_atTop (1 : ℕ)]
    with n htail_n caps hgap_n hpath_n hs hn1
  obtain ⟨hM, _, hV, _, hbd⟩ := caps
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn1
  have hpos_pow : 0 < c * (n : ℝ) ^ (-β) :=
    mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans hnR) _)
  have hb_pos : 0 < boundary n := hpos_pow.trans_le hbd
  have hk_pos : 0 < (certifiedSchedule cutoff0 eta0 n).grid.card := by
    have hne : (certifiedSchedule cutoff0 eta0 n).grid.Nonempty := by
      have h0 : (0, 0) ∈ (certifiedSchedule cutoff0 eta0 n).grid := by
        rw [hs.2.1]
        simp [RawNibbleTarget.grid, Finset.mem_product]
        omega
      exact ⟨(0, 0), h0⟩
    exact Finset.card_pos.mpr hne
  let order : Fin (certifiedSchedule cutoff0 eta0 n).grid.card ≃
      (certifiedSchedule cutoff0 eta0 n).grid :=
    (Finset.equivFin (certifiedSchedule cutoff0 eta0 n).grid).symm
  intro t ht
  have hbase := stoppedFailureMass_le_of_active_gap (certifiedSchedule cutoff0 eta0 n)
    order hk_pos (active n) (score n) (P n) (Q n) (exception n t)
    hs.2.2.1 hs.2.2.2 t (M n) (V n) (boundary n)
    hM hV hb_pos (hgap_n _ order hk_pos)
    (hpath_n t ht (certifiedSchedule cutoff0 eta0 n).grid.card order hk_pos)
  exact hbase.trans (add_le_add htail_n le_rfl)

private theorem eventually_polylog_le_power_general (m : ℕ) {C c β γ : ℝ}
    (hc : 0 < c) (hexp : β < γ) :
    ∀ᶠ n : ℕ in atTop, C * (Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-γ) ≤ c * (n : ℝ) ^ (-β) := by
  have ht := (tendsto_log_pow_mul_rpow_neg_atTop m (sub_pos.mpr hexp)).const_mul C
  have he : Tendsto (fun n : ℕ => C * ((Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-(γ - β)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht
  filter_upwards [he.eventually_le_const hc, eventually_gt_atTop (0 : ℕ)] with n h hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ = C * (Real.log (n : ℝ)) ^ m * ((n : ℝ) ^ (-(γ - β)) * (n : ℝ) ^ (-β)) := by
      rw [← Real.rpow_add hnR, show -(γ - β) + -β = -γ by ring]
    _ = C * ((Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-(γ - β))) * (n : ℝ) ^ (-β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hnR.le _)

/-- General-exponent Freedman tail bound: works for any `β < γM` and `2 * β < γV`. -/
theorem eventually_g4_tail_of_general_rates
    (M V threshold : ℕ → ℝ) (jumpLogs varLogs : ℕ) {CM CV c β γM γV : ℝ}
    (hc : 0 < c) (hβM : β < γM) (hβV : 2 * β < γV)
    (hcaps : ∀ᶠ n : ℕ in atTop,
      0 < M n ∧ M n ≤ CM * (Real.log (n : ℝ)) ^ jumpLogs * (n : ℝ) ^ (-γM) ∧
      0 < V n ∧ V n ≤ CV * (Real.log (n : ℝ)) ^ varLogs * (n : ℝ) ^ (-γV) ∧
      c * (n : ℝ) ^ (-β) ≤ threshold n) :
    ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-(min (threshold n ^ 2 / V n) (threshold n / M n)) / 4) ≤
      2 * (n : ℝ) ^ (-25 : ℝ) := by
  have hm := eventually_polylog_le_power_general (jumpLogs + 3) (C := 4 * CM) (c := c) hc hβM
  have hv := eventually_polylog_le_power_general (varLogs + 3) (C := 4 * CV) (c := c ^ 2)
    (by positivity) hβV
  apply NibbleCertifiedG4Closure.eventually_freedman_g4_tail_le
  filter_upwards [hcaps, hm, hv, eventually_ge_atTop (1 : ℕ)] with n caps hmn hvn hn
  obtain ⟨hM, hmCap, hV, hvCap, hthreshold⟩ := caps
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hcoef : 0 ≤ 4 * Real.log (n : ℝ) ^ 3 := by positivity
  apply le_min
  · apply (le_div_iff₀ hV).mpr
    calc
      _ ≤ (4 * Real.log (n : ℝ) ^ 3) *
          (CV * (Real.log (n : ℝ)) ^ varLogs * (n : ℝ) ^ (-γV)) :=
        mul_le_mul_of_nonneg_left hvCap hcoef
      _ = 4 * CV * (Real.log (n : ℝ)) ^ (varLogs + 3) * (n : ℝ) ^ (-γV) := by rw [pow_add]; ring
      _ ≤ c ^ 2 * (n : ℝ) ^ (-(2 * β)) := hvn
      _ = (c * (n : ℝ) ^ (-β)) ^ 2 := by
        rw [mul_pow, pow_two ((n : ℝ) ^ (-β)), ← Real.rpow_add hnPos, show -β + -β = -(2 * β) by ring]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hthreshold 2
  · apply (le_div_iff₀ hM).mpr
    calc
      _ ≤ (4 * Real.log (n : ℝ) ^ 3) *
          (CM * (Real.log (n : ℝ)) ^ jumpLogs * (n : ℝ) ^ (-γM)) :=
        mul_le_mul_of_nonneg_left hmCap hcoef
      _ = 4 * CM * (Real.log (n : ℝ)) ^ (jumpLogs + 3) * (n : ℝ) ^ (-γM) := by rw [pow_add]; ring
      _ ≤ _ := hmn.trans hthreshold

/-- General-exponent active-gap first-failure bound. -/
theorem eventually_certified_stoppedFailureMass_le_of_active_gap_rates
    (P Q : ℕ → ℕ → State → Prop) (exception : ℕ → ℕ → State → Prop)
    (active : ∀ n, ℕ → ExposureState (certifiedSchedule cutoff0 eta0 n) → Bool)
    (score : ∀ n, ℕ → State → ((certifiedSchedule cutoff0 eta0 n).grid → Bool) → ℝ)
    (M V boundary : ℕ → ℝ) (jumpLogs varLogs : ℕ) {CM CV c β γM γV : ℝ}
    (hc : 0 < c) (hβM : β < γM) (hβV : 2 * β < γV)
    (hcaps : ∀ᶠ n : ℕ in atTop,
      0 < M n ∧ M n ≤ CM * (Real.log (n : ℝ)) ^ jumpLogs * (n : ℝ) ^ (-γM) ∧
      0 < V n ∧ V n ≤ CV * (Real.log (n : ℝ)) ^ varLogs * (n : ℝ) ^ (-γV) ∧
      c * (n : ℝ) ^ (-β) ≤ boundary n)
    (hgap : ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (order : Fin k ≃ (certifiedSchedule cutoff0 eta0 n).grid)
      (hk : 0 < k) r st j, j < k → active n (k * r + j) st = true →
        |BernoulliDoobExposure.gap (roundProbs (certifiedSchedule cutoff0 eta0 n) r st.state)
          (revealed order (k * r + j)) st.bits (coordinate order hk (k * r + j))
          (score n r st.state)| ≤ M n)
    (hpath : ∀ᶠ n : ℕ in atTop, ∀ t < certifiedRounds eta0 n,
      ∀ (k : ℕ) (order : Fin k ≃ (certifiedSchedule cutoff0 eta0 n).grid) (hk : 0 < k),
        ∀ out, bitReachable (certifiedSchedule cutoff0 eta0 n) order hk (active n) (score n)
            (k * (t + 1)) 0 (initialExposure (certifiedSchedule cutoff0 eta0 n)) out →
          GoodPrefix (certifiedSchedule cutoff0 eta0 n) (P n) t out.state →
          ¬ Q n (t + 1) out.state → ¬ exception n t out.state →
          boundary n ≤ |out.value| ∧ out.variation ≤ V n) :
    ∀ᶠ n : ℕ in atTop, ∀ t < certifiedRounds eta0 n,
      stoppedFailureMass (certifiedSchedule cutoff0 eta0 n) (P n) (Q n) t ≤
        2 * (n : ℝ) ^ (-25 : ℝ) +
        expectationFrom (certifiedSchedule cutoff0 eta0 n)
          (fun out => if exception n t out then 1 else 0) (t + 1) 0 initial := by
  have htail := eventually_g4_tail_of_general_rates M V boundary jumpLogs varLogs hc hβM hβV hcaps
  filter_upwards [htail, hcaps, hgap, hpath,
    certifiedSchedule_setup cutoff0 eta0, eventually_gt_atTop (1 : ℕ)]
    with n htail_n caps hgap_n hpath_n hs hn1
  obtain ⟨hM, _, hV, _, hbd⟩ := caps
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn1
  have hpos_pow : 0 < c * (n : ℝ) ^ (-β) :=
    mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans hnR) _)
  have hb_pos : 0 < boundary n := hpos_pow.trans_le hbd
  have hk_pos : 0 < (certifiedSchedule cutoff0 eta0 n).grid.card := by
    have hne : (certifiedSchedule cutoff0 eta0 n).grid.Nonempty := by
      have h0 : (0, 0) ∈ (certifiedSchedule cutoff0 eta0 n).grid := by
        rw [hs.2.1]
        simp [RawNibbleTarget.grid, Finset.mem_product]
        omega
      exact ⟨(0, 0), h0⟩
    exact Finset.card_pos.mpr hne
  let order : Fin (certifiedSchedule cutoff0 eta0 n).grid.card ≃
      (certifiedSchedule cutoff0 eta0 n).grid :=
    (Finset.equivFin (certifiedSchedule cutoff0 eta0 n).grid).symm
  intro t ht
  have hbase := stoppedFailureMass_le_of_active_gap (certifiedSchedule cutoff0 eta0 n)
    order hk_pos (active n) (score n) (P n) (Q n) (exception n t)
    hs.2.2.1 hs.2.2.2 t (M n) (V n) (boundary n)
    hM hV hb_pos (hgap_n _ order hk_pos)
    (hpath_n t ht (certifiedSchedule cutoff0 eta0 n).grid.card order hk_pos)
  exact hbase.trans (add_le_add htail_n le_rfl)

end BitExposureEngine

section FamilyUnionAndRoundSum

/-- Union bound over a finite index family `I` with a uniform per-element tail `ε`,
safely unfolding `stoppedFailureMass` first to prevent projection η-expansion. -/
theorem stoppedFailureMass_le_card_mul {ι : Type*} (I : Finset ι) (P : ℕ → State → Prop)
    (tests : ι → ℕ → State → Prop) (sc : Schedule) (t : ℕ) (ε : ℝ)
    (hinc : ∀ j, 0 ≤ sc.increment j) (hshort : ∀ j v, 0 ≤ sc.shortSurvival j v)
    (heach : ∀ i ∈ I, stoppedFailureMass sc P (tests i) t ≤ ε) :
    stoppedFailureMass sc P (fun q s => ∀ i ∈ I, tests i q s) t ≤ (I.card : ℝ) * ε := by
  have hunion := stoppedFailureMass_le_finset I P tests sc t hinc hshort
  refine hunion.trans ?_
  calc
    ∑ i ∈ I, stoppedFailureMass sc P (tests i) t ≤ ∑ _i ∈ I, ε := Finset.sum_le_sum heach
    _ = (I.card : ℝ) * ε := by simp

/-- Summing a uniform per-round bound `C * n^(-A)` over all certified rounds `t < R₀ n`
yields `(R₀ n : ℝ) * (C * n^(-A))` and tends to `0` whenever `eta0 / 5 < A`. -/
theorem eventually_round_sum_power_tendsto_zero {C A : ℝ} (hC : 0 ≤ C) (hA : eta0 / 5 < A) :
    Tendsto (fun n : ℕ => (certifiedRounds eta0 n : ℝ) * (C * (n : ℝ) ^ (-A))) atTop (𝓝 0) := by
  have h := certified_round_budget_tendsto_zero (η := eta0) (C := C) (b := A)
    eta0_pos hC hA
    (fun n _ => C * (n : ℝ) ^ (-A)) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (Eventually.of_forall fun n _ _ => by
      simp only [add_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (Eventually.of_forall fun _ _ _ => by simp)
  simpa only [add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

end FamilyUnionAndRoundSum

end NibbleFreedmanFirstFailure
