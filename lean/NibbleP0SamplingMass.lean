import NibbleP0Observable

/-! Total-sampling-probability quadratic variation bound for `roundExposurePath`:
    1. Generic one-round variation bound: if `active (k * r + j) stj = true → |gap| ≤ M`, then
       `(roundExposurePath ... k).variation - st.variation ≤ M^2 * ∑ z : sc.grid, roundProbs sc r st.state z`.
    2. Total sampling mass bound on `GoodPrefix`:
       `∑ z : (sc₀ n).grid, roundProbs (sc₀ n) r st z ≤ 2 * n * (sc₀ n).increment r`.
    3. Combined single-round variation bound: `≤ M^2 * (2 * n * (sc₀ n).increment r)`,
       and cumulative budget `≤ 2 * B0 * n * M^2`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds NibbleMedDirectionBudget
open NibbleCertifiedLineLoad NibbleGammaEventOne NibbleClockHorizonClosure NibbleAggregateClosure NibbleAggregatePlanClosure
open NibbleReachableExpectation NibbleMedLineGamma NibbleGammaSystem
open NibbleReplayHistory NibbleBitExposure NibbleBitRoundLaw NibbleBitCentering
open NibbleCertifiedActiveCountClosure NibbleG3shortClosure NibbleG3shortFreedman
open NibbleP0MassBridge NibbleP0RectangleBounds NibbleP0Observable
open BernoulliDoobExposure Filter
open scoped BigOperators Classical Topology

namespace NibbleP0SamplingMass

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule

private lemma roundExposurePath_state_eq (sc : Schedule) {k : ℕ}
    (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool)
    (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (r : ℕ) (st : ExposureState sc) (x : sc.grid → Bool) :
    ∀ j < k, (roundExposurePath sc order hk active score r st x j).state = st.state := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hjk
    have hm : (k * r + j) % k = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [roundExposurePath, bitAdvance, hm, show j + 1 ≠ k by omega, ite_false]
    exact ih (by omega)

/-- **Generic one-round predictable quadratic variation bound**:
    if every active coordinate step has conditional gap `|gap| ≤ M`, then the round's
    variation increment is at most `M^2 * ∑ z : sc.grid, roundProbs sc r st.state z`,
    regardless of whether `active` stops early mid-round. -/
theorem roundExposurePath_variation_le_mul_sum_probs
    (sc : Schedule) {k : ℕ} (order : Fin k ≃ sc.grid) (hk : 0 < k)
    (active : ℕ → ExposureState sc → Bool)
    (score : ℕ → State → (sc.grid → Bool) → ℝ)
    (r : ℕ) (st : ExposureState sc) (x : sc.grid → Bool)
    (M : ℝ) (hM : 0 ≤ M)
    (hp0 : ∀ z, 0 ≤ roundProbs sc r st.state z)
    (hp1 : ∀ z, roundProbs sc r st.state z ≤ 1)
    (hgap : ∀ j < k,
      let stj := roundExposurePath sc order hk active score r st x j
      active (k * r + j) stj = true →
      |gap (roundProbs sc r st.state) (revealed order (k * r + j)) stj.bits
        (coordinate order hk (k * r + j)) (score r st.state)| ≤ M) :
    (roundExposurePath sc order hk active score r st x k).variation - st.variation ≤
      M ^ 2 * ∑ z : sc.grid, roundProbs sc r st.state z := by
  set path := roundExposurePath sc order hk active score r st x
  set p := roundProbs sc r st.state
  have hstep : ∀ m ≤ k,
      (path m).variation - st.variation ≤
        M ^ 2 * ∑ j ∈ Finset.range m,
          if hj : j < k then p (order ⟨j, hj⟩) else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [path, roundExposurePath]
    | succ m ih =>
      intro hmk
      have hm_lt : m < k := by omega
      have hdiv : (k * r + m) / k = r := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hm_lt, add_zero]
      have hmod : (k * r + m) % k = m := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm_lt]
      have hst_m : (path m).state = st.state :=
        roundExposurePath_state_eq sc order hk active score r st x m hm_lt
      have hcoord : coordinate order hk (k * r + m) = order ⟨m, hm_lt⟩ := by
        simp only [coordinate, hmod]
      have hvar_succ : (path (m + 1)).variation = (path m).variation +
          if active (k * r + m) (path m) then
            p (order ⟨m, hm_lt⟩) * (1 - p (order ⟨m, hm_lt⟩)) *
              (gap p (revealed order (k * r + m)) (path m).bits (order ⟨m, hm_lt⟩)
                (score r st.state)) ^ 2
          else 0 := by
        change (bitAdvance sc order hk active score (k * r + m) (path m) x).variation = _
        simp only [bitAdvance, hdiv, hst_m, hcoord]
        rfl
      have hinc_le : (path (m + 1)).variation - (path m).variation ≤
          M ^ 2 * p (order ⟨m, hm_lt⟩) := by
        rw [hvar_succ, add_sub_cancel_left]
        split_ifs with hact
        · have hg := hgap m hm_lt hact
          rw [hcoord] at hg
          have hg2 : (gap p (revealed order (k * r + m)) (path m).bits (order ⟨m, hm_lt⟩)
              (score r st.state)) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hg 2
          have hp_nn : 0 ≤ p (order ⟨m, hm_lt⟩) := hp0 _
          have h1p_le : 1 - p (order ⟨m, hm_lt⟩) ≤ 1 := by linarith [hp_nn]
          have h1p_nn : 0 ≤ 1 - p (order ⟨m, hm_lt⟩) := by linarith [hp1 (order ⟨m, hm_lt⟩)]
          have hprod_le : p (order ⟨m, hm_lt⟩) * (1 - p (order ⟨m, hm_lt⟩)) ≤ p (order ⟨m, hm_lt⟩) :=
            mul_le_of_le_one_right hp_nn h1p_le
          calc
            p (order ⟨m, hm_lt⟩) * (1 - p (order ⟨m, hm_lt⟩)) *
                (gap p (revealed order (k * r + m)) (path m).bits (order ⟨m, hm_lt⟩)
                  (score r st.state)) ^ 2
              ≤ p (order ⟨m, hm_lt⟩) * M ^ 2 :=
                mul_le_mul hprod_le hg2 (sq_nonneg _) hp_nn
            _ = M ^ 2 * p (order ⟨m, hm_lt⟩) := by ring
        · exact mul_nonneg (sq_nonneg M) (hp0 _)
      have hih := ih (by omega)
      rw [Finset.sum_range_succ, dite_eq_left hm_lt, mul_add]
      linarith
  have hfinal := hstep k le_rfl
  have hsum_eq : (∑ j ∈ Finset.range k, if hj : j < k then p (order ⟨j, hj⟩) else 0) =
      ∑ z : sc.grid, p z := by
    have h1 : (∑ j ∈ Finset.range k, if hj : j < k then p (order ⟨j, hj⟩) else 0) =
        ∑ j : Fin k, p (order j) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < k then p (order ⟨j, hj⟩) else 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left j.isLt]
    rw [h1, Equiv.sum_comp order p]
  rwa [hsum_eq] at hfinal

/-- The sum of `roundProbs sc r st` over `sc.grid` equals the sum of `sampling sc r st`
    over `candidates sc r st`. -/
theorem sum_roundProbs_eq_sum_candidates (sc : Schedule) (r : ℕ) (st : State) :
    (∑ z : sc.grid, roundProbs sc r st z) =
      ∑ v ∈ candidates sc r st, sampling sc r st v := by
  have hsub : candidates sc r st ⊆ sc.grid :=
    fun v hv => ((mem_candidates_iff sc r st v).mp hv).1
  rw [show (∑ z : sc.grid, roundProbs sc r st z) =
      ∑ v ∈ sc.grid, sampling sc r st v by
    simpa [roundProbs] using Finset.sum_coe_sort sc.grid (fun v => sampling sc r st v)]
  symm
  refine Finset.sum_subset hsub fun v _ hvC => ?_
  simp [sampling, hvC]

/-- On a state satisfying `activeCompensatedCount n r st (errOf n)` (with `n ≥ 1`),
    the total round sampling probability is at most `2 * n * (sc₀ n).increment r`. -/
theorem sum_roundProbs_le_two_side_mul_increment {n r : ℕ} (hn1 : 1 ≤ n) (st : State)
    (hact : activeCompensatedCount n r st (errOf n)) :
    (∑ z : (sc₀ n).grid, roundProbs (sc₀ n) r st z) ≤
      2 * (n : ℝ) * (sc₀ n).increment r := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hinc_nn : 0 ≤ (sc₀ n).increment r := by
    rw [← NibbleMedLineGamma.certifiedPlan_increment_eq n r]
    exact certified_increment_nonneg n r
  rw [sum_roundProbs_eq_sum_candidates, sampling_sum_eq_compensated n r st hnR hact.2.2]
  have hW_le : hittingWeight (sc₀ n) r st ((sc₀ n).rectangle r) ≤
      (1 + errOf n) * ((((sc₀ n).rectangle r).card : ℝ) / (n : ℝ)) := hact.2.1
  have herr_le : errOf n ≤ 1 := errOf_le_one hn1
  have hrect_sub : (sc₀ n).rectangle r ⊆ (sc₀ n).grid :=
    certifiedSchedule_rectangle_subset_grid n r
  have hgrid_card : ((sc₀ n).grid).card = n * n := by
    rw [sc₀_grid_eq n]
    simp [RawNibbleTarget.grid]
  have hcard_le : (((sc₀ n).rectangle r).card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card hrect_sub).trans hgrid_card.le
  have hmu_le : (((sc₀ n).rectangle r).card : ℝ) / (n : ℝ) ≤ (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    exact hcard_le
  have hW_le2 : hittingWeight (sc₀ n) r st ((sc₀ n).rectangle r) ≤ 2 * (n : ℝ) := by
    have hmu_nn : 0 ≤ (((sc₀ n).rectangle r).card : ℝ) / (n : ℝ) := by positivity
    calc
      hittingWeight (sc₀ n) r st ((sc₀ n).rectangle r)
        ≤ (1 + errOf n) * ((((sc₀ n).rectangle r).card : ℝ) / (n : ℝ)) := hW_le
      _ ≤ 2 * ((((sc₀ n).rectangle r).card : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hmu_nn
      _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hmu_le zero_le_two
  calc
    (sc₀ n).increment r * hittingWeight (sc₀ n) r st ((sc₀ n).rectangle r)
      ≤ (sc₀ n).increment r * (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hW_le2 hinc_nn
    _ = 2 * (n : ℝ) * (sc₀ n).increment r := by ring

/-- **GoodPrefix version**: for any reachable state `st` at round `r` satisfying
    `GoodPrefix (sc₀ n) (P n) r st`, `∑ z, roundProbs ≤ 2 * n * (sc₀ n).increment r`. -/
theorem sum_roundProbs_le_of_goodPrefix {n r : ℕ} (hn1 : 1 ≤ n) (st : State)
    (hreach : Reachable (sc₀ n) r 0 initial st)
    (hgp : GoodPrefix (sc₀ n) (P n) r st) :
    (∑ z : (sc₀ n).grid, roundProbs (sc₀ n) r st z) ≤
      2 * (n : ℝ) * (sc₀ n).increment r := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hact : activeCompensatedCount n r st (errOf n) := by
    cases r with
    | zero =>
      have hst0 : st = initial := by
        simpa [run] using (reachable_replay (sc₀ n) 0 st hreach).symm
      subst hst0
      exact activeCompensatedCount_mono n 0 initial (errOf_nonneg n)
        (activeCompensatedCount_initial n hnR)
    | succ k =>
      have hPk : P n (k + 1) st := by
        have h := hgp k (Nat.lt_succ_self k)
        rwa [reachable_replay (sc₀ n) (k + 1) st hreach] at h
      exact hPk Comp.p0 (by simp [compSet])
  exact sum_roundProbs_le_two_side_mul_increment hn1 st hact

/-- **Cumulative total-sampling variation budget**:
    summing `M^2 * (2 * n * (sc₀ n).increment r)` over any prefix `r < S` is at most
    `2 * B0 * n * M^2`. -/
theorem sum_sampling_variation_budget_le {n : ℕ} (hn1 : 1 ≤ n) (S : ℕ) (M : ℝ) :
    ∑ r ∈ Finset.range S, M ^ 2 * (2 * (n : ℝ) * (sc₀ n).increment r) ≤
      2 * B0 * (n : ℝ) * M ^ 2 := by
  have hrew : (∑ r ∈ Finset.range S, M ^ 2 * (2 * (n : ℝ) * (sc₀ n).increment r)) =
      (M ^ 2 * (2 * (n : ℝ))) * ∑ r ∈ Finset.range S, (sc₀ n).increment r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hrew]
  have hsum : ∑ r ∈ Finset.range S, (sc₀ n).increment r ≤ B0 :=
    certifiedSchedule_prefix_increment_le_B0 n S hn1
  have hcoeff_nn : 0 ≤ M ^ 2 * (2 * (n : ℝ)) := by positivity
  calc
    M ^ 2 * (2 * (n : ℝ)) * ∑ r ∈ Finset.range S, (sc₀ n).increment r
      ≤ M ^ 2 * (2 * (n : ℝ)) * B0 := mul_le_mul_of_nonneg_left hsum hcoeff_nn
    _ = 2 * B0 * (n : ℝ) * M ^ 2 := by ring

end NibbleP0SamplingMass
