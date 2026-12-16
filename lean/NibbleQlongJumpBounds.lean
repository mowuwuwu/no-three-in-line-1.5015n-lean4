import NibbleQlongExceptions

/-! Part 2c (`Event3FutureRectangleException` + `QlongJumpAndVariationBounds`) of the
    unconditional `Comp.qlong` closure:
    1. Same-round Event-3 exception `qlongEx3` and tail `qlongEx3_prob_le` on future
       rectangles `R_i`, `R_j` (controlling the 4th branch of `vertexAffected`).
    2. Explicit constants `CM_qlong`, `CV_qlong` and active one-bit jump bound
       `qlong_active_gap_le` + single-round conditional quadratic variation increment bound
       `qlong_round_variation_increment_le` bridging `longPairObservable_flip_le` and
       `longPairObservable_flip_le_futureLineWeight` to `stoppedFailureMass_le_of_active_gap`. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds
open NibbleGammaEventOne NibbleMedInputs NibbleClosuresG2Conflict
open NibbleCertifiedLongExposure NibbleCertifiedLineLoad
open NibbleConcreteEventOneClosure NibbleConcreteG2Closure
open NibbleG4FirstFailure NibbleFirstFailureUnion
open NibbleAggregateClosure NibbleAggregatePlanClosure NibbleReachableExpectation
open NibbleAsymptoticRates NibbleReplayHistory NibbleMedLineGamma NibbleG1aEventOne
open NibbleCertifiedG4MedClosure NibbleG1G2OverlapClosure NibbleYovG2LineClosure
open NibbleLongHarmonicObservables NibbleClockHorizonClosure NibbleShortSurvivalClosure
open NibblePhiBounds NibbleMedDirectionBudget
open NibbleG4RoundDrift NibbleG4PredictableStep NibbleG4CertifiedRoundDrift
open NibbleG4FreedmanRates NibbleFreedmanFirstFailure NibbleCqClosure
open NibbleBitExposure NibbleBitRoundLaw NibbleBitCentering
open NibbleGammaSystem NibbleGammaPairBounds NibbleReplayBridge NibbleRoundDriftProbability
open NibbleP1DirectionSplit NibbleRound0Codegree
open NibbleCertifiedActiveCountClosure NibbleG3shortClosure NibbleG3shortFreedman
open NibbleG3shortBitExposure NibbleQlongDrift NibbleQlongBitExposure NibbleQlongExceptions
open PrimitiveLineDivisors PrimitiveLineHarmonic GridCodegreeGrouping
open SubPoissonDominance SubPoissonMomentClosures
open Bench.Tier1ODE NoThreeInLine.HarmonicLine Filter
open scoped BigOperators Classical Topology

namespace NibbleQlongJumpBounds

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

private theorem certifiedPlan_cutoff (n : ℕ) : (certifiedPlan cutoff0 eta0 n).cutoff = cutoff0 := rfl

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages schedule
attribute [local irreducible] g3ShortGronwallConst certifiedVertexCap certifiedHarmonicLower
attribute [local irreducible] shortFactorCap activeCodegConst
attribute [local irreducible] qlongAConst qlongBConst qlongStepConst
attribute [local irreducible] compStepRatio wMaxConst
attribute [local irreducible] qlongLineOrder qlongActOrder

private theorem certifiedVertexCap_pos : 0 < certifiedVertexCap := by
  unfold certifiedVertexCap
  exact mul_pos zero_lt_two (pow_pos (zero_lt_one.trans_le one_le_shortFactorCap) _)

private theorem certifiedHarmonicLower_pos : 0 < certifiedHarmonicLower := by
  unfold certifiedHarmonicLower
  exact inv_pos.mpr (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one UShort_nonneg) _)

section Event3FutureRectangleException

/-- Threshold for the future-rectangle same-round Event-3 weight sum. -/
noncomputable def event3Thresh (n : ℕ) : ℝ :=
  30 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400)

/-- Local future-rectangle regularity at round `r` for target rectangles `R_i`, `R_j`. -/
def qlongFutureGood (n r i j : ℕ) (st : State) : Prop :=
  (∀ m, (m = i ∨ m = j) → ∀ pq ∈ NibbleConcreteG2Closure.g2Checks n,
    aStar0 n < stepSize pq.1 pq.2 →
    futureLineWeight n r st m (NibbleConcreteG2Closure.g2Line n pq) ≤ (n : ℝ) ^ (-(eta0 / 8))) ∧
  (∀ m, (m = i ∨ m = j) → ∀ pq ∈ NibbleConcreteG2Closure.g2Checks n,
    pq.1 ≠ pq.2 → stepSize pq.1 pq.2 ≤ aStar0 n →
    futureLineWeight n r st m (NibbleConcreteG2Closure.g2Line n pq) ≤
      (1 / (stepSize pq.1 pq.2 : ℝ)) * (n : ℝ) ^ (eta0 / 400)) ∧
  (∀ m, (m = i ∨ m = j) → ∀ z ∈ RawNibbleTarget.grid n,
    futureActiveWeight n r st m z ≤ (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400))

/-- Same-round Event-3 exception event on future rectangles `R_i`, `R_j` across rounds `r ≤ t`. -/
def qlongEx3 (n t i j : ℕ) (out : State) : Prop :=
  ∃ r ≤ t,
    let sr := run (sc₀ n) (decode out) r
    GoodPrefix (sc₀ n) (P n) r sr ∧
    ((r = 0 ∧ sr = initial) ∨ P n r sr) ∧
    qlongFutureGood n r i j sr ∧
    ∃ m, (m = i ∨ m = j) ∧
      ∃ z ∈ activeVertices n r,
        OpenFlipWitness.IsOpen (sr.raw : Set Point) z ∧
        event3Thresh n <
          WeightedBernoulliChernoff.score
            (event3Weight (sc₀ n) r sr z ((sc₀ n).rectangle m))
            (fun u => decode out r u.val)

/-- Explicit positive constant for `offDiagPairMass` on a future rectangle `R_m`. -/
noncomputable def offDiagFutureConst : ℝ :=
  ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) +
    8 * g3K + 8 + 16 + 1 + 16

theorem offDiagFutureConst_pos : 0 < offDiagFutureConst := by
  unfold offDiagFutureConst
  have h1 : 0 ≤ ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [g3ShortK_nonneg, Real.exp_pos UShort])
  have h2 : 0 ≤ 8 * g3K := mul_nonneg (by norm_num) g3K_nonneg
  linarith

attribute [local irreducible] offDiagFutureConst

private theorem futureLineWeight_dir_le_of_futureGood {n r i j m : ℕ} {st : State}
    (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival r v) (hlong : ∀ v, 0 ≤ st.longSurvival v)
    (hfg : qlongFutureGood n r i j st) (hm : m = i ∨ m = j)
    {z : Point} (hzG : z ∈ RawNibbleTarget.grid n)
    {d : Point} (hd_s : d ∈ shortDirections n) (hd_le_a : directionSize d ≤ aStar0 n) :
    (∑ w ∈ ((sc₀ n).grid ∩ (sc₀ n).rectangle m).filter (fun w => w ≠ z ∧ detFromLine z d w = 0),
      if OpenFlipWitness.IsOpen (st.raw : Set Point) w then
        1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) ≤
      (1 / (directionSize d : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
  have hgrid := sc₀_grid_eq n
  obtain ⟨_, hd_prim, hd_pos, hd_ne⟩ := shortDirection_data hd_s
  set S := ((sc₀ n).grid ∩ (sc₀ n).rectangle m).filter (fun w => w ≠ z ∧ detFromLine z d w = 0)
  rcases S.eq_empty_or_nonempty with hemp | ⟨w0, hw0⟩
  · rw [hemp, Finset.sum_empty]
    exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hw0_mem := Finset.mem_filter.mp hw0
    have hw0G : w0 ∈ RawNibbleTarget.grid n := hgrid ▸ (Finset.mem_inter.mp hw0_mem.1).1
    have hw0z : w0 ≠ z := hw0_mem.2.1
    have hw0d : detFromLine z d w0 = 0 := hw0_mem.2.2
    have hstep_eq : stepSize z w0 = directionSize d := by
      obtain ⟨d', hd'_mem, hd'_nd, hd'_det⟩ := canonical_dir_of_pair z w0 hw0z
      obtain ⟨_, hd'_prim, hd'_or⟩ := mem_shortDirections_iff.mp hd'_mem
      have h1' : d'.1 * (w0.2 - z.2) = d'.2 * (w0.1 - z.1) := by unfold detFromLine at hd'_det; linarith
      have h2' : d.1 * (w0.2 - z.2) = d.2 * (w0.1 - z.1) := by unfold detFromLine at hw0d; linarith
      have hcross : d'.1 * d.2 = d'.2 * d.1 := by
        have ha : (w0.1 - z.1) * (d'.1 * d.2 - d'.2 * d.1) = 0 := by linear_combination d.1 * h1' - d'.1 * h2'
        have hb : (w0.2 - z.2) * (d'.1 * d.2 - d'.2 * d.1) = 0 := by linear_combination d.2 * h1' - d'.2 * h2'
        rcases mul_eq_zero.mp ha with hzx | hc
        · rcases mul_eq_zero.mp hb with hzy | hc
          · exfalso; apply hw0z; ext <;> omega
          · linarith
        · linarith
      have hnat_eq : d'.1.natAbs = d.1.natAbs ∧ d'.2.natAbs = d.2.natAbs := by
        have hmul : d'.1.natAbs * d.2.natAbs = d'.2.natAbs * d.1.natAbs := by
          have := congrArg Int.natAbs hcross
          simpa [Int.natAbs_mul] using this
        have hc1 : Nat.Coprime d'.1.natAbs d'.2.natAbs := hd'_prim
        have hc2 : Nat.Coprime d.1.natAbs d.2.natAbs := hd_prim
        have hx : d'.1.natAbs = d.1.natAbs :=
          Nat.dvd_antisymm (hc1.dvd_of_dvd_mul_left ⟨d.2.natAbs, by linarith⟩)
            (hc2.dvd_of_dvd_mul_left ⟨d'.2.natAbs, by linarith⟩)
        have hy : d'.2.natAbs = d.2.natAbs :=
          Nat.dvd_antisymm (hc1.symm.dvd_of_dvd_mul_left ⟨d.1.natAbs, by linarith⟩)
            (hc2.symm.dvd_of_dvd_mul_left ⟨d'.1.natAbs, by linarith⟩)
        exact ⟨hx, hy⟩
      have hd_or := (mem_shortDirections_iff.mp hd_s).2.2
      have hd_eq : d' = d := by
        rcases hd'_or with hx1 | rfl <;> rcases hd_or with hx1' | rfl
        · have h1eq : d'.1 = d.1 := by omega
          have h2eq : d'.2 = d.2 := mul_left_cancel₀ (by omega : d'.1 ≠ 0) (by rw [← h1eq] at hcross; linarith)
          exact Prod.ext h1eq h2eq
        · exfalso; simp at hnat_eq; omega
        · exfalso; simp at hnat_eq; omega
        · rfl
      rw [← directionSize_normalizedDirection_eq_stepSize, ← hd'_nd, hd_eq]
    have hS_sub : S ⊆ NibbleConcreteG2Closure.g2Line n (z, w0) ∩ (sc₀ n).rectangle m := by
      intro w hw
      have hw_mem := Finset.mem_filter.mp hw
      have hwGR := Finset.mem_inter.mp hw_mem.1
      have hdet_w : det z w0 w = 0 :=
        (det_eq_zero_iff_detFromLine_eq_zero hd_ne hw0z hw0d w).mpr hw_mem.2.2
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hgrid ▸ hwGR.1, hdet_w⟩, hwGR.2⟩
    have hle_flw : (∑ w ∈ S, if OpenFlipWitness.IsOpen (st.raw : Set Point) w then
        1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) ≤
        futureLineWeight n r st m (NibbleConcreteG2Closure.g2Line n (z, w0)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun w _ _ => by
        split_ifs
        · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
        · exact le_rfl
    have hline := hfg.2.1 m hm (z, w0) (Finset.mem_product.mpr ⟨hzG, hw0G⟩) hw0z.symm
      (by rw [hstep_eq]; exact hd_le_a)
    rw [hstep_eq] at hline
    exact hle_flw.trans hline

/-- Uniform upper bound `event3Weight ≤ n^(eta0 / 400)` under `qlongFutureGood`. -/
theorem event3Weight_le_of_futureGood {n r i j m : ℕ} {st : State}
    (hn1 : 1 ≤ n) (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival r v) (hlong : ∀ v, 0 ≤ st.longSurvival v)
    (hfg : qlongFutureGood n r i j st) (hm : m = i ∨ m = j)
    {z : Point} (hzG : z ∈ RawNibbleTarget.grid n) (u : (sc₀ n).grid) :
    event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m) u ≤ (n : ℝ) ^ (eta0 / 400) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hgrid := sc₀_grid_eq n
  unfold event3Weight
  by_cases hc : u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ z
  · rw [ite_eq_left hc]
    have huG : u.val ∈ RawNibbleTarget.grid n := hgrid ▸ u.2
    have hpq : (z, u.val) ∈ NibbleConcreteG2Closure.g2Checks n :=
      Finset.mem_product.mpr ⟨hzG, huG⟩
    have hsub : (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter
        (fun w => w ≠ z ∧ w ≠ u.val ∧ det z u.val w = 0) ⊆
        NibbleConcreteG2Closure.g2Line n (z, u.val) ∩ (sc₀ n).rectangle m := by
      intro w hw
      obtain ⟨hwO, _, _, hdet⟩ := Finset.mem_filter.mp hw
      have hwGR := Finset.mem_inter.mp (Finset.mem_filter.mp hwO).1
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hgrid ▸ hwGR.1, hdet⟩, hwGR.2⟩
    have hle_flw : (∑ w ∈ (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter
          (fun w => w ≠ z ∧ w ≠ u.val ∧ det z u.val w = 0),
          1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w)) ≤
        futureLineWeight n r st m (NibbleConcreteG2Closure.g2Line n (z, u.val)) := by
      unfold futureLineWeight
      calc
        _ = ∑ w ∈ (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter
              (fun w => w ≠ z ∧ w ≠ u.val ∧ det z u.val w = 0),
            if OpenFlipWitness.IsOpen (st.raw : Set Point) w then
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0 := by
            refine Finset.sum_congr rfl fun w hw => ?_
            have ho : OpenFlipWitness.IsOpen (st.raw : Set Point) w :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
            rw [ite_eq_left ho]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => by
            split_ifs
            · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort w) (hlong w)))
            · exact le_rfl
    by_cases hbig : aStar0 n < stepSize z u.val
    · have h1 := hfg.1 m hm (z, u.val) hpq hbig
      have h2 : (n : ℝ) ^ (-(eta0 / 8)) ≤ (n : ℝ) ^ (eta0 / 400) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [eta0])
      exact (hle_flw.trans h1).trans h2
    · have hle_a : stepSize z u.val ≤ aStar0 n := not_lt.mp hbig
      have h1 := hfg.2.1 m hm (z, u.val) hpq hc.2.symm hle_a
      have hss_pos : 1 ≤ stepSize z u.val := by
        have hpos : 0 < stepSize z u.val := by
          rw [← directionSize_normalizedDirection_eq_stepSize]
          obtain ⟨d, hd_s, hd_nd, _⟩ := canonical_dir_of_pair z u.val hc.2
          rw [← hd_nd]
          exact (shortDirection_data hd_s).2.2.1
        omega
      have hinv_le1 : 1 / (stepSize z u.val : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast hss_pos) (Nat.cast_nonneg _)
      have h2 : (1 / (stepSize z u.val : ℝ)) * (n : ℝ) ^ (eta0 / 400) ≤ (n : ℝ) ^ (eta0 / 400) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv_le1
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact (hle_flw.trans h1).trans h2
  · rw [ite_eq_right hc]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Future-rectangle off-diagonal pair mass bound under `P n r st` (or initial) and `qlongFutureGood`. -/
theorem offDiagPairMass_future_le :
    ∀ᶠ n : ℕ in atTop, ∀ r < R₀ n, ∀ st,
      Reachable (sc₀ n) r 0 initial st →
      ((r = 0 ∧ st = initial) ∨ P n r st) →
      ∀ i j m, (m = i ∨ m = j) → r ≤ m → m < R₀ n →
        qlongFutureGood n r i j st →
        ∀ z ∈ activeVertices n r, OpenFlipWitness.IsOpen (st.raw : Set Point) z →
          offDiagPairMass (sc₀ n) r st z ((sc₀ n).rectangle m) ≤
            offDiagFutureConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0] with n hn3 hcut hsetup
  obtain ⟨_, _, _, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have haStar_n : aStar0 n ≤ n := NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1
  have hcut_n : cutoff0 ≤ n := hcut.trans haStar_n
  have hgrid := sc₀_grid_eq n
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 400) :=
    Real.one_le_rpow hnR (by norm_num [eta0])
  intro r hr st hreach hst i j m hm hrm hmR hfg z hz_act hz_open
  have hzG : z ∈ RawNibbleTarget.grid n := activeVertices_subset_grid n r hz_act
  have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
  let f : Point → ℝ := fun u => 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st u)
  have hf_nn : ∀ u, 0 ≤ f u := fun u =>
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r u) (hlong u)))
  let A := (candidates (sc₀ n) r st).filter (fun u => u ≠ z)
  let B := (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter (fun w => w ≠ z)
  let P_fun : Point × Point → ℝ := fun p => if p.1 ≠ p.2 then f p.1 * f p.2 else 0
  have hP_nn : ∀ p, 0 ≤ P_fun p := fun p => by
    dsimp only [P_fun]; split_ifs
    · exact mul_nonneg (hf_nn p.1) (hf_nn p.2)
    · exact le_rfl
  let pairSet := (A ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ det z p.1 p.2 = 0)
  have hod_eq : offDiagPairMass (sc₀ n) r st z ((sc₀ n).rectangle m) = ∑ p ∈ pairSet, P_fun p := by
    unfold offDiagPairMass event3Weight
    have h1 : (∑ u : (sc₀ n).grid, f u.val *
        (if u.val ∈ candidates (sc₀ n) r st ∧ u.val ≠ z then
          ∑ w ∈ (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter
            (fun w => w ≠ z ∧ w ≠ u.val ∧ det z u.val w = 0), f w else 0)) =
        ∑ u ∈ A, ∑ w ∈ B, if u ≠ w ∧ det z u w = 0 then P_fun (u, w) else 0 := by
      have hsub : A ⊆ (sc₀ n).grid := fun u hu =>
        ((mem_candidates_iff _ _ _ _).mp (Finset.mem_filter.mp hu).1).1
      rw [Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
      trans ∑ u ∈ (sc₀ n).grid,
          if u ∈ candidates (sc₀ n) r st ∧ u ≠ z then
            f u * ∑ w ∈ (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter
              (fun w => w ≠ z ∧ w ≠ u ∧ det z u w = 0), f w
          else 0
      · rw [Finset.sum_attach ((sc₀ n).grid) (fun u => f u *
          (if u ∈ candidates (sc₀ n) r st ∧ u ≠ z then
            ∑ w ∈ (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter
              (fun w => w ≠ z ∧ w ≠ u ∧ det z u w = 0), f w else 0))]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> simp
      · rw [← Finset.sum_filter]
        have hfilt : (sc₀ n).grid.filter (fun u => u ∈ candidates (sc₀ n) r st ∧ u ≠ z) = A := by
          ext u; simp only [A, Finset.mem_filter, and_iff_right_iff_imp]
          exact fun h => ((mem_candidates_iff _ _ _ _).mp h.1).1
        rw [hfilt]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        have hB_eq : (openInRectangle (sc₀ n) st ((sc₀ n).rectangle m)).filter
            (fun w => w ≠ z ∧ w ≠ u ∧ det z u w = 0) =
            B.filter (fun w => u ≠ w ∧ det z u w = 0) := by
          ext w; simp only [B, Finset.mem_filter]; constructor
          · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3.symm, h4⟩
          · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, h3.symm, h4⟩
        rw [hB_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : u ≠ w ∧ det z u w = 0
        · simp [h, h.1, P_fun]
        · simp [h]
    rw [h1]
    unfold pairSet
    rw [Finset.sum_filter (s := A ×ˢ B), Finset.sum_product]
  let Ad : Point → Finset Point := fun d => A.filter (fun u => detFromLine z d u = 0)
  let Bd : Point → Finset Point := fun d => B.filter (fun w => detFromLine z d w = 0)
  have hcover : pairSet ⊆ (shortDirections n).biUnion (fun d => Ad d ×ˢ Bd d) := by
    intro p hp
    obtain ⟨hpAB, _, hdet⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hpAB
    have hp1z : p.1 ≠ z := (Finset.mem_filter.mp hpA).2
    have hp1G : p.1 ∈ RawNibbleTarget.grid n :=
      hgrid ▸ ((mem_candidates_iff _ _ _ _).mp (Finset.mem_filter.mp hpA).1).1
    obtain ⟨d, hd_s, hd_nd, hd_det⟩ := canonical_dir_of_pair z p.1 hp1z
    obtain ⟨_, hd_prim, hd_pos, hd_ne⟩ := shortDirection_data hd_s
    have hd_lt : directionSize d < n := hd_nd ▸ directionSize_normalizedDirection_lt
      ((RawNibbleTarget.mem_grid_iff n z).mp hzG) ((RawNibbleTarget.mem_grid_iff n p.1).mp hp1G) hp1z
    have hd_n : d ∈ shortDirections n :=
      mem_shortDirections_iff.mpr ⟨hd_lt.le, hd_prim, (mem_shortDirections_iff.mp hd_s).2.2⟩
    have hp2d : detFromLine z d p.2 = 0 :=
      (det_eq_zero_iff_detFromLine_eq_zero hd_ne hp1z hd_det p.2).mp hdet
    exact Finset.mem_biUnion.mpr ⟨d, hd_n, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hpA, hd_det⟩, Finset.mem_filter.mpr ⟨hpB, hp2d⟩⟩⟩
  have hbi : offDiagPairMass (sc₀ n) r st z ((sc₀ n).rectangle m) ≤
      ∑ d ∈ shortDirections n, ∑ p ∈ Ad d ×ˢ Bd d, P_fun p := by
    rw [hod_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => hP_nn _).trans
      (sum_biUnion_le_of_nonneg _ _ P_fun hP_nn)
  have hblock_mul : ∀ d : Point,
      (∑ p ∈ Ad d ×ˢ Bd d, P_fun p) ≤
        hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d) *
          (∑ w ∈ ((sc₀ n).grid ∩ (sc₀ n).rectangle m).filter (fun w => w ≠ z ∧ detFromLine z d w = 0),
            if OpenFlipWitness.IsOpen (st.raw : Set Point) w then f w else 0) := by
    intro d
    have hAsub : Ad d ⊆ eligible (sc₀ n) r st (lineVertices (sc₀ n).grid z d) := by
      intro u hu
      obtain ⟨huA, hud⟩ := Finset.mem_filter.mp hu
      have huC := (Finset.mem_filter.mp huA).1
      exact Finset.mem_inter.mpr ⟨huC, Finset.mem_filter.mpr ⟨((mem_candidates_iff _ _ _ _).mp huC).1, hud⟩⟩
    have hBsub : Bd d ⊆ ((sc₀ n).grid ∩ (sc₀ n).rectangle m).filter (fun w => w ≠ z ∧ detFromLine z d w = 0) := by
      intro w hw
      obtain ⟨hwB, hwd⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwO, hwz⟩ := Finset.mem_filter.mp hwB
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwO).1, hwz, hwd⟩
    have hB_le : (∑ w ∈ Bd d, f w) ≤
        ∑ w ∈ ((sc₀ n).grid ∩ (sc₀ n).rectangle m).filter (fun w => w ≠ z ∧ detFromLine z d w = 0),
          if OpenFlipWitness.IsOpen (st.raw : Set Point) w then f w else 0 := by
      calc
        _ = ∑ w ∈ Bd d, if OpenFlipWitness.IsOpen (st.raw : Set Point) w then f w else 0 := by
            refine Finset.sum_congr rfl fun w hw => ?_
            have ho : OpenFlipWitness.IsOpen (st.raw : Set Point) w :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).2
            rw [ite_eq_left ho]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hBsub fun w _ _ => by
            split_ifs
            · exact hf_nn w
            · exact le_rfl
    calc
      _ ≤ ∑ p ∈ Ad d ×ˢ Bd d, f p.1 * f p.2 := Finset.sum_le_sum fun p _ => by
            dsimp only [P_fun]; split_ifs
            · exact le_rfl
            · exact mul_nonneg (hf_nn p.1) (hf_nn p.2)
      _ = (∑ u ∈ Ad d, f u) * (∑ w ∈ Bd d, f w) := by
            rw [Finset.sum_product, Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul
            (Finset.sum_le_sum_of_subset_of_nonneg hAsub fun u _ _ => hf_nn u)
            hB_le (Finset.sum_nonneg fun w _ => hf_nn w)
            (Finset.sum_nonneg fun u _ => hf_nn u)
  let D_short := (shortDirections n).filter (fun d => directionSize d ≤ cutoff0)
  let D_med := (shortDirections n).filter (fun d => cutoff0 < directionSize d ∧ directionSize d ≤ aStar0 n)
  let D_lg := (shortDirections n).filter (fun d => aStar0 n < directionSize d)
  have hsplit_d : (∑ d ∈ shortDirections n, ∑ p ∈ Ad d ×ˢ Bd d, P_fun p) =
      (∑ d ∈ D_short, ∑ p ∈ Ad d ×ˢ Bd d, P_fun p) +
      (∑ d ∈ D_med, ∑ p ∈ Ad d ×ˢ Bd d, P_fun p) +
      (∑ d ∈ D_lg, ∑ p ∈ Ad d ×ˢ Bd d, P_fun p) := by
    rw [← Finset.sum_filter_add_sum_filter_not (shortDirections n) (fun d => directionSize d ≤ aStar0 n)]
    have hDlg : (shortDirections n).filter (fun d => ¬ directionSize d ≤ aStar0 n) = D_lg := by
      ext d; simp only [D_lg, Finset.mem_filter, not_le]
    rw [hDlg]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun d => directionSize d ≤ cutoff0)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d; simp only [D_short, Finset.mem_filter]
      exact ⟨fun ⟨⟨h, _⟩, h2⟩ => ⟨h, h2⟩, fun ⟨h, h2⟩ => ⟨⟨h, h2.trans hcut⟩, h2⟩⟩
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d; simp only [D_med, Finset.mem_filter, not_le]; tauto
  have h_lg : (∑ d ∈ D_lg, ∑ p ∈ Ad d ×ˢ Bd d, P_fun p) ≤ 16 * (1 + Real.log (n : ℝ)) + 1 := by
    let plan := certifiedPlan cutoff0 eta0 n
    have htwo : (∑ d ∈ D_lg, ∑ p ∈ Ad d ×ˢ Bd d, P_fun p) ≤
        twoHorizonLongWeight plan (aStar0 n) r r r st z r m := by
      rw [twoHorizonLongWeight_first_terminal plan (aStar0 n) r r st z r m]
      unfold D_lg
      rw [hplan_side, NibbleMedLineGamma.schedule_certifiedPlan_eq n]
      refine Finset.sum_le_sum fun d _ => ?_
      have hsub_p : (Ad d ×ˢ Bd d).filter (fun p => p.1 ≠ p.2) ⊆
          (roundLinePairs plan z d r m).filter
            (fun p => OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
              OpenFlipWitness.IsOpen (st.raw : Set Point) p.2) := by
        intro p hp
        obtain ⟨hp12, hne⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
        obtain ⟨hp1A, hp1d⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp1C, hp1z⟩ := Finset.mem_filter.mp hp1A
        have hC := (mem_candidates_iff _ _ _ _).mp hp1C
        obtain ⟨hp2B, hp2d⟩ := Finset.mem_filter.mp hp2
        obtain ⟨hp2O, hp2z⟩ := Finset.mem_filter.mp hp2B
        obtain ⟨hp2GR, ho2⟩ := Finset.mem_filter.mp hp2O
        have h2GR := Finset.mem_inter.mp hp2GR
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
          hp1z, hp2z, hne⟩, hC.2.2, ho2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hplan_grid.symm ▸ hgrid ▸ hC.1,
            certifiedPlan_rectangle_eq n r ▸ hC.2.1⟩, hp1d⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hplan_grid.symm ▸ hgrid ▸ h2GR.1,
            certifiedPlan_rectangle_eq n m ▸ h2GR.2⟩, hp2d⟩
      have h1 : (∑ p ∈ Ad d ×ˢ Bd d, P_fun p) = ∑ p ∈ (Ad d ×ˢ Bd d).filter (fun p => p.1 ≠ p.2),
          f p.1 * f p.2 := by
        rw [Finset.sum_filter]
      rw [h1]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun p _ _ =>
        mul_nonneg (hf_nn p.1) (hf_nn p.2)).trans ?_
      refine Finset.sum_le_sum fun p hp => ?_
      have hid : ∀ (s a b : ℝ), (1 / (s * a)) * (1 / (s * b)) = 1 / (s ^ 2 * a * b) :=
        fun _ _ _ => by ring
      rw [vertexHarmonic_terminal plan st.raw r p.2 (Finset.mem_filter.mp hp).2.2,
        show f p.1 * f p.2 = 1 / (((sc₀ n).side : ℝ) ^ 2 *
          compensator (sc₀ n) r st p.1 * compensator (sc₀ n) r st p.2) from hid _ _ _,
        sc₀_side_eq n]
    have hdisc : discreteLongPairWeight plan (aStar0 n) z r m ≤ 16 * (1 + Real.log (n : ℝ)) :=
      discreteLongPairWeight_le_16_qlong hn1 haStar_n z r m
    rcases hst with ⟨rfl, rfl⟩ | hP
    · rw [twoHorizonLongWeight_initial plan (aStar0 n) 0 0 z 0 m] at htwo
      linarith [htwo, hdisc]
    · have hQ := P_qlong hP z hz_act r m r le_rfl hrm le_rfl hr hmR hr
      have habs := (abs_le.mp hQ).2
      have hle1 : (n : ℝ) ^ (-(eta0 / 18)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
      linarith [htwo, hdisc, habs, hle1]
  have hhit0 : ∀ d ∈ shortDirections n,
      st = initial → r = 0 →
      hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d) ≤ 2 / (directionSize d : ℝ) := by
    intro d hd hs0 hr0
    subst hs0; subst hr0
    obtain ⟨hd_le, hd_prim, hd_pos, _⟩ := shortDirection_data hd
    unfold hittingWeight eligible
    have hcomp : ∀ u ∈ candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid z d,
        1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial u) = 1 / (n : ℝ) := by
      intro u _
      have hc : compensator (sc₀ n) 0 initial u = 1 := by
        change compensator (certifiedSchedule cutoff0 eta0 n) 0 initial u = 1
        rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n]
        exact schedule_compensator_initial _ _
      rw [hc, mul_one, sc₀_side_eq]
    rw [Finset.sum_congr rfl hcomp, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hsub : candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid z d ⊆
        lineVertices (RawNibbleTarget.grid n ∩ (sc₀ n).rectangle 0) z d := by
      intro u hu
      obtain ⟨huC, huL⟩ := Finset.mem_inter.mp hu
      have hC := (mem_candidates_iff _ _ _ _).mp huC
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hgrid ▸ hC.1, hC.2.1⟩, (Finset.mem_filter.mp huL).2⟩
    exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg n)).trans
      (lineVertices_rect_card_div_le_dir hn1 ((sc₀ n).rectangle 0) z d hd_prim hd_pos hd_le)
  have h_sh : (∑ d ∈ D_short, ∑ p ∈ Ad d ×ˢ Bd d, P_fun p) ≤
      ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) * (n : ℝ) ^ (eta0 / 400) := by
    have hDsub : D_short ⊆ shortDirections cutoff0 := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
      obtain ⟨_, hprim, hor⟩ := mem_shortDirections_iff.mp hd1
      exact mem_shortDirections_iff.mpr ⟨hd2, hprim, hor⟩
    have hfl_le : g3ShortFloor n ≤ 2 * Real.exp UShort := by
      unfold g3ShortFloor g3Floor
      have hle1 : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
      nlinarith [Real.exp_pos UShort]
    have ht_sh : ∀ d ∈ D_short,
        (∑ p ∈ Ad d ×ˢ Bd d, P_fun p) ≤ (2 * g3ShortK + 2 * Real.exp UShort) * (n : ℝ) ^ (eta0 / 400) := by
      intro d hd
      have hd_s := (Finset.mem_filter.mp hd).1
      have hd_cut := hDsub hd
      have hd_le_a : directionSize d ≤ aStar0 n := (Finset.mem_filter.mp hd).2.trans hcut
      have hfut := futureLineWeight_dir_le_of_futureGood (hshort r) hlong hfg hm hzG hd_s hd_le_a
      have hd_pos : 1 ≤ directionSize d := (shortDirection_data hd_s).2.2.1
      have hfut1 : (1 / (directionSize d : ℝ)) * (n : ℝ) ^ (eta0 / 400) ≤ (n : ℝ) ^ (eta0 / 400) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (div_le_one_of_le₀ (by exact_mod_cast hd_pos) (Nat.cast_nonneg _))
          (Real.rpow_nonneg hn_pos.le _)
      have hhit_le : hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d) ≤
          2 * g3ShortK + 2 * Real.exp UShort := by
        rcases hst with ⟨rfl, rfl⟩ | hP
        · have h0 := hhit0 d hd_s rfl rfl
          have h2le : 2 / (directionSize d : ℝ) ≤ 2 :=
            div_le_self zero_le_two (by exact_mod_cast hd_pos)
          have hexp1 : 1 ≤ Real.exp UShort := by
            simpa only [Real.exp_zero] using Real.exp_le_exp.mpr UShort_nonneg
          linarith [h0, h2le, g3ShortK_nonneg]
        · have hcard_le1 : (lineVertices (certifiedPlan cutoff0 eta0 n).grid z d ∩ st.raw).card ≤ 1 := by
            have hlt2 := open_lineSupport_card_lt_two (certifiedPlan cutoff0 eta0 n) st.raw r z hz_open d
              (by rwa [certifiedPlan_cutoff])
            have hsub_ls : lineVertices (certifiedPlan cutoff0 eta0 n).grid z d ∩ st.raw ⊆
                lineSupport st.raw z d := by
              intro x hx; obtain ⟨hxL, hxR⟩ := Finset.mem_inter.mp hx
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hz_open.1 (h ▸ hxR), hxR⟩,
                (Finset.mem_filter.mp hxL).2⟩
            exact (Finset.card_le_card hsub_ls).trans (Nat.lt_succ_iff.mp hlt2)
          have hcap := hittingWeight_le_of_G3short hcut_n (P_g3short hP) hzG hd_cut hcard_le1
          have hdiv := lineVertices_rect_card_div_le_two hn1 hcut_n
            ((certifiedPlan cutoff0 eta0 n).rectangle r) z d hd_cut
          have hc : hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d) ≤
              g3ShortK * (((lineVertices (RawNibbleTarget.grid n ∩ (certifiedPlan cutoff0 eta0 n).rectangle r) z d).card : ℝ) / (n : ℝ)) +
                g3ShortFloor n := by
            rw [hgrid]; rw [hplan_grid, hplan_side, mul_div_assoc] at hcap; exact hcap
          linarith [hc, mul_le_mul_of_nonneg_left hdiv g3ShortK_nonneg, hfl_le]
      exact (hblock_mul d).trans (mul_le_mul hhit_le (hfut.trans hfut1)
        (Finset.sum_nonneg fun w _ => by split_ifs; exact hf_nn w; exact le_rfl)
        (by linarith [g3ShortK_nonneg, Real.exp_pos UShort]))
    calc
      _ ≤ ∑ _d ∈ D_short, (2 * g3ShortK + 2 * Real.exp UShort) * (n : ℝ) ^ (eta0 / 400) :=
          Finset.sum_le_sum ht_sh
      _ = (D_short.card : ℝ) * ((2 * g3ShortK + 2 * Real.exp UShort) * (n : ℝ) ^ (eta0 / 400)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hDsub)
            (mul_nonneg (by linarith [g3ShortK_nonneg, Real.exp_pos UShort]) (Real.rpow_nonneg hn_pos.le _))
  have h_md : (∑ d ∈ D_med, ∑ p ∈ Ad d ×ˢ Bd d, P_fun p) ≤
      (8 * g3K * (1 + Real.log (n : ℝ)) + 8 + 16 * (1 + Real.log (n : ℝ))) * (n : ℝ) ^ (eta0 / 400) := by
    let D_med' := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
    have hDsub : D_med ⊆ D_med' := by
      intro d hd
      obtain ⟨hd1, h1, h2⟩ := Finset.mem_filter.mp hd
      obtain ⟨_, hprim, hor⟩ := mem_shortDirections_iff.mp hd1
      exact Finset.mem_filter.mpr ⟨mem_shortDirections_iff.mpr ⟨h2, hprim, hor⟩, h1⟩
    have ht_md : ∀ d ∈ D_med,
        (∑ p ∈ Ad d ×ˢ Bd d, P_fun p) ≤
          ((2 * g3K + 2) / (directionSize d : ℝ) ^ 2 + g3Floor n / (directionSize d : ℝ)) *
            (n : ℝ) ^ (eta0 / 400) := by
      intro d hd
      have hd_s := (Finset.mem_filter.mp hd).1
      have hd' := hDsub hd
      obtain ⟨hd_le_a, hd_prim, hd_pos, hd_ne⟩ := shortDirection_data (Finset.mem_filter.mp hd').1
      have hfut := futureLineWeight_dir_le_of_futureGood (hshort r) hlong hfg hm hzG hd_s hd_le_a
      have hhit_le : hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d) ≤
          (2 * g3K + 2) / (directionSize d : ℝ) + g3Floor n := by
        rcases hst with ⟨rfl, rfl⟩ | hP
        · have h0 := hhit0 d hd_s rfl rfl
          have h1 : 2 / (directionSize d : ℝ) ≤ (2 * g3K + 2) / (directionSize d : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [g3K_nonneg]) (Nat.cast_nonneg _)
          linarith [h0, h1, g3Floor_nonneg n]
        · have hcard_le1 : (lineVertices (certifiedPlan cutoff0 eta0 n).grid z d ∩ st.raw).card ≤ 1 := by
            by_contra! hbad
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hbad)
            obtain ⟨haL, haR⟩ := Finset.mem_inter.mp ha
            obtain ⟨hbL, hbR⟩ := Finset.mem_inter.mp hb
            have hza : a ≠ z := fun h => hz_open.1 (h ▸ haR)
            have hdet : det z a b = 0 :=
              (det_eq_zero_iff_detFromLine_eq_zero hd_ne hza (Finset.mem_filter.mp haL).2 b).mpr
                (Finset.mem_filter.mp hbL).2
            exact hz_open.2 a haR b hbR hab hdet
          have hcap := P_g3 hP z hzG d hd' hcard_le1
          have hdiv := lineVertices_rect_card_div_le_dir hn1
            ((certifiedPlan cutoff0 eta0 n).rectangle r) z d hd_prim hd_pos (hd_le_a.trans haStar_n)
          have hc : hittingWeight (sc₀ n) r st (lineVertices (sc₀ n).grid z d) ≤
              g3K * (((lineVertices (RawNibbleTarget.grid n ∩ (certifiedPlan cutoff0 eta0 n).rectangle r) z d).card : ℝ) / (n : ℝ)) +
                g3Floor n := by
            rw [hgrid]; rw [hplan_grid, hplan_side, mul_div_assoc] at hcap; exact hcap
          have h1 := mul_le_mul_of_nonneg_left hdiv g3K_nonneg
          have h2 : g3K * (2 / (directionSize d : ℝ)) ≤ (2 * g3K + 2) / (directionSize d : ℝ) := by
            have hda : (0 : ℝ) < directionSize d := by exact_mod_cast hd_pos
            rw [mul_div_assoc', mul_comm g3K 2]
            exact div_le_div_of_nonneg_right (by linarith) hda.le
          linarith [hc, h1, h2]
      have hmul := (hblock_mul d).trans (mul_le_mul hhit_le hfut
        (Finset.sum_nonneg fun w _ => by split_ifs; exact hf_nn w; exact le_rfl)
        (add_nonneg (div_nonneg (by linarith [g3K_nonneg]) (Nat.cast_nonneg _)) (g3Floor_nonneg n)))
      refine hmul.trans_eq ?_
      have hda : (directionSize d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hda]
    have hsum1 : (∑ d ∈ D_med, ∑ p ∈ Ad d ×ˢ Bd d, P_fun p) ≤
        ((∑ d ∈ D_med', (2 * g3K + 2) / (directionSize d : ℝ) ^ 2) +
         (∑ d ∈ D_med', g3Floor n / (directionSize d : ℝ))) * (n : ℝ) ^ (eta0 / 400) := by
      rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ d ∈ D_med, ((2 * g3K + 2) / (directionSize d : ℝ) ^ 2 +
              g3Floor n / (directionSize d : ℝ)) * (n : ℝ) ^ (eta0 / 400) := Finset.sum_le_sum ht_md
        _ ≤ ∑ d ∈ D_med', ((2 * g3K + 2) / (directionSize d : ℝ) ^ 2 +
              g3Floor n / (directionSize d : ℝ)) * (n : ℝ) ^ (eta0 / 400) :=
            Finset.sum_le_sum_of_subset_of_nonneg hDsub fun _ _ _ =>
              mul_nonneg (add_nonneg (div_nonneg (by linarith [g3K_nonneg]) (sq_nonneg _))
                (div_nonneg (g3Floor_nonneg n) (Nat.cast_nonneg _))) (Real.rpow_nonneg hn_pos.le _)
        _ = _ := Finset.sum_congr rfl fun _ _ => add_mul _ _ _
    have hmain : (∑ d ∈ D_med', (2 * g3K + 2) / (directionSize d : ℝ) ^ 2) ≤
        (8 * g3K + 8) * (1 + Real.log (n : ℝ)) := by
      have hsh := med_shell_sum_le (aStar0 n) cutoff0 (fun a => (2 * g3K + 2) / (a : ℝ) ^ 2)
        (fun _ _ => div_nonneg (by linarith [g3K_nonneg]) (sq_nonneg _))
      refine hsh.trans ?_
      have hsimp : (∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), 4 * (a : ℝ) * ((2 * g3K + 2) / (a : ℝ) ^ 2)) =
          (8 * g3K + 8) * ∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), (1 / (a : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha0 : (0 : ℝ) < a := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp ha).1
        field_simp [ha0.ne']; ring
      rw [hsimp]
      have hsub : Finset.Ioc cutoff0 (aStar0 n) ⊆ Finset.Icc 1 n := fun a ha => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp ha
        exact Finset.mem_Icc.mpr ⟨by omega, h2.trans haStar_n⟩
      have hharm : (∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), (1 / (a : ℝ))) ≤ 1 + Real.log (n : ℝ) := by
        have h1 : (∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), (1 / (a : ℝ))) ≤
            ∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
        have hIcc : (∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ))) = (_root_.harmonic n : ℝ) := by
          rw [_root_.harmonic, Rat.cast_sum]
          refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
          · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_Icc] at ha₁ ha₂; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro a ha; rw [Finset.mem_Icc] at ha
            have hsub' : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast Nat.sub_add_cancel ha.1
            simp [hsub']
        exact h1.trans (hIcc.le.trans (harmonic_le_one_add_log n))
      exact mul_le_mul_of_nonneg_left hharm (by linarith [g3K_nonneg])
    have hfl_m : (∑ d ∈ D_med', g3Floor n / (directionSize d : ℝ)) ≤ 8 := by
      have hsh := med_shell_sum_le (aStar0 n) cutoff0 (fun a => g3Floor n / (a : ℝ))
        (fun _ _ => div_nonneg (g3Floor_nonneg n) (Nat.cast_nonneg _))
      refine hsh.trans ?_
      have hsimp : (∑ a ∈ Finset.Ioc cutoff0 (aStar0 n), 4 * (a : ℝ) * (g3Floor n / (a : ℝ))) =
          ((Finset.Ioc cutoff0 (aStar0 n)).card : ℝ) * (4 * g3Floor n) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha0 : (0 : ℝ) < a := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp ha).1
        field_simp [ha0.ne']
      rw [hsimp]
      have hcard_le : ((Finset.Ioc cutoff0 (aStar0 n)).card : ℝ) ≤ (aStar0 n : ℝ) := by
        exact_mod_cast (show (Finset.Ioc cutoff0 (aStar0 n)).card ≤ aStar0 n by rw [Nat.card_Ioc]; omega)
      have hmul : (aStar0 n : ℝ) * g3Floor n ≤ 2 := by
        unfold g3Floor
        calc
          (aStar0 n : ℝ) * (n : ℝ) ^ (-(eta0 / 4))
            ≤ (2 * (n : ℝ) ^ (eta0 / 4)) * (n : ℝ) ^ (-(eta0 / 4)) :=
                mul_le_mul_of_nonneg_right (aStar0_le_two_rpow hn1) (Real.rpow_nonneg hn_pos.le _)
          _ = 2 := by rw [mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      have h1 : ((Finset.Ioc cutoff0 (aStar0 n)).card : ℝ) * (4 * g3Floor n) ≤
          (aStar0 n : ℝ) * (4 * g3Floor n) :=
        mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by norm_num) (g3Floor_nonneg n))
      linarith
    refine hsum1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _))
    linarith [hmain, hfl_m, h1log]
  refine hbi.trans ?_
  rw [hsplit_d]
  have hlg2 : 16 * (1 + Real.log (n : ℝ)) + 1 ≤
      (16 + 1) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
    have h1 : 16 * (1 + Real.log (n : ℝ)) + 1 ≤ (16 + 1) * (1 + Real.log (n : ℝ)) := by linarith
    have h2 : (16 + 1) * (1 + Real.log (n : ℝ)) ≤
        (16 + 1) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow_ge1 (by linarith : (0 : ℝ) ≤ (16 + 1) * (1 + Real.log (n : ℝ)))
    exact h1.trans h2
  have hsh2 : ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) * (n : ℝ) ^ (eta0 / 400) ≤
      ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) *
        (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
    have hnn : 0 ≤ ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [g3ShortK_nonneg, Real.exp_pos UShort])
    have h1 : ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) ≤
        ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) * (1 + Real.log (n : ℝ)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1log hnn
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)
  have hmd2 : (8 * g3K * (1 + Real.log (n : ℝ)) + 8 + 16 * (1 + Real.log (n : ℝ))) * (n : ℝ) ^ (eta0 / 400) ≤
      (8 * g3K + 8 + 16) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
    linarith [h1log]
  have htot : ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) *
        (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) +
      (8 * g3K + 8 + 16) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) +
      (16 + 1) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) =
      offDiagFutureConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
    unfold offDiagFutureConst; ring
  linarith [h_sh, hsh2, h_md, hmd2, h_lg, hlg2, htot]

/-- Tail bound for `qlongEx3` at horizon `t + 1` via `roundLaw_weighted_chernoff`. -/
private theorem expectationFrom_split_steps (sc : Schedule) (f : State → ℝ) :
    ∀ (a b k : ℕ) (st : State),
      expectationFrom sc f (a + b) k st =
        expectationFrom sc (fun s => expectationFrom sc f b (k + a) s) a k st := by
  intro a
  induction a with
  | zero =>
    intro b k st
    simp [expectationFrom]
  | succ a ih =>
    intro b k st
    rw [Nat.succ_add]
    simp only [expectationFrom]
    refine Finset.sum_congr rfl fun bits _ => ?_
    congr 1
    have h1 := ih b (k + 1) (transition sc k st bits)
    rwa [show k + 1 + a = k + (a + 1) by omega] at h1

/-- Tail bound for the union of the Event 3 tests. -/
theorem qlongEx3_prob_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ i j : ℕ,
      t + 1 ≤ i → t + 1 ≤ j → i < R₀ n → j < R₀ n →
      expectationFrom (sc₀ n) (fun out => if qlongEx3 n t i j out then (1 : ℝ) else 0)
          (t + 1) 0 initial ≤
        2 * (R₀ n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) := by
  have hlim : Tendsto (fun n : ℕ =>
      (Real.exp 1 * offDiagFutureConst / 30) * (n : ℝ) ^ (-eta0 / 5))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(eta0 / 5))) atTop (𝓝 0) :=
      tendsto_natCast_rpow_neg_atTop (by norm_num [eta0])
    have h1 := h0.const_mul (Real.exp 1 * offDiagFutureConst / 30)
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [show -eta0 / 5 = -(eta0 / 5) by ring]
  filter_upwards [eventually_ge_atTop (3 : ℕ), certifiedSchedule_setup cutoff0 eta0,
    offDiagPairMass_future_le, hlim.eventually_le_const (Real.exp_pos (-1))] with
    n hn3 hsetup hoff_fut hsmall
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hpow_pos : 0 < (n : ℝ) ^ (eta0 / 400) := Real.rpow_pos_of_pos hn_pos _
  intro t ht i j hti htj hiR hjR
  let good3 : ℕ → State → Prop := fun q s =>
    ∀ r < q, r < t + 1 →
      let sr := run (sc₀ n) (decode s) r
      GoodPrefix (sc₀ n) (P n) r sr →
      ((r = 0 ∧ sr = initial) ∨ P n r sr) →
      qlongFutureGood n r i j sr →
      ∀ m, (m = i ∨ m = j) →
        ∀ z ∈ activeVertices n r, OpenFlipWitness.IsOpen (sr.raw : Set Point) z →
          WeightedBernoulliChernoff.score
            (event3Weight (sc₀ n) r sr z ((sc₀ n).rectangle m))
            (fun u => decode s r u.val) ≤ event3Thresh n
  have hgood0 : good3 0 initial := fun r hr => absurd hr (Nat.not_lt_zero r)
  have hprior (r : ℕ) (st : State) (bits : (sc₀ n).grid → Bool) (hgr : good3 r st)
      (q : ℕ) (hqr : q < r) (hqt : q < t + 1) :
      let sr := run (sc₀ n) (decode (transition (sc₀ n) r st bits)) q
      GoodPrefix (sc₀ n) (P n) q sr →
      ((q = 0 ∧ sr = initial) ∨ P n q sr) →
      qlongFutureGood n q i j sr →
      ∀ m, (m = i ∨ m = j) →
        ∀ z ∈ activeVertices n q, OpenFlipWitness.IsOpen (sr.raw : Set Point) z →
          WeightedBernoulliChernoff.score
            (event3Weight (sc₀ n) q sr z ((sc₀ n).rectangle m))
            (fun u => decode (transition (sc₀ n) r st bits) q u.val) ≤ event3Thresh n := by
    dsimp only
    rw [run_decode_transition_eq_of_le (sc₀ n) r st bits hqr.le,
      decode_transition_eq_of_lt (sc₀ n) r st bits hqr]
    exact hgr q hqr hqt
  have hstep : ∀ r st, Reachable (sc₀ n) r 0 initial st → good3 r st →
      (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
        (if good3 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) ≤
        if r < t + 1 then 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) else 0 := by
    intro r st hreach hgr
    by_cases hrt : r < t + 1
    · rw [ite_eq_left hrt]
      have hrR : r < R₀ n := by omega
      have hlong := reachable_longSurvival_nonneg (sc₀ n) r 0 initial st hreach (fun _ => zero_le_one)
      let G := activeVertices n r
      by_cases hpre : GoodPrefix (sc₀ n) (P n) r st ∧ ((r = 0 ∧ st = initial) ∨ P n r st) ∧
          qlongFutureGood n r i j st
      · obtain ⟨hgp, hP0, hfg⟩ := hpre
        have hbad_sub : ∀ bits : (sc₀ n).grid → Bool,
            (if good3 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1) ≤
              (∑ z ∈ G, if OpenFlipWitness.IsOpen (st.raw : Set Point) z ∧
                  event3Thresh n < WeightedBernoulliChernoff.score
                    (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle i)) bits
                then (1 : ℝ) else 0) +
              (∑ z ∈ G, if OpenFlipWitness.IsOpen (st.raw : Set Point) z ∧
                  event3Thresh n < WeightedBernoulliChernoff.score
                    (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle j)) bits
                then (1 : ℝ) else 0) := by
          intro bits
          by_cases hg1 : good3 (r + 1) (transition (sc₀ n) r st bits)
          · rw [ite_eq_left hg1]
            exact add_nonneg
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          · rw [ite_eq_right hg1]
            have hex : ∃ m, (m = i ∨ m = j) ∧ ∃ z ∈ G, OpenFlipWitness.IsOpen (st.raw : Set Point) z ∧
                event3Thresh n < WeightedBernoulliChernoff.score
                  (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m)) bits := by
              by_contra hno
              apply hg1
              intro q hq hqt
              by_cases hqr : q < r
              · exact hprior r st bits hgr q hqr hqt
              · have heq : q = r := by omega
                subst q
                dsimp only
                intro _ _ _ m hm z hz ho
                have hrun_r : run (sc₀ n) (decode (transition (sc₀ n) r st bits)) r = st := by
                  rw [run_decode_transition_eq_of_le (sc₀ n) r st bits le_rfl,
                    reachable_replay (sc₀ n) r st hreach]
                rw [hrun_r] at ho ⊢
                have hsc_eq : WeightedBernoulliChernoff.score
                    (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m))
                    (fun u => decode (transition (sc₀ n) r st bits) r u.val) =
                  WeightedBernoulliChernoff.score
                    (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m)) bits := by
                  unfold WeightedBernoulliChernoff.score
                  refine Finset.sum_congr rfl fun u _ => ?_
                  by_cases huC : u.val ∈ candidates (sc₀ n) r st
                  · have hbit : decode (transition (sc₀ n) r st bits) r u.val = bits u := by
                      unfold decode transition advance
                      dsimp only
                      have hnot : u.val ∉ st.raw := ((mem_candidates_iff _ _ _ _).mp huC).2.2.1
                      by_cases hbu : bits u = true
                      · have hd_mem : u.val ∈ drawn (sc₀ n) r st (liftBits (sc₀ n).grid bits) :=
                          Finset.mem_filter.mpr ⟨huC, by rw [liftBits_at]; exact hbu⟩
                        simp [hd_mem, hnot, hbu]
                      · have hd_not : u.val ∉ drawn (sc₀ n) r st (liftBits (sc₀ n).grid bits) := by
                          simp [drawn, liftBits_at, hbu]
                        have hbf : bits u = false := Bool.eq_false_iff.mpr hbu
                        simp [hd_not, hnot, hbf]
                    dsimp only; rw [hbit]
                  · have hw0 : event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m) u = 0 := by
                      unfold event3Weight; simp [huC]
                    simp [hw0]
                rw [hsc_eq]
                exact le_of_not_gt fun hgt => hno ⟨m, hm, z, hz, ho, hgt⟩
            obtain ⟨m, hm, z, hz, ho, hgt⟩ := hex
            have hsingle : (1 : ℝ) ≤ ∑ z' ∈ G,
                if OpenFlipWitness.IsOpen (st.raw : Set Point) z' ∧
                    event3Thresh n < WeightedBernoulliChernoff.score
                      (event3Weight (sc₀ n) r st z' ((sc₀ n).rectangle m)) bits
                then (1 : ℝ) else 0 := by
              have h1 : (if OpenFlipWitness.IsOpen (st.raw : Set Point) z ∧
                  event3Thresh n < WeightedBernoulliChernoff.score
                    (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m)) bits
                  then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨ho, hgt⟩
              exact h1.symm.le.trans (Finset.single_le_sum (f := fun z' => if OpenFlipWitness.IsOpen (st.raw : Set Point) z' ∧ event3Thresh n < WeightedBernoulliChernoff.score (event3Weight (sc₀ n) r st z' ((sc₀ n).rectangle m)) bits then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hz)
            rcases hm with rfl | rfl
            · exact le_add_of_le_of_nonneg hsingle (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
            · exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hsingle
        have hper_mz : ∀ m, (m = i ∨ m = j) → ∀ z ∈ G,
            (if OpenFlipWitness.IsOpen (st.raw : Set Point) z then
              ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                (if event3Thresh n < WeightedBernoulliChernoff.score
                    (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m)) bits
                 then (1 : ℝ) else 0)
            else 0) ≤ (n : ℝ) ^ (-30 : ℝ) := by
          intro m hm z hzG
          have hmR : m < R₀ n := by rcases hm with rfl | rfl <;> omega
          have hrm : r ≤ m := by rcases hm with rfl | rfl <;> omega
          by_cases ho : OpenFlipWitness.IsOpen (st.raw : Set Point) z
          · rw [ite_eq_left ho]
            have hwm : ∀ u : (sc₀ n).grid,
                event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m) u ≤ (n : ℝ) ^ (eta0 / 400) :=
              event3Weight_le_of_futureGood hn1 (hshort r) hlong hfg hm (activeVertices_subset_grid n r hzG)
            have hmean_raw := event3_mean_le (sc₀ n) r st z ((sc₀ n).rectangle m) (hinc r) (hshort r) hlong
            have hod := hoff_fut r hrR st hreach hP0 i j m hm hrm hmR hfg z hzG ho
            have hmean : (∑ u : (sc₀ n).grid, roundProbs (sc₀ n) r st u *
                event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m) u) ≤
                (sc₀ n).increment r * (offDiagFutureConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400)) :=
              hmean_raw.trans (mul_le_mul_of_nonneg_left hod (hinc r))
            set μ₀ := (n : ℝ) ^ (-eta0 / 5) * (offDiagFutureConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400))
            have hμ₀_pos : 0 < μ₀ :=
              mul_pos (Real.rpow_pos_of_pos hn_pos _)
                (mul_pos (mul_pos offDiagFutureConst_pos (by linarith)) hpow_pos)
            have hth_pos : 0 < event3Thresh n :=
              mul_pos (mul_pos (by norm_num) (by linarith)) hpow_pos
            have hinc_le : (sc₀ n).increment r ≤ (n : ℝ) ^ (-eta0 / 5) :=
              certifiedSchedule_increment_le cutoff0 eta0 n r hn1
            have hratio_le : Real.exp 1 * μ₀ / event3Thresh n ≤ Real.exp (-1) := by
              have heq : Real.exp 1 * μ₀ / event3Thresh n =
                  (Real.exp 1 * offDiagFutureConst / 30) * (n : ℝ) ^ (-eta0 / 5) := by
                dsimp only [μ₀]; unfold event3Thresh
                have h1l : (1 + Real.log (n : ℝ)) ≠ 0 := by linarith
                field_simp [h1l, hpow_pos.ne']
              rw [heq]
              exact hsmall
            have hμ_lt : μ₀ < event3Thresh n := by
              have h1 := (div_le_iff₀ hth_pos).mp hratio_le
              have hexp_ge1 : (1 : ℝ) ≤ Real.exp 1 := by simpa using Real.add_one_le_exp (1 : ℝ)
              have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
              nlinarith
            have hlt_le : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                  (if event3Thresh n < WeightedBernoulliChernoff.score
                      (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m)) bits
                   then (1 : ℝ) else 0)) ≤
                ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                  (if event3Thresh n ≤ WeightedBernoulliChernoff.score
                      (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m)) bits
                   then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun bits _ => mul_le_mul_of_nonneg_left
                (by split_ifs with h1 h2
                    · exact le_rfl
                    · exact absurd h1.le h2
                    · exact zero_le_one
                    · exact le_rfl)
                (roundLaw_nonneg (sc₀ n) r st bits (hinc r) (hshort r) hlong)
            have hch := event3_tail_le (sc₀ n) r st z ((sc₀ n).rectangle m)
              ((n : ℝ) ^ (eta0 / 400)) μ₀ (event3Thresh n) (hinc r) (hshort r) hlong
              hwm hpow_pos hμ₀_pos hμ_lt.le
              (hmean.trans (mul_le_mul_of_nonneg_right hinc_le
                (mul_nonneg (mul_nonneg offDiagFutureConst_pos.le (by linarith)) hpow_pos.le)))
            refine (hlt_le.trans hch).trans ?_
            have hexp_ratio : event3Thresh n / (n : ℝ) ^ (eta0 / 400) = 30 * (1 + Real.log (n : ℝ)) := by
              unfold event3Thresh; field_simp [hpow_pos.ne']
            rw [hexp_ratio]
            have hbase_nn : 0 ≤ Real.exp 1 * μ₀ / event3Thresh n :=
              div_nonneg (mul_nonneg (Real.exp_nonneg _) hμ₀_pos.le) hth_pos.le
            have hpow_le : (Real.exp 1 * μ₀ / event3Thresh n) ^ (30 * (1 + Real.log (n : ℝ))) ≤
                (Real.exp (-1)) ^ (30 * (1 + Real.log (n : ℝ))) :=
              Real.rpow_le_rpow hbase_nn hratio_le (by linarith)
            refine hpow_le.trans ?_
            rw [← Real.exp_mul]
            have h1 : -(1 : ℝ) * (30 * (1 + Real.log (n : ℝ))) ≤ (-30 : ℝ) * Real.log (n : ℝ) := by linarith
            calc
              Real.exp (-(1 : ℝ) * (30 * (1 + Real.log (n : ℝ))))
                ≤ Real.exp ((-30 : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr h1
              _ = (n : ℝ) ^ (-30 : ℝ) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
          · rw [ite_eq_right ho]
            exact Real.rpow_nonneg hn_pos.le _
        have hG_card : (G.card : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hsub : G ⊆ RawNibbleTarget.grid n := fun z hz => activeVertices_subset_grid n r hz
          have hc : G.card ≤ (RawNibbleTarget.grid n).card := Finset.card_le_card hsub
          have hg : (RawNibbleTarget.grid n).card = n ^ 2 := by simp [RawNibbleTarget.grid, sq]
          exact_mod_cast (hc.trans_eq hg)
        have hswap : ∀ m, (m = i ∨ m = j) →
            (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
              (∑ z ∈ G, if OpenFlipWitness.IsOpen (st.raw : Set Point) z ∧
                  event3Thresh n < WeightedBernoulliChernoff.score
                    (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m)) bits
                then (1 : ℝ) else 0)) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) := by
          intro m hm
          calc
            _ = ∑ z ∈ G, if OpenFlipWitness.IsOpen (st.raw : Set Point) z then
                  ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                    (if event3Thresh n < WeightedBernoulliChernoff.score
                        (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m)) bits
                     then (1 : ℝ) else 0)
                else 0 := by
                trans ∑ bits : (sc₀ n).grid → Bool, ∑ z ∈ G, roundLaw (sc₀ n) r st bits *
                    (if OpenFlipWitness.IsOpen (st.raw : Set Point) z ∧
                        event3Thresh n < WeightedBernoulliChernoff.score
                          (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle m)) bits
                      then (1 : ℝ) else 0)
                · exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun z _ => ?_
                  by_cases ho : OpenFlipWitness.IsOpen (st.raw : Set Point) z
                  · rw [ite_eq_left ho]
                    refine Finset.sum_congr rfl fun bits _ => by simp only [ho, true_and]
                  · rw [ite_eq_right ho]
                    exact Finset.sum_eq_zero fun bits _ => by simp only [ho, false_and, ite_false, mul_zero]
            _ ≤ ∑ _z ∈ G, (n : ℝ) ^ (-30 : ℝ) := Finset.sum_le_sum fun z hz => hper_mz m hm z hz
            _ = (G.card : ℝ) * (n : ℝ) ^ (-30 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) :=
                mul_le_mul_of_nonneg_right hG_card (Real.rpow_nonneg hn_pos.le _)
        calc
          _ ≤ ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                ((∑ z ∈ G, if OpenFlipWitness.IsOpen (st.raw : Set Point) z ∧
                    event3Thresh n < WeightedBernoulliChernoff.score
                      (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle i)) bits
                  then (1 : ℝ) else 0) +
                 (∑ z ∈ G, if OpenFlipWitness.IsOpen (st.raw : Set Point) z ∧
                    event3Thresh n < WeightedBernoulliChernoff.score
                      (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle j)) bits
                  then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum fun bits _ => mul_le_mul_of_nonneg_left (hbad_sub bits)
                (roundLaw_nonneg (sc₀ n) r st bits (hinc r) (hshort r) hlong)
          _ = (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                (∑ z ∈ G, if OpenFlipWitness.IsOpen (st.raw : Set Point) z ∧
                    event3Thresh n < WeightedBernoulliChernoff.score
                      (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle i)) bits
                  then (1 : ℝ) else 0)) +
              (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
                (∑ z ∈ G, if OpenFlipWitness.IsOpen (st.raw : Set Point) z ∧
                    event3Thresh n < WeightedBernoulliChernoff.score
                      (event3Weight (sc₀ n) r st z ((sc₀ n).rectangle j)) bits
                  then (1 : ℝ) else 0)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
          _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) + (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) :=
              add_le_add (hswap i (Or.inl rfl)) (hswap j (Or.inr rfl))
          _ = 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) := by ring
      · have hzero : ∀ bits : (sc₀ n).grid → Bool,
            good3 (r + 1) (transition (sc₀ n) r st bits) := by
           intro bits q hq hqt
           by_cases hqr : q < r
           · exact hprior r st bits hgr q hqr hqt
           · have heq : q = r := by omega
             subst q
             dsimp only
             intro hgp_q hP_q hfg_q
             rw [run_decode_transition_eq_of_le (sc₀ n) r st bits le_rfl,
               reachable_replay (sc₀ n) r st hreach] at hgp_q hP_q hfg_q
             exact (hpre ⟨hgp_q, hP_q, hfg_q⟩).elim
        have hsum0 : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
            (if good3 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) = 0 :=
          Finset.sum_eq_zero fun bits _ => by rw [ite_eq_left (hzero bits), mul_zero]
        rw [hsum0]
        exact mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Real.rpow_nonneg hn_pos.le _)
    · rw [ite_eq_right hrt]
      have hzero : ∀ bits : (sc₀ n).grid → Bool,
          good3 (r + 1) (transition (sc₀ n) r st bits) := by
        intro bits q hq hqt
        have hqr : q < r := by omega
        exact hprior r st bits hgr q hqr hqt
      have hsum0 : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) r st bits *
          (if good3 (r + 1) (transition (sc₀ n) r st bits) then (0 : ℝ) else 1)) = 0 :=
        Finset.sum_eq_zero fun bits _ => by rw [ite_eq_left (hzero bits), mul_zero]
      rw [hsum0]
  have htel : ∀ q : ℕ,
      expectationFrom (sc₀ n) (fun out => if good3 q out then (0 : ℝ) else 1) q 0 initial ≤
        ∑ r ∈ Finset.range q, if r < t + 1 then 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) else 0 := by
    intro q
    induction q with
    | zero =>
      simp only [expectationFrom, Finset.range_zero, Finset.sum_empty, ite_eq_left hgood0, le_rfl]
    | succ q ih =>
      rw [expectationFrom_split_steps (sc₀ n) _ q 1 0 initial, Finset.sum_range_succ]
      simp only [zero_add]
      change expectationFrom (sc₀ n)
        (fun s => ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) q s bits *
          (if good3 (q + 1) (transition (sc₀ n) q s bits) then (0 : ℝ) else 1)) q 0 initial ≤ _
      have hdecomp : expectationFrom (sc₀ n)
          (fun s => ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) q s bits *
            (if good3 (q + 1) (transition (sc₀ n) q s bits) then (0 : ℝ) else 1)) q 0 initial ≤
          expectationFrom (sc₀ n) (fun s => (if good3 q s then (0 : ℝ) else 1) +
            (if q < t + 1 then 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) else 0)) q 0 initial := by
        refine NibbleReachableExpectation.expectationFrom_le_of_reachable (sc₀ n) _ _ q 0 initial
          (fun r _ _ => hinc r) (fun r _ _ v => hshort r v) (fun _ => zero_le_one) fun s hreach => ?_
        have hlong := reachable_longSurvival_nonneg (sc₀ n) q 0 initial s hreach (fun _ => zero_le_one)
        by_cases hgs : good3 q s
        · rw [ite_eq_left hgs, zero_add]
          exact hstep q s hreach hgs
        · rw [ite_eq_right hgs]
          have hle1 : (∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) q s bits *
              (if good3 (q + 1) (transition (sc₀ n) q s bits) then (0 : ℝ) else 1)) ≤ 1 := by
            calc
              _ ≤ ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) q s bits * 1 :=
                Finset.sum_le_sum fun bits _ => mul_le_mul_of_nonneg_left
                  (by split_ifs <;> norm_num) (roundLaw_nonneg (sc₀ n) q s bits (hinc q) (hshort q) hlong)
              _ = ∑ bits : (sc₀ n).grid → Bool, roundLaw (sc₀ n) q s bits := by
                simp only [mul_one]
              _ = 1 := roundLaw_sum (sc₀ n) q s
          have hnn : 0 ≤ if q < t + 1 then 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) else 0 := by
            split_ifs
            · exact mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Real.rpow_nonneg hn_pos.le _)
            · exact le_rfl
          linarith
      refine hdecomp.trans ?_
      rw [SubPoissonMomentClosures.expectationFrom_add]
      have hc (c : ℝ) : expectationFrom (sc₀ n) (fun _ => c) q 0 initial = c := by
        simpa only [mul_one, expectationFrom_one] using
          SubPoissonMomentClosures.expectationFrom_const_mul (sc₀ n) c (fun _ => 1) q 0 initial
      rw [hc]
      exact add_le_add ih le_rfl
  have hpoint : ∀ out : State,
      (if qlongEx3 n t i j out then (1 : ℝ) else 0) ≤
        if good3 (t + 1) out then (0 : ℝ) else 1 := by
    intro out
    by_cases h : qlongEx3 n t i j out
    · rw [ite_eq_left h]
      have hnot : ¬ good3 (t + 1) out := by
        intro hg
        obtain ⟨r, hrt, hgp, hP0, hfg, m, hm, z, hz, ho, hgt⟩ := h
        have hle := hg r (Nat.lt_succ_of_le hrt) (Nat.lt_succ_of_le hrt) hgp hP0 hfg m hm z hz ho
        linarith
      rw [ite_eq_right hnot]
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  have hle_exp := expectationFrom_le_of_le (sc₀ n) _ _ (t + 1) 0 initial
    (fun r _ _ => hinc r) (fun r _ _ v => hshort r v) (fun _ => zero_le_one) hpoint
  refine (hle_exp.trans (htel (t + 1))).trans ?_
  have hsum_eq : (∑ r ∈ Finset.range (t + 1),
      if r < t + 1 then 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) else 0) =
      ((t + 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ)) := by
    rw [Finset.sum_congr rfl fun r hr => ite_eq_left (Finset.mem_range.mp hr),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_eq]
  have hle_R : ((t + 1 : ℕ) : ℝ) ≤ (R₀ n : ℝ) := by exact_mod_cast (show t + 1 ≤ R₀ n by omega)
  calc
    ((t + 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ))
      ≤ (R₀ n : ℝ) * (2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ)) :=
        mul_le_mul_of_nonneg_right hle_R
          (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Real.rpow_nonneg hn_pos.le _))
    _ = 2 * (R₀ n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ (-30 : ℝ) := by ring

end Event3FutureRectangleException

section QlongJumpAndVariationBounds

/-- Good round state predicate for `Comp.qlong` bit-exposure martingale at horizon `t + 1`. -/
def qlongRoundGood (n t : ℕ) (v : Point) (i j h₂ r : ℕ) (st : State) : Prop :=
  r ≤ t ∧
  Reachable (sc₀ n) r 0 initial st ∧
  GoodPrefix (sc₀ n) (P n) r st ∧
  ((r = 0 ∧ st = initial) ∨ P n r st) ∧
  qlongFutureGood n r i j st ∧
  (longPairObservable n (t + 1) v i j h₂ r st ≤ 34 * (1 + Real.log (n : ℝ))) ∧
  (∀ q < r, longPairObservable n (t + 1) v i j h₂ q
    (run (sc₀ n) (decode st) q) ≤ 34 * (1 + Real.log (n : ℝ)))

/-- Round score function for `longPairObservable n (t + 1) v i j h₂`. -/
noncomputable def qlongScore (n t : ℕ) (v : Point) (i j h₂ r : ℕ) (st : State)
    (bits : (sc₀ n).grid → Bool) : ℝ :=
  longPairObservable n (t + 1) v i j h₂ (r + 1) (transition (sc₀ n) r st bits)

/-- Active indicator for `Comp.qlong` bit-exposure steps. -/
noncomputable def qlongActive (n t : ℕ) (v : Point) (i j h₂ : ℕ) {k : ℕ}
    (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k)
    (step : ℕ) (st : ExposureState (sc₀ n)) : Bool :=
  decide (qlongRoundGood n t v i j h₂ (step / k) st.state ∧
    ((coordinate order hk step).val ∈ candidates (sc₀ n) (step / k) st.state →
    ∀ m, (m = i ∨ m = j) →
      (∑ u ∈ revealed order step,
        if st.bits u = true then
          event3Weight (sc₀ n) (step / k) st.state (coordinate order hk step).val ((sc₀ n).rectangle m) u
        else 0) ≤ event3Thresh n))

/-- Explicit positive jump amplitude constant for `Comp.qlong`. -/
noncomputable def CM_qlong : ℝ :=
  2 * (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) *
    (1 + ((shortDirections cutoff0).card : ℝ) + 1 + 30 + offDiagFutureConst) + 1

theorem CM_qlong_pos : 0 < CM_qlong := by
  unfold CM_qlong
  have h1 : 0 ≤ 2 * (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) :=
    mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have h2 : 0 ≤ 1 + ((shortDirections cutoff0).card : ℝ) + 1 + 30 + offDiagFutureConst := by
    linarith [Nat.cast_nonneg (α := ℝ) (shortDirections cutoff0).card, offDiagFutureConst_pos]
  linarith [mul_nonneg h1 h2]

/-- Explicit positive per-round conditional quadratic variation constant for `Comp.qlong`. -/
noncomputable def qlongVarPerRoundConst : ℝ :=
  2 * (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2 / certifiedHarmonicLower ^ 2) * 34 *
    (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
      30 * wMaxConst + activeCodegConst) + 1

theorem qlongVarPerRoundConst_pos : 0 < qlongVarPerRoundConst := by
  unfold qlongVarPerRoundConst
  have h1 : 0 ≤ 2 * (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2 / certifiedHarmonicLower ^ 2) * 34 :=
    mul_nonneg (mul_nonneg zero_le_two (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
      (by norm_num)
  have h2 : 0 ≤ 1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
      30 * wMaxConst + activeCodegConst := by
    have ha : 0 ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst :=
      mul_nonneg (Nat.cast_nonneg _) wMaxConst_pos.le
    linarith [ha, activeDegConst_nonneg, wMaxConst_pos, activeCodegConst_nonneg]
  linarith [mul_nonneg h1 h2]

/-- Explicit positive total conditional quadratic variation constant for `Comp.qlong`. -/
noncomputable def CV_qlong : ℝ :=
  CM_qlong * qlongVarPerRoundConst * B0 + 1

theorem CV_qlong_pos : 0 < CV_qlong := by
  unfold CV_qlong
  have h1 : 0 ≤ CM_qlong * qlongVarPerRoundConst * B0 :=
    mul_nonneg (mul_nonneg CM_qlong_pos.le qlongVarPerRoundConst_pos.le) B0_nonneg
  linarith

attribute [local irreducible] CM_qlong qlongVarPerRoundConst CV_qlong

/-- Shared conditional expectation upper bound on the indicator `vertexAffected n r st x z w`
over unrevealed bits `u ∉ rev`. -/
private theorem expected_vertexAffected_le {n r : ℕ} {st : State}
    (p : (sc₀ n).grid → ℝ) (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∀ u, p u ≤ 1)
    (rev : Finset (sc₀ n).grid) (bits : (sc₀ n).grid → Bool)
    (z : (sc₀ n).grid) (w : Point) :
    BernoulliDoobExposure.expectation p rev bits
      (fun x => if vertexAffected n r st x z w then (1 : ℝ) else 0) ≤
      (if w = z.val then (1 : ℝ) else 0) +
      (if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then (1 : ℝ) else 0) +
      (if w ≠ z.val ∧ ∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then (1 : ℝ) else 0) +
      (if w ≠ z.val then
        ∑ u ∈ rev, if bits u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
       else 0) +
      (if w ≠ z.val then
        ∑ u : (sc₀ n).grid, if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
       else 0) := by
  have hpt : ∀ x : (sc₀ n).grid → Bool, PrefixBernoulli.kernel p rev bits x ≠ 0 →
      (if vertexAffected n r st x z w then (1 : ℝ) else 0) ≤
        (if w = z.val then (1 : ℝ) else 0) +
        (if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then (1 : ℝ) else 0) +
        (if w ≠ z.val ∧ ∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then (1 : ℝ) else 0) +
        (if w ≠ z.val then
          ∑ u ∈ rev, if bits u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
         else 0) +
        (if w ≠ z.val then
          ∑ u : (sc₀ n).grid, if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (if x u = true then (1 : ℝ) else 0) else 0
         else 0) := by
    intro x hkx
    have hagree : ∀ u ∈ rev, x u = bits u := by
      intro u hu
      by_contra hne
      apply hkx
      unfold PrefixBernoulli.kernel
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      simp [PrefixBernoulli.coordinate, hu, hne]
    have hnn1 : 0 ≤ (if w = z.val then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hnn2 : 0 ≤ (if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hnn3 : 0 ≤ (if w ≠ z.val ∧ ∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hnn4 : 0 ≤ (if w ≠ z.val then
        ∑ u ∈ rev, if bits u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0 else 0) := by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · exact le_rfl
    have hnn5 : 0 ≤ (if w ≠ z.val then
        ∑ u : (sc₀ n).grid, if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st ∧
            u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (if x u = true then (1 : ℝ) else 0) else 0 else 0) := by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · exact le_rfl
    by_cases hva : vertexAffected n r st x z w
    · rw [ite_eq_left hva]
      by_cases hwz : w = z.val
      · rw [ite_eq_left hwz]; linarith
      · rcases hva with h1 | h2 | h3 | ⟨u, hxu, huC, huw, huz, hdet⟩
        · exact absurd h1 hwz
        · rw [ite_eq_left (show w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 from ⟨hwz, h2⟩)]; linarith
        · rw [ite_eq_left (show w ≠ z.val ∧ ∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 from ⟨hwz, h3⟩)]; linarith
        · by_cases hurev : u ∈ rev
          · have hbu : bits u = true := by rw [← hagree u hurev]; exact hxu
            have h4 : (1 : ℝ) ≤ if w ≠ z.val then
                ∑ u' ∈ rev, if bits u' = true ∧ u'.val ∈ candidates (sc₀ n) r st ∧
                    u'.val ≠ w ∧ u' ≠ z ∧ det w z.val u'.val = 0 then (1 : ℝ) else 0 else 0 := by
              rw [ite_eq_left hwz]
              have h1 : (if bits u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0) = 1 :=
                ite_eq_left ⟨hbu, huC, huw, huz, hdet⟩
              exact h1.symm.le.trans (Finset.single_le_sum (f := fun u' => if bits u' = true ∧ u'.val ∈ candidates (sc₀ n) r st ∧ u'.val ≠ w ∧ u' ≠ z ∧ det w z.val u'.val = 0 then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hurev)
            linarith
          · have h5 : (1 : ℝ) ≤ if w ≠ z.val then
                ∑ u' : (sc₀ n).grid, if u' ∉ rev ∧ u'.val ∈ candidates (sc₀ n) r st ∧
                    u'.val ≠ w ∧ u' ≠ z ∧ det w z.val u'.val = 0 then (if x u' = true then (1 : ℝ) else 0) else 0 else 0 := by
              rw [ite_eq_left hwz]
              have h1 : (if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (if x u = true then (1 : ℝ) else 0) else 0) = 1 := by
                rw [ite_eq_left ⟨hurev, huC, huw, huz, hdet⟩, ite_eq_left hxu]
              exact h1.symm.le.trans (Finset.single_le_sum (f := fun u' => if u' ∉ rev ∧ u'.val ∈ candidates (sc₀ n) r st ∧ u'.val ≠ w ∧ u' ≠ z ∧ det w z.val u'.val = 0 then (if x u' = true then (1 : ℝ) else 0) else 0) (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u))
            linarith
    · rw [ite_eq_right hva]; linarith
  have hker1 : (∑ x : (sc₀ n).grid → Bool, PrefixBernoulli.kernel p rev bits x) = 1 :=
    PrefixBernoulli.kernel_sum p rev bits
  have hbit_exp : ∀ u : (sc₀ n).grid, u ∉ rev →
      (∑ x : (sc₀ n).grid → Bool,
        PrefixBernoulli.kernel p rev bits x * (if x u = true then (1 : ℝ) else 0)) = p u := by
    intro u hurev
    have h := BernoulliDoobExposure.expectation_split p rev bits hurev
      (fun x => if x u = true then (1 : ℝ) else 0)
    unfold BernoulliDoobExposure.onBit BernoulliDoobExposure.expectation at h
    dsimp only at h
    have ht_eq : (∑ x : (sc₀ n).grid → Bool,
        PrefixBernoulli.kernel p (insert u rev) (Function.update bits u true) x *
          (if x u = true then (1 : ℝ) else 0)) = 1 := by
      calc
        _ = ∑ x : (sc₀ n).grid → Bool,
              PrefixBernoulli.kernel p (insert u rev) (Function.update bits u true) x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hxu : x u = true
            · simp only [hxu, ite_true, mul_one]
            · have hk0 : PrefixBernoulli.kernel p (insert u rev) (Function.update bits u true) x = 0 := by
                unfold PrefixBernoulli.kernel
                refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
                simp [PrefixBernoulli.coordinate, hxu]
              simp only [hk0, zero_mul]
        _ = 1 := PrefixBernoulli.kernel_sum p (insert u rev) (Function.update bits u true)
    have hf_eq : (∑ x : (sc₀ n).grid → Bool,
        PrefixBernoulli.kernel p (insert u rev) (Function.update bits u false) x *
          (if x u = true then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxu : x u = true
      · have hk0 : PrefixBernoulli.kernel p (insert u rev) (Function.update bits u false) x = 0 := by
          unfold PrefixBernoulli.kernel
          refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
          simp [PrefixBernoulli.coordinate, hxu]
        simp only [hk0, zero_mul]
      · simp [hxu]
    rw [ht_eq, hf_eq] at h
    linarith
  unfold BernoulliDoobExposure.expectation
  set c14 : ℝ := (if w = z.val then (1 : ℝ) else 0) +
    (if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then (1 : ℝ) else 0) +
    (if w ≠ z.val ∧ ∃ u ∈ st.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then (1 : ℝ) else 0) +
    (if w ≠ z.val then
      ∑ u ∈ rev, if bits u = true ∧ u.val ∈ candidates (sc₀ n) r st ∧
          u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
     else 0)
  calc
    _ ≤ ∑ x : (sc₀ n).grid → Bool, PrefixBernoulli.kernel p rev bits x *
          (c14 + if w ≠ z.val then
            ∑ u : (sc₀ n).grid, if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (if x u = true then (1 : ℝ) else 0) else 0
           else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hkx : PrefixBernoulli.kernel p rev bits x = 0
        · simp only [hkx, zero_mul, le_rfl]
        · exact mul_le_mul_of_nonneg_left (hpt x hkx) (PrefixBernoulli.kernel_nonneg p rev bits x hp0 hp1)
    _ = (∑ x : (sc₀ n).grid → Bool, PrefixBernoulli.kernel p rev bits x * c14) +
        (∑ x : (sc₀ n).grid → Bool, PrefixBernoulli.kernel p rev bits x *
          (if w ≠ z.val then
            ∑ u : (sc₀ n).grid, if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (if x u = true then (1 : ℝ) else 0) else 0
           else 0)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
    _ = c14 + (if w ≠ z.val then
          ∑ u : (sc₀ n).grid, if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
         else 0) := by
        congr 1
        · rw [← Finset.sum_mul, hker1, one_mul]
        · by_cases hwz : w ≠ z.val
          · rw [ite_eq_left hwz]
            trans ∑ x : (sc₀ n).grid → Bool, ∑ u : (sc₀ n).grid,
                if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then
                  PrefixBernoulli.kernel p rev bits x * (if x u = true then (1 : ℝ) else 0)
                else 0
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [ite_eq_left hwz, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp only [mul_zero]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              · rw [ite_eq_left hu]
                trans ∑ x : (sc₀ n).grid → Bool,
                    PrefixBernoulli.kernel p rev bits x * (if x u = true then (1 : ℝ) else 0)
                · exact Finset.sum_congr rfl fun _ _ => ite_eq_left hu
                · exact hbit_exp u hu.1
              · rw [ite_eq_right hu]
                exact Finset.sum_eq_zero fun _ _ => ite_eq_right hu
          · rw [ite_eq_right hwz]
            exact Finset.sum_eq_zero fun _ _ => by simp only [ite_eq_right hwz, mul_zero]

private theorem eq_of_mem_shortDirections_detFromLine_gen {K₁ K₂ : ℕ} {d d' w z : Point}
    (hd : d ∈ shortDirections K₁) (hd' : d' ∈ shortDirections K₂)
    (hwz : z ≠ w) (h1 : detFromLine w d z = 0) (h2 : detFromLine w d' z = 0) :
    d = d' := by
  obtain ⟨_, hprim, hor⟩ := mem_shortDirections_iff.mp hd
  obtain ⟨_, hprim', hor'⟩ := mem_shortDirections_iff.mp hd'
  have h1' : d.1 * (z.2 - w.2) = d.2 * (z.1 - w.1) := by unfold detFromLine at h1; linarith
  have h2' : d'.1 * (z.2 - w.2) = d'.2 * (z.1 - w.1) := by unfold detFromLine at h2; linarith
  have hcross : d.1 * d'.2 = d.2 * d'.1 := by
    have ha : (z.1 - w.1) * (d.1 * d'.2 - d.2 * d'.1) = 0 := by
      linear_combination d'.1 * h1' - d.1 * h2'
    have hb : (z.2 - w.2) * (d.1 * d'.2 - d.2 * d'.1) = 0 := by
      linear_combination d'.2 * h1' - d.2 * h2'
    rcases mul_eq_zero.mp ha with hzx | hc
    · rcases mul_eq_zero.mp hb with hzy | hc
      · exfalso; apply hwz; ext <;> omega
      · linarith
    · linarith
  have hcop1 : Int.gcd d.1 d.2 = 1 := hprim
  have hcop2 : Int.gcd d'.1 d'.2 = 1 := hprim'
  have hnat_eq : d.1.natAbs = d'.1.natAbs ∧ d.2.natAbs = d'.2.natAbs := by
    have hmul : d.1.natAbs * d'.2.natAbs = d.2.natAbs * d'.1.natAbs := by
      have := congrArg Int.natAbs hcross
      simpa [Int.natAbs_mul] using this
    have hc1 : Nat.Coprime d.1.natAbs d.2.natAbs := hcop1
    have hc2 : Nat.Coprime d'.1.natAbs d'.2.natAbs := hcop2
    have h1d : d.1.natAbs ∣ d'.1.natAbs := hc1.dvd_of_dvd_mul_left ⟨d'.2.natAbs, by linarith⟩
    have h2d : d'.1.natAbs ∣ d.1.natAbs := hc2.dvd_of_dvd_mul_left ⟨d.2.natAbs, by linarith⟩
    have hx : d.1.natAbs = d'.1.natAbs := Nat.dvd_antisymm h1d h2d
    have h3d : d.2.natAbs ∣ d'.2.natAbs := hc1.symm.dvd_of_dvd_mul_left ⟨d'.1.natAbs, by linarith⟩
    have h4d : d'.2.natAbs ∣ d.2.natAbs := hc2.symm.dvd_of_dvd_mul_left ⟨d.1.natAbs, by linarith⟩
    exact ⟨hx, Nat.dvd_antisymm h3d h4d⟩
  rcases hor with hx1 | rfl <;> rcases hor' with hx1' | rfl
  · have h1eq : d.1 = d'.1 := by omega
    have h2eq : d.2 = d'.2 := mul_left_cancel₀ (by omega : d.1 ≠ 0) (by rw [← h1eq] at hcross; linarith)
    exact Prod.ext h1eq h2eq
  · exfalso; simp at hnat_eq; omega
  · exfalso; simp at hnat_eq; omega
  · rfl

private theorem longPairObservable_flip_le_futureLineWeight_open {n t r h₂ : ℕ} (hn1 : 1 ≤ n) (hcut : cutoff0 ≤ n)
    (hrt : r + 1 ≤ t) (hth : t ≤ h₂) (v : Point) (hvG : v ∈ RawNibbleTarget.grid n)
    (i j : ℕ) (st : State) (hlong_p : ∀ u, 0 < st.longSurvival u)
    (hR : ∀ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle i ∪ (sc₀ n).grid ∩ (sc₀ n).rectangle j,
      OpenFlipWitness.IsOpen (st.raw : Set Point) w → 1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st w)
    (hG2_i : ∀ pq ∈ NibbleConcreteG2Closure.g2Checks n, aStar0 n < stepSize pq.1 pq.2 →
      futureLineWeight n r st i (NibbleConcreteG2Closure.g2Line n pq) ≤ (n : ℝ) ^ (-(eta0 / 8)))
    (hG2_j : ∀ pq ∈ NibbleConcreteG2Closure.g2Checks n, aStar0 n < stepSize pq.1 pq.2 →
      futureLineWeight n r st j (NibbleConcreteG2Closure.g2Line n pq) ≤ (n : ℝ) ^ (-(eta0 / 8)))
    (y : (sc₀ n).grid → Bool) (z : (sc₀ n).grid) :
    |longPairObservable n t v i j h₂ (r + 1) (transition (sc₀ n) r st (Function.update y z true)) -
      longPairObservable n t v i j h₂ (r + 1) (transition (sc₀ n) r st (Function.update y z false))| ≤
      if z.val ∈ candidates (sc₀ n) r st then
        (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) * (n : ℝ) ^ (-(eta0 / 8)) *
          ((∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle i,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) +
           (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle j,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0))
      else 0 := by
  let plan := certifiedPlan cutoff0 eta0 n
  let s0 := transition (sc₀ n) r st (Function.update y z false)
  have hflip := longPairObservable_flip_le hcut hrt hth v i j st hlong_p y z
  by_cases hzC : z.val ∈ candidates (sc₀ n) r st
  · rw [ite_eq_left hzC] at hflip ⊢
    refine hflip.trans ?_
    have hsc : schedule plan = sc₀ n := NibbleMedLineGamma.schedule_certifiedPlan_eq n
    have hside : plan.side = n := certifiedPlan_side_eq n
    have hsc_side : (sc₀ n).side = n := sc₀_side_eq n
    have hgrid : plan.grid = RawNibbleTarget.grid n := certifiedPlan_grid_eq n
    have hsc_grid : (sc₀ n).grid = RawNibbleTarget.grid n := sc₀_grid_eq n
    have hrect_eq : ∀ m, plan.rectangle m = (sc₀ n).rectangle m := fun m =>
      certifiedPlan_rectangle_eq n m
    have hcomp_pos : ∀ w, 0 < compensator (sc₀ n) r st w := fun w => by
      unfold compensator
      rw [← hsc, schedule_shortSurvival_eq]
      exact mul_pos (shortWeight_pos plan r w) (hlong_p w)
    have hinv_step : ∀ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle i ∪ (sc₀ n).grid ∩ (sc₀ n).rectangle j,
        OpenFlipWitness.IsOpen (st.raw : Set Point) w →
        1 / compensator (sc₀ n) (r + 1) s0 w ≤ compStepRatio⁻¹ / compensator (sc₀ n) r st w := by
      intro w hw ho
      have hge := compensator_step_ge_ratio hcut st (Function.update y z false) w
        (hlong_p w).le (hR w hw ho)
      have hc0_pos : 0 < compStepRatio * compensator (sc₀ n) r st w :=
        mul_pos compStepRatio_pos (hcomp_pos w)
      have h1 : 1 / compensator (sc₀ n) (r + 1) s0 w ≤
          1 / (compStepRatio * compensator (sc₀ n) r st w) :=
        one_div_le_one_div_of_le hc0_pos hge
      have hid : ∀ (a b : ℝ), 1 / (a * b) = a⁻¹ / b := fun a b => by
        rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_inv, mul_comm]
      exact h1.trans_eq (hid _ _)
    have hside_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hpair_step : ∀ d ∈ (shortDirections n).filter (fun d => aStar0 n < directionSize d),
        ∀ p ∈ roundLinePairs plan v d i j,
          OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
            OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 →
          certifiedVertexCap ^ 2 / ((plan.side : ℝ) ^ 2 *
              compensator (sc₀ n) (r + 1) s0 p.1 * compensator (sc₀ n) (r + 1) s0 p.2) ≤
            (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) *
              ((1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
               (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))) := by
      intro d _ p hp ho
      have hp1_mem : p.1 ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle i := by
        have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        unfold lineVertices at h1
        rw [Finset.mem_filter] at h1
        have h1' := Finset.mem_inter.mp h1.1
        exact Finset.mem_inter.mpr ⟨hsc_grid.symm ▸ hgrid ▸ h1'.1, hrect_eq i ▸ h1'.2⟩
      have hp2_mem : p.2 ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle j := by
        have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        unfold lineVertices at h2
        rw [Finset.mem_filter] at h2
        have h2' := Finset.mem_inter.mp h2.1
        exact Finset.mem_inter.mpr ⟨hsc_grid.symm ▸ hgrid ▸ h2'.1, hrect_eq j ▸ h2'.2⟩
      have hi1 := hinv_step p.1 (Finset.mem_union_left _ hp1_mem) ho.1
      have hi2 := hinv_step p.2 (Finset.mem_union_right _ hp2_mem) ho.2
      have h1_nn : 0 ≤ 1 / compensator (sc₀ n) (r + 1) s0 p.1 :=
        div_nonneg zero_le_one ((mul_pos compStepRatio_pos (hcomp_pos p.1)).trans_le
          (compensator_step_ge_ratio hcut st _ p.1 (hlong_p p.1).le
            (hR p.1 (Finset.mem_union_left _ hp1_mem) ho.1))).le
      have h2_nn : 0 ≤ 1 / compensator (sc₀ n) (r + 1) s0 p.2 :=
        div_nonneg zero_le_one ((mul_pos compStepRatio_pos (hcomp_pos p.2)).trans_le
          (compensator_step_ge_ratio hcut st _ p.2 (hlong_p p.2).le
            (hR p.2 (Finset.mem_union_right _ hp2_mem) ho.2))).le
      have hprod := mul_le_mul hi1 hi2 h2_nn (div_nonneg (inv_nonneg.mpr compStepRatio_pos.le) (hcomp_pos p.1).le)
      have hid1 : ∀ (C s a b : ℝ), C ^ 2 / (s ^ 2 * a * b) = (C ^ 2 / s ^ 2) * ((1 / a) * (1 / b)) :=
        fun _ _ _ _ => by ring
      have hid2 : ∀ (C K s a b : ℝ),
          (C ^ 2 / s ^ 2) * ((K / a) * (K / b)) = (C ^ 2 * K ^ 2) * ((1 / (s * a)) * (1 / (s * b))) :=
        fun _ _ _ _ _ => by ring
      rw [hside, hsc_side, hid1]
      exact (mul_le_mul_of_nonneg_left hprod (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
        (hid2 _ _ _ _ _)
    let Dlong := (shortDirections n).filter (fun d => aStar0 n < directionSize d)
    have hsplit :
        (∑ d ∈ Dlong, ∑ p ∈ roundLinePairs plan v d i j,
          if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
              OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 then
            (certifiedVertexCap ^ 2 / ((plan.side : ℝ) ^ 2 *
              compensator (sc₀ n) (r + 1) s0 p.1 * compensator (sc₀ n) (r + 1) s0 p.2)) *
            ((if vertexAffected n r st y z p.1 then (1 : ℝ) else 0) +
             (if vertexAffected n r st y z p.2 then (1 : ℝ) else 0))
          else 0) ≤
        (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) *
          ((∑ d ∈ Dlong, ∑ p ∈ roundLinePairs plan v d i j,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                  OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                  vertexAffected n r st y z p.1 then
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                  (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
              else 0) +
           (∑ d ∈ Dlong, ∑ p ∈ roundLinePairs plan v d i j,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                  OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                  vertexAffected n r st y z p.2 then
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                  (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
              else 0)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d hd => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      by_cases ho : OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
          OpenFlipWitness.IsOpen (st.raw : Set Point) p.2
      · rw [ite_eq_left ho]
        have hstep := hpair_step d hd p hp ho
        have hind_nn : 0 ≤ (if vertexAffected n r st y z p.1 then (1 : ℝ) else 0) +
            (if vertexAffected n r st y z p.2 then (1 : ℝ) else 0) :=
          add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
        refine (mul_le_mul_of_nonneg_right hstep hind_nn).trans_eq ?_
        by_cases ha1 : vertexAffected n r st y z p.1 <;>
          by_cases ha2 : vertexAffected n r st y z p.2 <;>
          simp only [ho, ha1, ha2, and_true, and_false, ite_true, ite_false,
            mul_one, mul_zero, add_zero, zero_add, mul_add]
      · rw [ite_eq_right ho, ite_eq_right (fun h => ho ⟨h.1, h.2.1⟩),
          ite_eq_right (fun h => ho ⟨h.1, h.2.1⟩), mul_zero, add_zero]
    have hhalf_bound : ∀ (m₁ m₂ : ℕ)
        (hG2_m₂ : ∀ pq ∈ NibbleConcreteG2Closure.g2Checks n, aStar0 n < stepSize pq.1 pq.2 →
          futureLineWeight n r st m₂ (NibbleConcreteG2Closure.g2Line n pq) ≤ (n : ℝ) ^ (-(eta0 / 8))),
        (∑ d ∈ Dlong, ∑ p ∈ roundLinePairs plan v d m₁ m₂,
            if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                vertexAffected n r st y z p.1 then
              (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
            else 0) ≤
          (n : ℝ) ^ (-(eta0 / 8)) *
            (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m₁,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) := by
      intro m₁ m₂ hG2_m₂
      have hdir_le : ∀ d ∈ Dlong,
          (∑ p ∈ roundLinePairs plan v d m₁ m₂,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                  OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                  vertexAffected n r st y z p.1 then
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                  (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
              else 0) ≤
            (n : ℝ) ^ (-(eta0 / 8)) *
              (∑ w ∈ ((sc₀ n).grid ∩ (sc₀ n).rectangle m₁).filter
                  (fun w => w ≠ v ∧ detFromLine v d w = 0),
                if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) := by
        intro d hd
        obtain ⟨hd_s, hd_gt⟩ := Finset.mem_filter.mp hd
        obtain ⟨_, hd_prim, hd_pos, hd_ne⟩ := shortDirection_data hd_s
        let S₁ := ((sc₀ n).grid ∩ (sc₀ n).rectangle m₁).filter (fun w => w ≠ v ∧ detFromLine v d w = 0)
        let S₂ := ((sc₀ n).grid ∩ (sc₀ n).rectangle m₂).filter (fun w => w ≠ v ∧ detFromLine v d w = 0)
        have hsub_prod : roundLinePairs plan v d m₁ m₂ ⊆ S₁ ×ˢ S₂ := by
          intro p hp
          obtain ⟨hp_prod, hp1v, hp2v, _⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
          obtain ⟨hp1R, hp1d⟩ := Finset.mem_filter.mp hp1
          obtain ⟨hp2R, hp2d⟩ := Finset.mem_filter.mp hp2
          have hp1' : p.1 ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m₁ := by
            have := Finset.mem_inter.mp hp1R
            exact Finset.mem_inter.mpr ⟨hsc_grid.symm ▸ hgrid ▸ this.1, hrect_eq m₁ ▸ this.2⟩
          have hp2' : p.2 ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m₂ := by
            have := Finset.mem_inter.mp hp2R
            exact Finset.mem_inter.mpr ⟨hsc_grid.symm ▸ hgrid ▸ this.1, hrect_eq m₂ ▸ this.2⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1', hp1v, hp1d⟩,
            Finset.mem_filter.mpr ⟨hp2', hp2v, hp2d⟩⟩
        have hle_prod : (∑ p ∈ roundLinePairs plan v d m₁ m₂,
              if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                  OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                  vertexAffected n r st y z p.1 then
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                  (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
              else 0) ≤
            ∑ w ∈ S₁,
              (if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) *
              (∑ u ∈ S₂, if OpenFlipWitness.IsOpen (st.raw : Set Point) u then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st u) else 0) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_prod fun p _ _ => by
            split_ifs
            · exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hcomp_pos p.1).le))
                (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hcomp_pos p.2).le))
            · exact le_rfl).trans_eq ?_
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hw : OpenFlipWitness.IsOpen (st.raw : Set Point) w <;>
            by_cases hu : OpenFlipWitness.IsOpen (st.raw : Set Point) u <;>
            by_cases ha : vertexAffected n r st y z w <;>
            simp only [hw, hu, ha, and_true, and_false, ite_true, ite_false,
              mul_zero, zero_mul]
        refine hle_prod.trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w hw => ?_
        have hterm_nn : 0 ≤ (if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧
            vertexAffected n r st y z w then
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) := by
          split_ifs
          · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hcomp_pos w).le)
          · exact le_rfl
        have hw_mem := Finset.mem_filter.mp hw
        have hwG : w ∈ RawNibbleTarget.grid n := hsc_grid ▸ (Finset.mem_inter.mp hw_mem.1).1
        have hwv : w ≠ v := hw_mem.2.1
        have hwd : detFromLine v d w = 0 := hw_mem.2.2
        have hstep_eq : stepSize v w = directionSize d := by
          obtain ⟨d', hd'_mem, hd'_nd, hd'_det⟩ := canonical_dir_of_pair v w hwv
          have hd_eq : d' = d :=
            eq_of_mem_shortDirections_detFromLine_gen hd'_mem hd_s hwv hd'_det hwd
          rw [← directionSize_normalizedDirection_eq_stepSize, ← hd'_nd, hd_eq]
        have hS2_sub : S₂ ⊆ NibbleConcreteG2Closure.g2Line n (v, w) ∩ (sc₀ n).rectangle m₂ := by
          intro u hu
          have hu_mem := Finset.mem_filter.mp hu
          have huGR := Finset.mem_inter.mp hu_mem.1
          have hdet_u : det v w u = 0 :=
            (det_eq_zero_iff_detFromLine_eq_zero hd_ne hwv hwd u).mpr hu_mem.2.2
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨hsc_grid ▸ huGR.1, hdet_u⟩, huGR.2⟩
        have hS2_le : (∑ u ∈ S₂, if OpenFlipWitness.IsOpen (st.raw : Set Point) u then
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st u) else 0) ≤
            (n : ℝ) ^ (-(eta0 / 8)) := by
          have h1 : (∑ u ∈ S₂, if OpenFlipWitness.IsOpen (st.raw : Set Point) u then
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st u) else 0) ≤
              futureLineWeight n r st m₂ (NibbleConcreteG2Closure.g2Line n (v, w)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS2_sub fun u _ _ => by
              split_ifs
              · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hcomp_pos u).le)
              · exact le_rfl
          have hpq : (v, w) ∈ NibbleConcreteG2Closure.g2Checks n :=
            Finset.mem_product.mpr ⟨hvG, hwG⟩
          exact h1.trans (hG2_m₂ (v, w) hpq (by rw [hstep_eq]; exact hd_gt))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hS2_le hterm_nn
      have hdisj_sum :
          (∑ d ∈ Dlong, ∑ w ∈ ((sc₀ n).grid ∩ (sc₀ n).rectangle m₁).filter
              (fun w => w ≠ v ∧ detFromLine v d w = 0),
            if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) ≤
          ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m₁,
            if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0 := by
        have hrew : ∀ d ∈ Dlong,
            (∑ w ∈ ((sc₀ n).grid ∩ (sc₀ n).rectangle m₁).filter
                (fun w => w ≠ v ∧ detFromLine v d w = 0),
              if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) =
            ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m₁,
              if w ≠ v ∧ detFromLine v d w = 0 then
                (if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0)
              else 0 := fun d _ => by rw [Finset.sum_filter]
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_le_sum fun w _ => ?_
        have hf_nn : 0 ≤ (if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧
            vertexAffected n r st y z w then
            1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) := by
          split_ifs
          · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hcomp_pos w).le)
          · exact le_rfl
        by_cases hex : ∃ d ∈ Dlong, w ≠ v ∧ detFromLine v d w = 0
        · obtain ⟨d0, hd0, hwv, hwd0⟩ := hex
          rw [Finset.sum_eq_single d0]
          · rw [ite_eq_left ⟨hwv, hwd0⟩]
          · intro d hd hdd0
            rw [ite_eq_right]
            rintro ⟨_, hwd⟩
            exact hdd0 (eq_of_mem_shortDirections_detFromLine_gen
              (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd0).1 hwv hwd hwd0)
          · intro hnot; exact absurd hd0 hnot
        · push_neg at hex
          have hzero : (∑ d ∈ Dlong, if w ≠ v ∧ detFromLine v d w = 0 then
              (if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) else 0) = 0 :=
            Finset.sum_eq_zero fun d hd => ite_eq_right fun h => hex d hd h.1 h.2
          rw [hzero]
          exact hf_nn
      calc
        _ ≤ ∑ d ∈ Dlong, (n : ℝ) ^ (-(eta0 / 8)) *
              (∑ w ∈ ((sc₀ n).grid ∩ (sc₀ n).rectangle m₁).filter
                  (fun w => w ≠ v ∧ detFromLine v d w = 0),
                if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) :=
          Finset.sum_le_sum hdir_le
        _ = (n : ℝ) ^ (-(eta0 / 8)) *
              (∑ d ∈ Dlong, ∑ w ∈ ((sc₀ n).grid ∩ (sc₀ n).rectangle m₁).filter
                  (fun w => w ≠ v ∧ detFromLine v d w = 0),
                if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) := by
          rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hdisj_sum (Real.rpow_nonneg hside_pos.le _)
    have hleft := hhalf_bound i j hG2_j
    have hright_eq :
        (∑ d ∈ Dlong, ∑ p ∈ roundLinePairs plan v d i j,
            if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                vertexAffected n r st y z p.2 then
              (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
            else 0) =
        (∑ d ∈ Dlong, ∑ p ∈ roundLinePairs plan v d j i,
            if OpenFlipWitness.IsOpen (st.raw : Set Point) p.1 ∧
                OpenFlipWitness.IsOpen (st.raw : Set Point) p.2 ∧
                vertexAffected n r st y z p.1 then
              (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.1)) *
                (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st p.2))
            else 0) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_prod, hp1v, hp2v, hpne⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hp2v, hp1v, hpne.symm⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro q hq
        obtain ⟨hq_prod, hq1v, hq2v, hqne⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
        exact ⟨(q.2, q.1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, hq2v, hq1v, hqne.symm⟩, rfl⟩
      · intro p _
        dsimp only
        by_cases h1 : OpenFlipWitness.IsOpen (st.raw : Set Point) p.1
        · by_cases h2 : OpenFlipWitness.IsOpen (st.raw : Set Point) p.2
          · by_cases ha : vertexAffected n r st y z p.2
            · rw [ite_eq_left ⟨h1, h2, ha⟩, ite_eq_left ⟨h2, h1, ha⟩, mul_comm]
            · simp only [h1, h2, ha, and_true, and_false, ite_true, ite_false]
          · simp only [h1, h2, and_true, and_false, false_and, ite_false]
        · simp only [h1, and_false, false_and, ite_false]
    have hright := hright_eq.le.trans (hhalf_bound j i hG2_i)
    have hcoeff_nn : 0 ≤ certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc
      _ ≤ (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) *
            ((n : ℝ) ^ (-(eta0 / 8)) *
              (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle i,
                if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0) +
             (n : ℝ) ^ (-(eta0 / 8)) *
              (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle j,
                if OpenFlipWitness.IsOpen (st.raw : Set Point) w ∧ vertexAffected n r st y z w then
                  1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st w) else 0)) :=
        hsplit.trans (mul_le_mul_of_nonneg_left (add_le_add hleft hright) hcoeff_nn)
      _ = _ := by rw [← mul_add, ← mul_assoc]
  · rw [ite_eq_right hzC] at hflip ⊢
    exact hflip

/-- **Active one-bit jump bound for `Comp.qlong`**: whenever `qlongActive ... (k * r + jstep) st = true`,
the one-bit Doob exposure gap is bounded by `M_qlong CM_qlong n`. -/
theorem qlong_active_gap_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ v ∈ RawNibbleTarget.grid n,
      ∀ i j h₂ : ℕ, t + 1 ≤ i → t + 1 ≤ j → t + 1 ≤ h₂ →
      i < R₀ n → j < R₀ n → h₂ < R₀ n →
      ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k),
      ∀ r (st : ExposureState (sc₀ n)) jstep, jstep < k →
        qlongActive n t v i j h₂ order hk (k * r + jstep) st = true →
        |BernoulliDoobExposure.gap (roundProbs (sc₀ n) r st.state)
          (revealed order (k * r + jstep)) st.bits (coordinate order hk (k * r + jstep))
          (qlongScore n t v i j h₂ r st.state)| ≤ M_qlong CM_qlong n := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active, offDiagPairMass_future_le] with
    n hn3 hcut hsetup hlong_pos hlongR hoff_fut
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have haStar_n : aStar0 n ≤ n := NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1
  have hcut_n : cutoff0 ≤ n := hcut.trans haStar_n
  have hgrid := sc₀_grid_eq n
  have hside := sc₀_side_eq n
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 400) :=
    Real.one_le_rpow hnR (by norm_num [eta0])
  intro t ht v hv i j h₂ hti htj hth₂ hiR hjR hh₂R k order hk r st jstep hjk hact
  have hdiv : (k * r + jstep) / k = r := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hjk, Nat.add_zero]
  unfold qlongActive at hact
  rw [hdiv, decide_eq_true_eq] at hact
  obtain ⟨hgood, hrev_e3⟩ := hact
  obtain ⟨hrt, hreach, hgp, hP0, hfg, _⟩ := hgood
  have hrR : r < R₀ n := lt_of_le_of_lt hrt ht
  have hlong_p : ∀ u, 0 < st.state.longSurvival u := hlong_pos r st.state hreach hgp
  set z := coordinate order hk (k * r + jstep)
  set rev := revealed order (k * r + jstep)
  set p := roundProbs (sc₀ n) r st.state
  have hp0 : ∀ u, 0 ≤ p u :=
    roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) (fun u => (hlong_p u).le)
  have hp1 : ∀ u, p u ≤ 1 := roundProbs_le_one (sc₀ n) r st.state
  have hfresh : z ∉ rev := coordinate_fresh order hk (k * r + jstep)
  rw [BernoulliDoobExposure.gap_eq_expected_difference p rev st.bits hfresh]
  have habs : |BernoulliDoobExposure.expectation p rev st.bits
        (fun x => qlongScore n t v i j h₂ r st.state (Function.update x z true) -
          qlongScore n t v i j h₂ r st.state (Function.update x z false))| ≤
      BernoulliDoobExposure.expectation p rev st.bits
        (fun x => |qlongScore n t v i j h₂ r st.state (Function.update x z true) -
          qlongScore n t v i j h₂ r st.state (Function.update x z false)|) := by
    unfold BernoulliDoobExposure.expectation
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [abs_mul, abs_of_nonneg (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)]
  refine habs.trans ?_
  have hM_nn : 0 ≤ M_qlong CM_qlong n := by
    unfold M_qlong
    exact mul_nonneg (mul_nonneg CM_qlong_pos.le (sq_nonneg _)) (Real.rpow_nonneg hn_pos.le _)
  have hR_half : ∀ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle i ∪ (sc₀ n).grid ∩ (sc₀ n).rectangle j,
      OpenFlipWitness.IsOpen (st.state.raw : Set Point) w → 1 / 2 ≤ longRatio (certifiedPlan cutoff0 eta0 n) r st.state w := by
    intro w hw ho
    have hw_act : w ∈ activeVertices n r := by
      rcases Finset.mem_union.mp hw with hwi | hwj
      · exact activeVertices_anti (by omega) (rectangle_subset_activeVertices n i (Finset.mem_inter.mp hwi).2)
      · exact activeVertices_anti (by omega) (rectangle_subset_activeVertices n j (Finset.mem_inter.mp hwj).2)
    exact hlongR r hrR st.state hreach hP0 w hw_act ho
  by_cases hzC : z.val ∈ candidates (sc₀ n) r st.state
  · have hzG : z.val ∈ RawNibbleTarget.grid n := hgrid ▸ z.2
    have hz_open : OpenFlipWitness.IsOpen (st.state.raw : Set Point) z.val :=
      ((mem_candidates_iff _ _ _ _).mp hzC).2.2
    have hz_act : z.val ∈ activeVertices n r :=
      rectangle_subset_activeVertices n r ((mem_candidates_iff _ _ _ _).mp hzC).2.1
    have hflip_x : ∀ x : (sc₀ n).grid → Bool,
        |qlongScore n t v i j h₂ r st.state (Function.update x z true) -
          qlongScore n t v i j h₂ r st.state (Function.update x z false)| ≤
        (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) * (n : ℝ) ^ (-(eta0 / 8)) *
          ((∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle i,
              if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ vertexAffected n r st.state x z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state w) else 0) +
           (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle j,
              if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ vertexAffected n r st.state x z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state w) else 0)) := by
      intro x
      have h := longPairObservable_flip_le_futureLineWeight_open (r := r) hn1 hcut_n (Nat.succ_le_succ hrt) hth₂ v hv i j st.state
        hlong_p hR_half (hfg.1 i (Or.inl rfl)) (hfg.1 j (Or.inr rfl)) x z
      rwa [ite_eq_left hzC] at h
    have hexp_m : ∀ m, (m = i ∨ m = j) →
        BernoulliDoobExposure.expectation p rev st.bits
          (fun x => ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ vertexAffected n r st.state x z w then
              1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state w) else 0) ≤
        (1 + ((shortDirections cutoff0).card : ℝ) + 1 + 30 + offDiagFutureConst) *
          (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
      intro m hm
      have hmR : m < R₀ n := by rcases hm with rfl | rfl <;> omega
      have hrm : r ≤ m := by rcases hm with rfl | rfl <;> omega
      let wt : Point → ℝ := fun w => 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state w)
      have hwt_nn : ∀ w, 0 ≤ wt w := fun w =>
        div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort r w) (hlong_p w).le))
      have hswap : BernoulliDoobExposure.expectation p rev st.bits
          (fun x => ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ vertexAffected n r st.state x z w then
              wt w else 0) =
          ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w then
              wt w * BernoulliDoobExposure.expectation p rev st.bits
                (fun x => if vertexAffected n r st.state x z w then (1 : ℝ) else 0)
            else 0 := by
        unfold BernoulliDoobExposure.expectation
        trans ∑ x : (sc₀ n).grid → Bool, ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            PrefixBernoulli.kernel p rev st.bits x *
              (if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ vertexAffected n r st.state x z w then
                wt w else 0)
        · exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases ho : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w
          · rw [ite_eq_left ho, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hva : vertexAffected n r st.state x z w <;>
              simp [ho, hva, mul_comm]
          · rw [ite_eq_right ho]
            exact Finset.sum_eq_zero fun x _ => by simp only [ho, false_and, ite_false, mul_zero]
      rw [hswap]
      have hstep5 : (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w then
              wt w * BernoulliDoobExposure.expectation p rev st.bits
                (fun x => if vertexAffected n r st.state x z w then (1 : ℝ) else 0)
            else 0) ≤
          (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w = z.val then wt w else 0) +
          (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
                ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then wt w else 0) +
          (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
                ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then wt w else 0) +
          (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val then
              wt w * ∑ u ∈ rev, if st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
            else 0) +
          (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val then
              wt w * ∑ u : (sc₀ n).grid, if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
            else 0) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases ho : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w
        · rw [ite_eq_left ho]
          have h1 := mul_le_mul_of_nonneg_left
            (expected_vertexAffected_le (r := r) (st := st.state) p hp0 hp1 rev st.bits z w) (hwt_nn w)
          refine h1.trans ?_
          simp only [mul_add]
          refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
          · by_cases hwz : w = z.val <;> simp [ho, hwz, hz_open]
          · by_cases h2 : w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 <;>
              simp [ho, h2]
          · by_cases h3 : w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 <;>
              simp [ho, h3]
          · by_cases hwz : w ≠ z.val <;> simp [ho, hwz]
          · by_cases hwz : w ≠ z.val <;> simp [ho, hwz]
        · rw [ite_eq_right ho]
          simp only [ho, false_and, ite_false, add_zero, le_rfl]
      -- Bound each of the 5 sums
      have hB1 : (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w = z.val then wt w else 0) ≤ 1 := by
        have hle_wt : wt z.val ≤ 1 := by
          rcases hP0 with ⟨rfl, hst0⟩ | hP
          · have hc : compensator (sc₀ n) 0 initial z.val = 1 := by
              change compensator (certifiedSchedule cutoff0 eta0 n) 0 initial z.val = 1
              rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n]
              exact schedule_compensator_initial _ _
            dsimp only [wt]; rw [hst0, hc, mul_one, hside]
            exact div_le_one_of_le₀ hnR hn_pos.le
          · have hZ := P_g2 hP z.val hz_act
            have hinc_le : (sc₀ n).increment r ≤ ((sc₀ n).side : ℝ) ^ (-eta0 / 5) := by
              rw [hside]; exact certifiedSchedule_increment_le cutoff0 eta0 n r hn1
            have hinv := NibbleReplayBridge.G4_inv_compensator_le (sc₀ n) r st.state z.val
              (by rw [hside]; exact hnR) eta0_pos alpha_le_one_sub_eta0 hinc_le
              (by simpa only [hside] using hZ)
            rw [hside] at hinv
            dsimp only [wt]; rw [hside]
            exact hinv.trans (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
        by_cases hzm : z.val ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m
        · rw [Finset.sum_eq_single z.val]
          · by_cases ho : OpenFlipWitness.IsOpen (st.state.raw : Set Point) z.val
            · rw [ite_eq_left ⟨ho, rfl⟩]; exact hle_wt
            · rw [ite_eq_right (fun h => ho h.1)]; exact zero_le_one
          · intro w _ hwz; split_ifs with h
            · exact (hwz h.2).elim
            · rfl
          · intro hnot; exact absurd hzm hnot
        · have hz0 : (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
              if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w = z.val then wt w else 0) = 0 :=
            Finset.sum_eq_zero fun w hw => by
              split_ifs with h
              · exact (hzm (h.2 ▸ hw)).elim
              · rfl
          rw [hz0]; exact zero_le_one
      have hB2 : (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
                ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then wt w else 0) ≤
          ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 400) := by
        have hpt2 : ∀ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            (if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
                ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then wt w else 0) ≤
              ∑ d' ∈ shortDirections cutoff0,
                if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
                    detFromLine z.val d' w = 0 then wt w else 0 := by
          intro w _
          by_cases h : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
              ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
          · rw [ite_eq_left h]
            obtain ⟨ho, hwz, d', hd', hdet⟩ := h
            have hdet' : detFromLine z.val d' w = 0 := by unfold detFromLine at hdet ⊢; linarith
            have h1 : (if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
                detFromLine z.val d' w = 0 then wt w else 0) = wt w := ite_eq_left ⟨ho, hwz, hdet'⟩
            exact h1.symm.le.trans (Finset.single_le_sum
              (f := fun d' => if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
                  detFromLine z.val d' w = 0 then wt w else 0)
              (fun _ _ => by split_ifs; exact hwt_nn w; exact le_rfl) hd')
          · rw [ite_eq_right h]
            exact Finset.sum_nonneg fun _ _ => by split_ifs; exact hwt_nn w; exact le_rfl
        refine (Finset.sum_le_sum hpt2).trans ?_
        rw [Finset.sum_comm]
        have hper_d : ∀ d' ∈ shortDirections cutoff0,
            (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
              if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
                  detFromLine z.val d' w = 0 then wt w else 0) ≤ (n : ℝ) ^ (eta0 / 400) := by
          intro d' hd'
          obtain ⟨hd'_le, hd'_prim, hd'_pos, _⟩ := shortDirection_data hd'
          have hd'_n : d' ∈ shortDirections n :=
            mem_shortDirections_iff.mpr ⟨hd'_le.trans hcut_n, hd'_prim, (mem_shortDirections_iff.mp hd').2.2⟩
          have hfut := futureLineWeight_dir_le_of_futureGood (hshort r) (fun u => (hlong_p u).le)
            hfg hm hzG hd'_n (hd'_le.trans hcut)
          have hinv1 : (1 / (directionSize d' : ℝ)) * (n : ℝ) ^ (eta0 / 400) ≤ (n : ℝ) ^ (eta0 / 400) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right
              (div_le_one_of_le₀ (by exact_mod_cast hd'_pos) (Nat.cast_nonneg _))
              (Real.rpow_nonneg hn_pos.le _)
          refine le_trans ?_ (hfut.trans hinv1)
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases ho : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w <;>
            by_cases h2 : w ≠ z.val ∧ detFromLine z.val d' w = 0 <;>
            simp [ho, h2, wt]
        exact (Finset.sum_le_sum hper_d).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have hB3 : (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
                ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then wt w else 0) ≤
          (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) :=
        hfg.2.2 m hm z.val hzG
      have hB4 : (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val then
              wt w * ∑ u ∈ rev, if st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
            else 0) ≤ event3Thresh n := by
        have hsw : (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
              if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val then
                wt w * ∑ u ∈ rev, if st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
              else 0) =
            ∑ u ∈ rev, if st.bits u = true then
              event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle m) u else 0 := by
          trans ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m, ∑ u ∈ rev,
              if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
                  st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then wt w else 0
          · refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hwo : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val
            · rw [ite_eq_left hwo, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 <;>
                simp [hwo.1, hwo.2, hu]
            · rw [ite_eq_right hwo]
              exact (Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hwo ⟨h.1, h.2.1⟩).symm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hbu : st.bits u = true
            · rw [ite_eq_left hbu]
              unfold event3Weight
              by_cases huC : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ z.val
              · rw [ite_eq_left huC]
                have huz : u ≠ z := fun h => huC.2 (congrArg Subtype.val h)
                unfold openInRectangle
                rw [Finset.sum_filter, Finset.sum_filter]
                refine Finset.sum_congr rfl fun w _ => ?_
                have hiff : (OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
                    st.bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0) ↔
                    (OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧
                      w ≠ z.val ∧ w ≠ u.val ∧ det z.val u.val w = 0) := by
                  constructor
                  · rintro ⟨ho, hwz, _, _, huw, _, hdet⟩
                    exact ⟨ho, hwz, huw.symm, by unfold det at hdet ⊢; linarith⟩
                  · rintro ⟨ho, hwz, hwu, hdet⟩
                    exact ⟨ho, hwz, hbu, huC.1, hwu.symm, huz, by unfold det at hdet ⊢; linarith⟩
                by_cases h1 : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧
                    w ≠ z.val ∧ w ≠ u.val ∧ det z.val u.val w = 0
                · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1.2, ite_eq_left h1.1]
                · rw [ite_eq_right (fun h => h1 (hiff.mp h))]
                  by_cases ho : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w
                  · simp [ho, show ¬(w ≠ z.val ∧ w ≠ u.val ∧ det z.val u.val w = 0) from fun h => h1 ⟨ho, h⟩]
                  · simp [ho]
              · rw [ite_eq_right huC]
                refine Finset.sum_eq_zero fun w _ => ite_eq_right fun h => huC ⟨h.2.2.2.1, fun heq => h.2.2.2.2.2.1 (Subtype.ext heq)⟩
            · rw [ite_eq_right hbu]
              exact Finset.sum_eq_zero fun w _ => ite_eq_right fun h => hbu h.2.2.1
        rw [hsw]
        exact hrev_e3 hzC m hm
      have hB5 : (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val then
              wt w * ∑ u : (sc₀ n).grid, if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
            else 0) ≤ offDiagFutureConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
        have hsw : (∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m,
              if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val then
                wt w * ∑ u : (sc₀ n).grid, if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
              else 0) ≤
            ∑ u : (sc₀ n).grid, p u * event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle m) u := by
          trans ∑ u : (sc₀ n).grid,
              if u ∉ rev then p u * event3Weight (sc₀ n) r st.state z.val ((sc₀ n).rectangle m) u else 0
          · apply le_of_eq
            trans ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle m, ∑ u : (sc₀ n).grid,
                if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
                    u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u * wt w else 0
            · refine Finset.sum_congr rfl fun w _ => ?_
              by_cases hwo : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val
              · rw [ite_eq_left hwo, Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => ?_
                by_cases hu : u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
                · simp [hwo.1, hwo.2, hu, mul_comm]
                · simp [hwo.1, hwo.2, hu]
              · rw [ite_eq_right hwo]
                exact (Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hwo ⟨h.1, h.2.1⟩).symm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hurev : u ∉ rev
              · rw [ite_eq_left hurev]
                unfold event3Weight
                by_cases huC : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ z.val
                · rw [ite_eq_left huC, Finset.mul_sum]
                  have huz : u ≠ z := fun h => huC.2 (congrArg Subtype.val h)
                  unfold openInRectangle
                  rw [Finset.sum_filter, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun w _ => ?_
                  have hiff : (OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ w ≠ z.val ∧
                      u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                      u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0) ↔
                      (OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧
                        w ≠ z.val ∧ w ≠ u.val ∧ det z.val u.val w = 0) := by
                    constructor
                    · rintro ⟨ho, hwz, _, _, huw, _, hdet⟩
                      exact ⟨ho, hwz, huw.symm, by unfold det at hdet ⊢; linarith⟩
                    · rintro ⟨ho, hwz, hwu, hdet⟩
                      exact ⟨ho, hwz, hurev, huC.1, hwu.symm, huz, by unfold det at hdet ⊢; linarith⟩
                  by_cases h1 : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧
                      w ≠ z.val ∧ w ≠ u.val ∧ det z.val u.val w = 0
                  · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1.2, ite_eq_left h1.1]
                  · rw [ite_eq_right (fun h => h1 (hiff.mp h))]
                    by_cases ho : OpenFlipWitness.IsOpen (st.state.raw : Set Point) w
                    · simp [ho, show ¬(w ≠ z.val ∧ w ≠ u.val ∧ det z.val u.val w = 0) from fun h => h1 ⟨ho, h⟩]
                    · simp [ho]
                · rw [ite_eq_right huC, mul_zero]
                  refine Finset.sum_eq_zero fun w _ => ite_eq_right fun h => huC ⟨h.2.2.2.1, fun heq => h.2.2.2.2.2.1 (Subtype.ext heq)⟩
              · rw [ite_eq_right hurev]
                exact Finset.sum_eq_zero fun w _ => ite_eq_right fun h => hurev h.2.2.1
          · refine Finset.sum_le_sum fun u _ => ?_
            split_ifs
            · exact mul_nonneg (hp0 u) (event3Weight_nonneg (sc₀ n) r st.state z.val _ (hshort r) (fun u' => (hlong_p u').le) u)
            · exact le_rfl
        have hmean := (event3_mean_le (sc₀ n) r st.state z.val ((sc₀ n).rectangle m) (hinc r) (hshort r) (fun u => (hlong_p u).le)).trans
          (mul_le_mul_of_nonneg_left (hoff_fut r hrR st.state hreach hP0 i j m hm hrm hmR hfg z.val hz_act hz_open) (hinc r))
        have hinc_le1 : (sc₀ n).increment r ≤ 1 :=
          (certifiedSchedule_increment_le cutoff0 eta0 n r hn1).trans
            (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
        have hnn_rhs : 0 ≤ offDiagFutureConst * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) :=
          mul_nonneg (mul_nonneg offDiagFutureConst_pos.le (by linarith)) (Real.rpow_nonneg hn_pos.le _)
        exact (hsw.trans hmean).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hinc_le1 hnn_rhs)
      have hB1' : (1 : ℝ) ≤ 1 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
        nlinarith [h1log, hpow_ge1]
      have hB2' : ((shortDirections cutoff0).card : ℝ) * (n : ℝ) ^ (eta0 / 400) ≤
          ((shortDirections cutoff0).card : ℝ) * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := by
        have h1 : ((shortDirections cutoff0).card : ℝ) ≤ ((shortDirections cutoff0).card : ℝ) * (1 + Real.log (n : ℝ)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left h1log (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)
      have hB4' : event3Thresh n = 30 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) := rfl
      refine hstep5.trans ?_
      linarith [hB1, hB1', hB2, hB2', hB3, hB4, hB4', hB5]
    have hcoeff_nn : 0 ≤ (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) * (n : ℝ) ^ (-(eta0 / 8)) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg hn_pos.le _)
    have hexp_le : BernoulliDoobExposure.expectation p rev st.bits
          (fun x => |qlongScore n t v i j h₂ r st.state (Function.update x z true) -
            qlongScore n t v i j h₂ r st.state (Function.update x z false)|) ≤
        ((certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) * (n : ℝ) ^ (-(eta0 / 8))) *
          (BernoulliDoobExposure.expectation p rev st.bits
            (fun x => ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle i,
              if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ vertexAffected n r st.state x z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state w) else 0) +
           BernoulliDoobExposure.expectation p rev st.bits
            (fun x => ∑ w ∈ (sc₀ n).grid ∩ (sc₀ n).rectangle j,
              if OpenFlipWitness.IsOpen (st.state.raw : Set Point) w ∧ vertexAffected n r st.state x z w then
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) r st.state w) else 0)) := by
      unfold BernoulliDoobExposure.expectation
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hflip_x x) (PrefixBernoulli.kernel_nonneg p rev st.bits x hp0 hp1)
      refine h1.trans_eq ?_
      ring
    refine hexp_le.trans ?_
    have hsum_ij := add_le_add (hexp_m i (Or.inl rfl)) (hexp_m j (Or.inr rfl))
    have hmul := mul_le_mul_of_nonneg_left hsum_ij hcoeff_nn
    refine hmul.trans ?_
    have hrpow_combine : (n : ℝ) ^ (-(eta0 / 8)) * (n : ℝ) ^ (eta0 / 400) =
        (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h1log_sq : 1 + Real.log (n : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 2 := by nlinarith [h1log]
    have hA_le_CM : 2 * (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) *
        (1 + ((shortDirections cutoff0).card : ℝ) + 1 + 30 + offDiagFutureConst) ≤ CM_qlong := by
      unfold CM_qlong; linarith
    have hA_nn : 0 ≤ 2 * (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) *
        (1 + ((shortDirections cutoff0).card : ℝ) + 1 + 30 + offDiagFutureConst) :=
      mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        (by linarith [Nat.cast_nonneg (α := ℝ) (shortDirections cutoff0).card, offDiagFutureConst_pos])
    calc
      (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) * (n : ℝ) ^ (-(eta0 / 8)) *
          ((1 + ((shortDirections cutoff0).card : ℝ) + 1 + 30 + offDiagFutureConst) *
            (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400) +
           (1 + ((shortDirections cutoff0).card : ℝ) + 1 + 30 + offDiagFutureConst) *
            (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (eta0 / 400))
        = (2 * (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) *
            (1 + ((shortDirections cutoff0).card : ℝ) + 1 + 30 + offDiagFutureConst)) *
          (1 + Real.log (n : ℝ)) * ((n : ℝ) ^ (-(eta0 / 8)) * (n : ℝ) ^ (eta0 / 400)) := by ring
      _ = (2 * (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) *
            (1 + ((shortDirections cutoff0).card : ℝ) + 1 + 30 + offDiagFutureConst)) *
          (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) := by rw [hrpow_combine]
      _ ≤ CM_qlong * (1 + Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-((49 : ℝ) / 400 * eta0)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hA_le_CM h1log_sq (by linarith) CM_qlong_pos.le)
            (Real.rpow_nonneg hn_pos.le _)
      _ = M_qlong CM_qlong n := rfl
  · have hzero : ∀ x : (sc₀ n).grid → Bool,
        |qlongScore n t v i j h₂ r st.state (Function.update x z true) -
          qlongScore n t v i j h₂ r st.state (Function.update x z false)| = 0 := by
      intro x
      have h := longPairObservable_flip_le (t := t + 1) (r := r) hcut_n (Nat.succ_le_succ hrt) hth₂ v i j st.state hlong_p x z
      rw [ite_eq_right hzC] at h
      exact le_antisymm h (abs_nonneg _)
    have hexp0 : BernoulliDoobExposure.expectation p rev st.bits
        (fun x => |qlongScore n t v i j h₂ r st.state (Function.update x z true) -
          qlongScore n t v i j h₂ r st.state (Function.update x z false)|) = 0 := by
      unfold BernoulliDoobExposure.expectation
      exact Finset.sum_eq_zero fun x _ => by simp only [hzero x, mul_zero]
    rw [hexp0]; exact hM_nn

/-- **Single-round conditional quadratic variation increment bound for `Comp.qlong`**:
along an active round of `roundExposurePath` with no Event-2 breach on `activeVertices n r`,
the variation increment is bounded by `M_qlong CM_qlong n * (qlongVarPerRoundConst * (1 + log n)^2 * inc r)`. -/
theorem qlong_round_variation_increment_le :
    ∀ᶠ n : ℕ in atTop, ∀ t < R₀ n, ∀ v ∈ RawNibbleTarget.grid n,
      ∀ i j h₂ : ℕ, t + 1 ≤ i → t + 1 ≤ j → t + 1 ≤ h₂ →
      i < R₀ n → j < R₀ n → h₂ < R₀ n →
      ∀ (k : ℕ) (order : Fin k ≃ (sc₀ n).grid) (hk : 0 < k),
      ∀ r (st : ExposureState (sc₀ n)) (x : (sc₀ n).grid → Bool),
        qlongRoundGood n t v i j h₂ r st.state →
        (∀ jstep < k, qlongActive n t v i j h₂ order hk (k * r + jstep)
          (roundExposurePath (sc₀ n) order hk (qlongActive n t v i j h₂ order hk)
            (qlongScore n t v i j h₂) r st x jstep) = true) →
        (∀ w ∈ activeVertices n r, OpenFlipWitness.IsOpen (st.state.raw : Set Point) w →
          WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st.state w) x ≤
            event2Thresh n r) →
        (roundExposurePath (sc₀ n) order hk (qlongActive n t v i j h₂ order hk)
            (qlongScore n t v i j h₂) r st x k).variation - st.variation ≤
          M_qlong CM_qlong n * (qlongVarPerRoundConst * (1 + Real.log (n : ℝ)) ^ 2 *
            (certifiedPlan cutoff0 eta0 n).increment r) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, qlong_active_gap_le,
    candidateActiveWeight_le_of_active, offDiagPairMass_le_of_active,
    sampling_le_of_P_or_zero, longSurvival_pos_of_goodPrefix,
    longRatio_ge_half_of_active, event2Weight_le_wMax] with
    n hn3 hcut hsetup hgap_M hdeg hoff hsamp hlong_pos hlongR hwmax
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hcut_n : cutoff0 ≤ n := hcut.trans (NibbleConcreteG1G2G3G4Defs.aStar0_le_side hn1)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hgrid := sc₀_grid_eq n
  have hside := sc₀_side_eq n
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  intro t ht v hv i j h₂ hti htj hth₂ hiR hjR hh₂R k order hk r st x hgood hact_all hex2_ok
  obtain ⟨hrt, hreach, hgp, hP0, _, hobs_le, _⟩ := hgood
  have hrR : r < R₀ n := lt_of_le_of_lt hrt ht
  have hlong_p : ∀ u, 0 < st.state.longSurvival u := hlong_pos r st.state hreach hgp
  have hinc_nn : 0 ≤ (certifiedPlan cutoff0 eta0 n).increment r := certified_increment_nonneg n r
  have hinc_eq : (sc₀ n).increment r = (certifiedPlan cutoff0 eta0 n).increment r :=
    (NibbleMedLineGamma.certifiedPlan_increment_eq n r).symm
  have hinc_le1 : (certifiedPlan cutoff0 eta0 n).increment r ≤ 1 := by
    rw [← hinc_eq]
    exact (certifiedSchedule_increment_le cutoff0 eta0 n r hn1).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0]))
  set plan := certifiedPlan cutoff0 eta0 n
  set p := roundProbs (sc₀ n) r st.state
  set act := qlongActive n t v i j h₂ order hk
  set sc_fn := qlongScore n t v i j h₂
  set path := roundExposurePath (sc₀ n) order hk act sc_fn r st x
  have hpath_state : ∀ m < k, (path m).state = st.state := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hmod : (k * r + m) % k = m := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [path, roundExposurePath, bitAdvance, hmod, show m + 1 ≠ k by omega, ite_false]
      exact ih (by omega)
  have hpath_bits : ∀ m < k, ∀ u ∈ revealed order (k * r + m), (path m).bits u = x u := by
    intro m hm u hu
    have hagree : ∀ q ≤ k, ∀ u', (order.symm u').val < q → (path q).bits u' = x u' := by
      intro q
      induction q with
      | zero => intro _ _ h; omega
      | succ q ih =>
        intro hqk u' hu'
        have hqk' : q < k := by omega
        have hmod : (k * r + q) % k = q := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqk']
        by_cases heq : u' = order ⟨q, hqk'⟩
        · subst heq
          change (bitAdvance (sc₀ n) order hk act sc_fn (k * r + q) (path q) x).bits _ = _
          simp [bitAdvance, coordinate, hmod]
        · have hlt : (order.symm u').val < q := by
            have hne : (order.symm u').val ≠ q := fun h => heq (by
              have : order.symm u' = ⟨q, hqk'⟩ := Fin.ext h
              rw [← this, Equiv.apply_symm_apply])
            omega
          change (bitAdvance (sc₀ n) order hk act sc_fn (k * r + q) (path q) x).bits u' = x u'
          simp only [bitAdvance, coordinate, hmod, Function.update_of_ne heq]
          exact ih hqk'.le u' hlt
    have hmod : (k * r + m) % k = m := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
    have hlt : (order.symm u).val < m := by
      have := (Finset.mem_filter.mp hu).2
      rwa [hmod] at this
    exact hagree m hm.le u hlt
  have hvar_eq : ∀ m ≤ k, (path m).variation - st.variation =
      ∑ jstep ∈ Finset.range m,
        p (coordinate order hk (k * r + jstep)) * (1 - p (coordinate order hk (k * r + jstep))) *
          (BernoulliDoobExposure.gap p (revealed order (k * r + jstep)) (path jstep).bits
            (coordinate order hk (k * r + jstep)) (sc_fn r st.state)) ^ 2 := by
    intro m
    induction m with
    | zero => intro _; simp [path, roundExposurePath]
    | succ m ih =>
      intro hmk
      have hmk' : m < k := by omega
      have hdiv : (k * r + m) / k = r := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hmk', Nat.add_zero]
      have hst_m := hpath_state m hmk'
      have ha_m := hact_all m hmk'
      have hstep_v : (path (m + 1)).variation = (path m).variation +
          p (coordinate order hk (k * r + m)) * (1 - p (coordinate order hk (k * r + m))) *
            (BernoulliDoobExposure.gap p (revealed order (k * r + m)) (path m).bits
              (coordinate order hk (k * r + m)) (sc_fn r st.state)) ^ 2 := by
        change (bitAdvance (sc₀ n) order hk act sc_fn (k * r + m) (path m) x).variation = _
        simp only [bitAdvance, hdiv, hst_m, ha_m, ite_true]; rfl
      rw [hstep_v, Finset.sum_range_succ, ← ih hmk'.le]; ring
  rw [hvar_eq k le_rfl]
  have hp0 : ∀ u, 0 ≤ p u :=
    roundProbs_nonneg (sc₀ n) r st.state (hinc r) (hshort r) (fun u => (hlong_p u).le)
  have hp1 : ∀ u, p u ≤ 1 := roundProbs_le_one (sc₀ n) r st.state
  have hM_nn : 0 ≤ M_qlong CM_qlong n := by
    unfold M_qlong
    exact mul_nonneg (mul_nonneg CM_qlong_pos.le (sq_nonneg _)) (Real.rpow_nonneg hn_pos.le _)
  have hstep_M : (∑ jstep ∈ Finset.range k,
        p (coordinate order hk (k * r + jstep)) * (1 - p (coordinate order hk (k * r + jstep))) *
          (BernoulliDoobExposure.gap p (revealed order (k * r + jstep)) (path jstep).bits
            (coordinate order hk (k * r + jstep)) (sc_fn r st.state)) ^ 2) ≤
      M_qlong CM_qlong n * ∑ jstep ∈ Finset.range k,
        p (coordinate order hk (k * r + jstep)) *
          |BernoulliDoobExposure.gap p (revealed order (k * r + jstep)) (path jstep).bits
            (coordinate order hk (k * r + jstep)) (sc_fn r st.state)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun jstep hj => ?_
    have hjk : jstep < k := Finset.mem_range.mp hj
    set z := coordinate order hk (k * r + jstep)
    set g := BernoulliDoobExposure.gap p (revealed order (k * r + jstep)) (path jstep).bits z (sc_fn r st.state)
    have hgM : |g| ≤ M_qlong CM_qlong n := by
      have h := hgap_M t ht v hv i j h₂ hti htj hth₂ hiR hjR hh₂R k order hk r (path jstep) jstep hjk (hact_all jstep hjk)
      rwa [hpath_state jstep hjk] at h
    have h1mp : 1 - p z ≤ 1 := by linarith [hp0 z]
    have hsq : g ^ 2 ≤ M_qlong CM_qlong n * |g| := by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right hgM (abs_nonneg g)
    calc
      p z * (1 - p z) * g ^ 2 ≤ p z * 1 * (M_qlong CM_qlong n * |g|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1mp (hp0 z)) hsq (sq_nonneg g) (mul_nonneg (hp0 z) zero_le_one)
      _ = M_qlong CM_qlong n * (p z * |g|) := by ring
  refine hstep_M.trans (mul_le_mul_of_nonneg_left ?_ hM_nn)
  -- Per-vertex influence sum over all z : (sc₀ n).grid
  let Dlong := (shortDirections n).filter (fun d => aStar0 n < directionSize d)
  have hcomp_pos : ∀ w, 0 < compensator (sc₀ n) r st.state w := fun w => by
    unfold compensator
    change 0 < (certifiedSchedule cutoff0 eta0 n).shortSurvival r w * st.state.longSurvival w
    rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n, schedule_shortSurvival_eq]
    exact mul_pos (shortWeight_pos plan r w) (hlong_p w)
  have hinv_step : ∀ w ∈ activeVertices n r, OpenFlipWitness.IsOpen (st.state.raw : Set Point) w →
      ∀ y : (sc₀ n).grid → Bool,
      1 / compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state y) w ≤
        compStepRatio⁻¹ / compensator (sc₀ n) r st.state w := by
    intro w hw ho y
    have hR := hlongR r hrR st.state hreach hP0 w hw ho
    have hge := compensator_step_ge_ratio hcut_n st.state y w (hlong_p w).le hR
    have hc0 : 0 < compStepRatio * compensator (sc₀ n) r st.state w :=
      mul_pos compStepRatio_pos (hcomp_pos w)
    have h1 : 1 / compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state y) w ≤
        1 / (compStepRatio * compensator (sc₀ n) r st.state w) :=
      one_div_le_one_div_of_le hc0 hge
    have hid : ∀ (a b : ℝ), 1 / (a * b) = a⁻¹ / b := fun a b => by
      rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_inv, mul_comm]
    exact h1.trans_eq (hid _ _)
  let pairWt : Point × Point → ℝ := fun q =>
    (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) /
      ((plan.side : ℝ) ^ 2 * compensator (sc₀ n) r st.state q.1 * compensator (sc₀ n) r st.state q.2)
  have hpairWt_nn : ∀ q, 0 ≤ pairWt q := fun q =>
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (hcomp_pos q.1).le) (hcomp_pos q.2).le)
  have hper_w_influence : ∀ w ∈ activeVertices n r, OpenFlipWitness.IsOpen (st.state.raw : Set Point) w →
      (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state then
        p z * ((if w = z.val then (1 : ℝ) else 0) +
          (if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then (1 : ℝ) else 0) +
          (if w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then (1 : ℝ) else 0) +
          (if w ≠ z.val then
            ∑ u : (sc₀ n).grid, if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
           else 0) +
          (if w ≠ z.val then
            ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
           else 0))
       else 0) ≤
      (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
        30 * wMaxConst + activeCodegConst) * (1 + Real.log (n : ℝ)) * plan.increment r := by
    intro w hw_act hw_open
    have hwG : w ∈ RawNibbleTarget.grid n := activeVertices_subset_grid n r hw_act
    -- Split into 5 sums
    have hsplit5 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state then
        p z * ((if w = z.val then (1 : ℝ) else 0) +
          (if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then (1 : ℝ) else 0) +
          (if w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then (1 : ℝ) else 0) +
          (if w ≠ z.val then
            ∑ u : (sc₀ n).grid, if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
           else 0) +
          (if w ≠ z.val then
            ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
           else 0))
       else 0) =
      (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w = z.val then p z else 0) +
      (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
          ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then p z else 0) +
      (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
          ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then p z else 0) +
      (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
          p z * ∑ u : (sc₀ n).grid, if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
        else 0) +
      (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
          p z * ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
        else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzC : z.val ∈ candidates (sc₀ n) r st.state
      · rw [ite_eq_left hzC]
        simp only [mul_add]
        congr 1; congr 1; congr 1; congr 1
        · by_cases h : w = z.val
          · rw [ite_eq_left h, ite_eq_left ⟨hzC, h⟩, mul_one]
          · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.2), mul_zero]
        · by_cases h : w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
          · rw [ite_eq_left h, ite_eq_left ⟨hzC, h⟩, mul_one]
          · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.2), mul_zero]
        · by_cases h : w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0
          · rw [ite_eq_left h, ite_eq_left ⟨hzC, h⟩, mul_one]
          · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.2), mul_zero]
        · by_cases h : w ≠ z.val
          · rw [ite_eq_left h, ite_eq_left ⟨hzC, h⟩]
          · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.2), mul_zero]
        · by_cases h : w ≠ z.val
          · rw [ite_eq_left h, ite_eq_left ⟨hzC, h⟩]
          · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.2), mul_zero]
      · simp only [hzC, false_and, ite_false, add_zero]
    rw [hsplit5]
    -- S1: z.val = w
    have hS1 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w = z.val then p z else 0) ≤
        plan.increment r := by
      have hwG' : w ∈ (sc₀ n).grid := hgrid.symm ▸ hwG
      rw [Finset.sum_eq_single (⟨w, hwG'⟩ : (sc₀ n).grid)]
      · by_cases h : w ∈ candidates (sc₀ n) r st.state
        · rw [ite_eq_left ⟨h, rfl⟩]
          have hs : p ⟨w, hwG'⟩ ≤ plan.increment r * (n : ℝ) ^ (-39 / 10 * eta0) :=
            (hsamp r st.state hP0).1 w
          have hp_le : (n : ℝ) ^ (-39 / 10 * eta0) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
          exact hs.trans (mul_le_of_le_one_right hinc_nn hp_le)
        · simpa [h] using hinc_nn
      · intro z _ hzw; exact ite_eq_right fun h => hzw (Subtype.ext h.2.symm)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    -- S2: short directions
    have hS2 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
          ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then p z else 0) ≤
        ((shortDirections cutoff0).card : ℝ) * wMaxConst * plan.increment r := by
      have hpt2 : ∀ z : (sc₀ n).grid,
          (if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
              ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then p z else 0) ≤
          ∑ d' ∈ shortDirections cutoff0,
            if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧ detFromLine w d' z.val = 0 then p z else 0 := by
        intro z
        by_cases h : z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
            ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0
        · rw [ite_eq_left h]
          obtain ⟨hzC, hwz, d', hd', hdet⟩ := h
          have h1 : (if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
              detFromLine w d' z.val = 0 then p z else 0) = p z := ite_eq_left ⟨hzC, hwz, hdet⟩
          exact h1.symm.le.trans (Finset.single_le_sum (f := fun d' =>
            if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
              detFromLine w d' z.val = 0 then p z else 0)
            (fun _ _ => by split_ifs; exact hp0 z; exact le_rfl) hd')
        · rw [ite_eq_right h]
          exact Finset.sum_nonneg fun _ _ => by split_ifs; exact hp0 z; exact le_rfl
      refine (Finset.sum_le_sum fun z _ => hpt2 z).trans ?_
      rw [Finset.sum_comm]
      have hper_d : ∀ d' ∈ shortDirections cutoff0,
          (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
              detFromLine w d' z.val = 0 then p z else 0) ≤ wMaxConst * plan.increment r := by
        intro d' hd'
        -- Sum of sampling along L(w, d') ∩ candidates \ {w} ≤ inc r * hittingWeight(L(w, d')) ≤ wMaxConst * inc r
        have hle_hit : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
              detFromLine w d' z.val = 0 then p z else 0) ≤
            plan.increment r * hittingWeight (sc₀ n) r st.state (lineVertices (sc₀ n).grid w d') := by
          rw [← hinc_eq]
          unfold hittingWeight
          rw [Finset.mul_sum]
          dsimp only [p, roundProbs]
          rw [Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
          rw [Finset.sum_attach ((sc₀ n).grid) (fun z =>
            if z ∈ candidates (sc₀ n) r st.state ∧ w ≠ z ∧ detFromLine w d' z = 0 then
              sampling (sc₀ n) r st.state z else 0)]
          rw [← Finset.sum_filter]
          have hsub : (sc₀ n).grid.filter (fun z => z ∈ candidates (sc₀ n) r st.state ∧ w ≠ z ∧
                detFromLine w d' z = 0) ⊆
              eligible (sc₀ n) r st.state (lineVertices (sc₀ n).grid w d') := by
            intro z hz
            obtain ⟨hzG, hzC, _, hdet⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_inter.mpr ⟨hzC, Finset.mem_filter.mpr ⟨hzG, hdet⟩⟩
          refine (Finset.sum_le_sum fun z _ =>
            sampling_le_increment_mul_inverse (sc₀ n) r st.state z (hinc r) (hshort r z) (hlong_p z).le).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
            mul_nonneg (hinc r) (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hcomp_pos z).le))
        refine hle_hit.trans ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ hinc_nn
        have hhit_le : hittingWeight (sc₀ n) r st.state (lineVertices (sc₀ n).grid w d') ≤ wMaxConst := by
          have hwmax_ge : 2 * g3ShortK + 2 * Real.exp UShort ≤ wMaxConst := by
            unfold wMaxConst
            linarith [le_max_left (2 * g3ShortK + 2 * Real.exp UShort) (2 * g3K + 1)]
          rcases hP0 with ⟨rfl, hst0⟩ | hP
          · rw [hst0]
            unfold hittingWeight eligible
            have hcomp0 : ∀ u ∈ candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid w d',
                1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) 0 initial u) = 1 / (n : ℝ) := by
              intro u _
              have hc : compensator (sc₀ n) 0 initial u = 1 := by
                change compensator (certifiedSchedule cutoff0 eta0 n) 0 initial u = 1
                rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n]
                exact schedule_compensator_initial _ _
              rw [hc, mul_one, hside]
            rw [Finset.sum_congr rfl hcomp0, Finset.sum_const, nsmul_eq_mul, mul_one_div]
            have hsub : candidates (sc₀ n) 0 initial ∩ lineVertices (sc₀ n).grid w d' ⊆
                lineVertices (RawNibbleTarget.grid n ∩ (sc₀ n).rectangle 0) w d' := by
              intro u hu; obtain ⟨huC, huL⟩ := Finset.mem_inter.mp hu
              have hC := (mem_candidates_iff _ _ _ _).mp huC
              exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hgrid ▸ hC.1, hC.2.1⟩, (Finset.mem_filter.mp huL).2⟩
            have hcast : (_ : ℝ) ≤ (_ : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
            have hdiv := (div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)).trans
              (lineVertices_rect_card_div_le_two hn1 hcut_n ((sc₀ n).rectangle 0) w d' hd')
            have hexp1 : 1 ≤ Real.exp UShort := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr UShort_nonneg
            linarith [hdiv, g3ShortK_nonneg, hwmax_ge]
          · have hcard_le1 : (lineVertices plan.grid w d' ∩ st.state.raw).card ≤ 1 := by
              have hlt2 := open_lineSupport_card_lt_two plan st.state.raw r w hw_open d'
                (by rwa [certifiedPlan_cutoff])
              have hsub_ls : lineVertices plan.grid w d' ∩ st.state.raw ⊆ lineSupport st.state.raw w d' := by
                intro u hu; obtain ⟨huL, huR⟩ := Finset.mem_inter.mp hu
                exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hw_open.1 (h ▸ huR), huR⟩,
                  (Finset.mem_filter.mp huL).2⟩
              exact (Finset.card_le_card hsub_ls).trans (Nat.lt_succ_iff.mp hlt2)
            have hcap := hittingWeight_le_of_G3short hcut_n (P_g3short hP) hwG hd' hcard_le1
            have hdiv := lineVertices_rect_card_div_le_two hn1 hcut_n (plan.rectangle r) w d' hd'
            have hfl_le : g3ShortFloor n ≤ 2 * Real.exp UShort := by
              unfold g3ShortFloor g3Floor
              have hle1 : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
              nlinarith [Real.exp_pos UShort]
            have hc : hittingWeight (sc₀ n) r st.state (lineVertices (sc₀ n).grid w d') ≤
                g3ShortK * (((lineVertices (RawNibbleTarget.grid n ∩ plan.rectangle r) w d').card : ℝ) / (n : ℝ)) +
                  g3ShortFloor n := by
              rw [hgrid]; rw [hplan_grid, hplan_side, mul_div_assoc] at hcap; exact hcap
            linarith [hc, mul_le_mul_of_nonneg_left hdiv g3ShortK_nonneg, hfl_le, hwmax_ge]
        exact hhit_le
      calc
        _ ≤ ∑ _d' ∈ shortDirections cutoff0, wMaxConst * plan.increment r := Finset.sum_le_sum hper_d
        _ = ((shortDirections cutoff0).card : ℝ) * (wMaxConst * plan.increment r) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = _ := by ring
    -- S3: active collinearity with st.state.raw
    have hS3 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
          ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then p z else 0) ≤
        activeDegConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
      have hdeg_w := hdeg r hrR st.state hreach hP0 w hw_act hw_open
      have hle_deg : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
            ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then p z else 0) ≤
          plan.increment r * candidateActiveWeight (sc₀ n) r st.state w := by
        rw [← hinc_eq]
        unfold candidateActiveWeight
        rw [Finset.mul_sum]
        dsimp only [p, roundProbs]
        rw [Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
        rw [Finset.sum_attach ((sc₀ n).grid) (fun z =>
          if z ∈ candidates (sc₀ n) r st.state ∧ w ≠ z ∧
              ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z ∧ det w z u = 0 then
            sampling (sc₀ n) r st.state z else 0)]
        rw [← Finset.sum_filter]
        have hsub : (sc₀ n).grid.filter (fun z => z ∈ candidates (sc₀ n) r st.state ∧ w ≠ z ∧
              ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z ∧ det w z u = 0) ⊆
            (candidates (sc₀ n) r st.state).filter (fun z => z ≠ w ∧
              (witnesses st.state w z).card = 1) := by
          intro z hz
          obtain ⟨_, hzC, hwz, u, huR, huw, _, hdet⟩ := Finset.mem_filter.mp hz
          have hwit1 : (witnesses st.state w z).card = 1 := by
            have hu_mem : u ∈ witnesses st.state w z :=
              Finset.mem_filter.mpr ⟨huR, huw, hdet⟩
            have hle1 : (witnesses st.state w z).card ≤ 1 := by
              by_contra! hgt
              obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
              obtain ⟨haR, haw, had⟩ := Finset.mem_filter.mp ha
              obtain ⟨hbR, hbw, hbd⟩ := Finset.mem_filter.mp hb
              have hdet_ab : det w a b = 0 := by
                have h1 : (z.1 - w.1) * (a.2 - w.2) = (z.2 - w.2) * (a.1 - w.1) := by
                  unfold det at had; linarith
                have h2 : (z.1 - w.1) * (b.2 - w.2) = (z.2 - w.2) * (b.1 - w.1) := by
                  unfold det at hbd; linarith
                unfold det
                have hx : (z.1 - w.1) * ((a.1 - w.1) * (b.2 - w.2) - (a.2 - w.2) * (b.1 - w.1)) = 0 := by
                  linear_combination (a.1 - w.1) * h2 - (b.1 - w.1) * h1
                have hy : (z.2 - w.2) * ((a.1 - w.1) * (b.2 - w.2) - (a.2 - w.2) * (b.1 - w.1)) = 0 := by
                  linear_combination (a.2 - w.2) * h2 - (b.2 - w.2) * h1
                rcases mul_eq_zero.mp hx with hzx | hc
                · rcases mul_eq_zero.mp hy with hzy | hc
                  · exfalso; apply hwz; ext <;> omega
                  · exact hc
                · exact hc
              exact hw_open.2 a haR b hbR hab hdet_ab
            have hge1 : 1 ≤ (witnesses st.state w z).card := Finset.one_le_card.mpr ⟨u, hu_mem⟩
            omega
          exact Finset.mem_filter.mpr ⟨hzC, hwz.symm, hwit1⟩
        refine (Finset.sum_le_sum fun z _ =>
          sampling_le_increment_mul_inverse (sc₀ n) r st.state z (hinc r) (hshort r z) (hlong_p z).le).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
          mul_nonneg (hinc r) (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hcomp_pos z).le))
      exact (hle_deg.trans (mul_le_mul_of_nonneg_left hdeg_w hinc_nn)).trans_eq (by ring)
    -- S4: Event-2 realized bits
    have hS4 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
          p z * ∑ u : (sc₀ n).grid, if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
        else 0) ≤ 30 * wMaxConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
      have heq_e2 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
            p z * ∑ u : (sc₀ n).grid, if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
          else 0) =
          WeightedBernoulliChernoff.score (event2Weight (sc₀ n) r st.state w) x := by
        trans ∑ z : (sc₀ n).grid, ∑ u : (sc₀ n).grid,
            if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
                x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p z else 0
        · refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val
          · rw [ite_eq_left hz, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu : x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 <;>
              simp [hz.1, hz.2, hu]
          · rw [ite_eq_right hz]
            exact (Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hz ⟨h.1, h.2.1⟩).symm
        · rw [Finset.sum_comm]
          unfold WeightedBernoulliChernoff.score
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hxu : x u = true
          · rw [show PrefixBernoulli.bit (x u) = 1 by simp [hxu, PrefixBernoulli.bit], mul_one]
            unfold event2Weight
            by_cases huC : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w
            · rw [ite_eq_left huC]
              have hsimp : (∑ z : (sc₀ n).grid,
                  if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
                      x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                      u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p z else 0) =
                  ∑ z : (sc₀ n).grid,
                    if z.val ∈ candidates (sc₀ n) r st.state ∧ z.val ≠ w ∧
                        z.val ≠ u.val ∧ det w u.val z.val = 0 then sampling (sc₀ n) r st.state z.val else 0 := by
                refine Finset.sum_congr rfl fun z _ => ?_
                have hdet_iff : det w z.val u.val = 0 ↔ det w u.val z.val = 0 := by
                  have hneg : det w u.val z.val = -(det w z.val u.val) := by unfold det; ring
                  constructor <;> intro h <;> linarith
                have hne_iff : u ≠ z ↔ z.val ≠ u.val := by
                  constructor
                  · intro h hz; exact h (Subtype.ext hz.symm)
                  · intro h hz; exact h (by rw [hz])
                have hiff : (z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
                    x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                    u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0) ↔
                    (z.val ∈ candidates (sc₀ n) r st.state ∧ z.val ≠ w ∧
                    z.val ≠ u.val ∧ det w u.val z.val = 0) := by
                  simp [hxu, huC.1, huC.2, hne_iff, hdet_iff, ne_comm (a := w)]
                exact if_congr hiff rfl rfl
              rw [hsimp, Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
              rw [Finset.sum_attach ((sc₀ n).grid) (fun z' =>
                if z' ∈ candidates (sc₀ n) r st.state ∧ z' ≠ w ∧ z' ≠ u.val ∧ det w u.val z' = 0 then
                  sampling (sc₀ n) r st.state z' else 0)]
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext z'
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨_, hzC, h1, h2, h3⟩; exact ⟨hzC, h1, h2, h3⟩
              · rintro ⟨hzC, h1, h2, h3⟩; exact ⟨((mem_candidates_iff _ _ _ _).mp hzC).1, hzC, h1, h2, h3⟩
            · rw [ite_eq_right huC]
              exact Finset.sum_eq_zero fun z _ => ite_eq_right fun h => huC ⟨h.2.2.2.1, h.2.2.2.2.1⟩
          · rw [show PrefixBernoulli.bit (x u) = 0 by simp [hxu, PrefixBernoulli.bit], mul_zero]
            exact Finset.sum_eq_zero fun z _ => ite_eq_right fun h => hxu h.2.2.1
      rw [heq_e2]
      have hth_eq : event2Thresh n r = 30 * wMaxConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
        unfold event2Thresh; ring
      rw [← hth_eq]
      exact hex2_ok w hw_act hw_open
    -- S5: Expected Event-2 sum
    have hS5 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
          p z * ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧
              u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
        else 0) ≤ activeCodegConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
      have heq_m2 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val then
            p z * ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
          else 0) =
          ∑ u : (sc₀ n).grid, p u * event2Weight (sc₀ n) r st.state w u := by
        trans ∑ z : (sc₀ n).grid, ∑ u : (sc₀ n).grid,
            if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
                u.val ∈ candidates (sc₀ n) r st.state ∧
                u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u * p z else 0
        · refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val
          · rw [ite_eq_left hz, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
            · rw [ite_eq_left hu, ite_eq_left ⟨hz.1, hz.2, hu⟩, mul_comm]
            · rw [ite_eq_right hu, mul_zero, ite_eq_right (fun h => hu h.2.2)]
          · rw [ite_eq_right hz]
            exact (Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hz ⟨h.1, h.2.1⟩).symm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          unfold event2Weight
          by_cases huC : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w
          · rw [ite_eq_left huC, Finset.mul_sum]
            have hsimp : (∑ z : (sc₀ n).grid,
                if z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
                    u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then
                  p u * p z else 0) =
                ∑ z : (sc₀ n).grid,
                  if z.val ∈ candidates (sc₀ n) r st.state ∧ z.val ≠ w ∧
                      z.val ≠ u.val ∧ det w u.val z.val = 0 then p u * sampling (sc₀ n) r st.state z.val else 0 := by
              refine Finset.sum_congr rfl fun z _ => ?_
              have hdet_iff : det w z.val u.val = 0 ↔ det w u.val z.val = 0 := by
                have hneg : det w u.val z.val = -(det w z.val u.val) := by unfold det; ring
                constructor <;> intro h <;> linarith
              have hne_iff : u ≠ z ↔ z.val ≠ u.val := by
                constructor
                · intro h hz; exact h (Subtype.ext hz.symm)
                · intro h hz; exact h (by rw [hz])
              have hiff : (z.val ∈ candidates (sc₀ n) r st.state ∧ w ≠ z.val ∧
                  u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0) ↔
                  (z.val ∈ candidates (sc₀ n) r st.state ∧ z.val ≠ w ∧
                  z.val ≠ u.val ∧ det w u.val z.val = 0) := by
                simp [huC.1, huC.2, hne_iff, hdet_iff, ne_comm (a := w)]
              exact if_congr hiff rfl rfl
            rw [hsimp, Finset.sum_coe_sort_eq_attach (s := (sc₀ n).grid)]
            rw [Finset.sum_attach ((sc₀ n).grid) (fun z' =>
              if z' ∈ candidates (sc₀ n) r st.state ∧ z' ≠ w ∧ z' ≠ u.val ∧ det w u.val z' = 0 then
                p u * sampling (sc₀ n) r st.state z' else 0)]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext z'
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨_, hzC, h1, h2, h3⟩; exact ⟨hzC, h1, h2, h3⟩
            · rintro ⟨hzC, h1, h2, h3⟩; exact ⟨((mem_candidates_iff _ _ _ _).mp hzC).1, hzC, h1, h2, h3⟩
          · rw [ite_eq_right huC, mul_zero]
            exact Finset.sum_eq_zero fun z _ => ite_eq_right fun h => huC ⟨h.2.2.1, h.2.2.2.1⟩
      rw [heq_m2]
      have hmean := NibbleGammaPairBounds.event2_mean_le (sc₀ n) r st.state w (hinc r) (hshort r) (fun u => (hlong_p u).le)
      have hod := hoff r hrR st.state hreach hP0 w hw_act hw_open
      rw [hinc_eq] at hmean
      have hsq_le : plan.increment r ^ 2 ≤ plan.increment r := by nlinarith [hinc_nn, hinc_le1]
      have h1 : plan.increment r ^ 2 * offDiagPairMass (sc₀ n) r st.state w ((sc₀ n).rectangle r) ≤
          plan.increment r * (activeCodegConst * (1 + Real.log (n : ℝ))) :=
        mul_le_mul hsq_le hod
          (by
            unfold offDiagPairMass
            exact Finset.sum_nonneg fun u _ => mul_nonneg
              (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hcomp_pos _).le))
              (event3Weight_nonneg (sc₀ n) r st.state w ((sc₀ n).rectangle r) (hshort r)
                (fun v => (hlong_p v).le) u))
          hinc_nn
      exact (hmean.trans h1).trans_eq (by ring)
    have hS1' : plan.increment r ≤ (1 + Real.log (n : ℝ)) * plan.increment r := by
      nlinarith [h1log, hinc_nn]
    have hS2' : ((shortDirections cutoff0).card : ℝ) * wMaxConst * plan.increment r ≤
        ((shortDirections cutoff0).card : ℝ) * wMaxConst * (1 + Real.log (n : ℝ)) * plan.increment r := by
      have hnn : 0 ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst * plan.increment r :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) wMaxConst_pos.le) hinc_nn
      nlinarith [h1log, hnn]
    linarith [hS1, hS1', hS2, hS2', hS3, hS4, hS5]
  -- Bound |gap jstep| in terms of z = coordinate order hk (k * r + jstep)
  let effInfl : (sc₀ n).grid → Point → ℝ := fun z w =>
    (if w = z.val then (1 : ℝ) else 0) +
    (if w ≠ z.val ∧ ∃ d' ∈ shortDirections cutoff0, detFromLine w d' z.val = 0 then (1 : ℝ) else 0) +
    (if w ≠ z.val ∧ ∃ u ∈ st.state.raw, u ≠ w ∧ u ≠ z.val ∧ det w z.val u = 0 then (1 : ℝ) else 0) +
    (if w ≠ z.val then
      ∑ u : (sc₀ n).grid, if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
          u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
     else 0) +
    (if w ≠ z.val then
      ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧
          u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
     else 0)
  have hgap_z : ∀ jstep < k,
      |BernoulliDoobExposure.gap p (revealed order (k * r + jstep)) (path jstep).bits
        (coordinate order hk (k * r + jstep)) (sc_fn r st.state)| ≤
      let z := coordinate order hk (k * r + jstep)
      if z.val ∈ candidates (sc₀ n) r st.state then
        ∑ d ∈ Dlong, ∑ q ∈ roundLinePairs plan v d i j,
          if OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
              OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2 then
            pairWt q * (effInfl z q.1 + effInfl z q.2)
          else 0
      else 0 := by
    intro jstep hjk
    set z := coordinate order hk (k * r + jstep)
    set rev := revealed order (k * r + jstep)
    have habs : |BernoulliDoobExposure.gap p rev (path jstep).bits z (sc_fn r st.state)| ≤
        BernoulliDoobExposure.expectation p rev (path jstep).bits
          (fun y => |sc_fn r st.state (Function.update y z true) -
            sc_fn r st.state (Function.update y z false)|) := by
      have hfresh : z ∉ rev := by
        exact coordinate_fresh order hk _
      rw [BernoulliDoobExposure.gap_eq_expected_difference p rev (path jstep).bits hfresh]
      unfold BernoulliDoobExposure.expectation
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [abs_mul, abs_of_nonneg (PrefixBernoulli.kernel_nonneg p rev (path jstep).bits y hp0 hp1)]
    refine habs.trans ?_
    by_cases hzC : z.val ∈ candidates (sc₀ n) r st.state
    · rw [ite_eq_left hzC]
      have hflip_y : ∀ y : (sc₀ n).grid → Bool,
          |sc_fn r st.state (Function.update y z true) - sc_fn r st.state (Function.update y z false)| ≤
            ∑ d ∈ Dlong, ∑ q ∈ roundLinePairs plan v d i j,
              if OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
                  OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2 then
                pairWt q * ((if vertexAffected n r st.state y z q.1 then (1 : ℝ) else 0) +
                  (if vertexAffected n r st.state y z q.2 then (1 : ℝ) else 0))
              else 0 := by
        intro y
        have hfl := longPairObservable_flip_le (t := t + 1) (r := r) hcut_n (Nat.succ_le_succ hrt) hth₂ v i j st.state hlong_p y z
        rw [ite_eq_left hzC] at hfl
        refine hfl.trans (Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun q hq => ?_)
        by_cases hopen : OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
            OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2
        · rw [ite_eq_left hopen, ite_eq_left hopen]
          have hq_mem := Finset.mem_filter.mp hq
          have hq12 := Finset.mem_product.mp hq_mem.1
          have hq1_r : q.1 ∈ (sc₀ n).rectangle i := by
            rw [← certifiedPlan_rectangle_eq n i]
            exact (Finset.mem_filter.mp hq12.1).1 |> fun h => (Finset.mem_inter.mp h).2
          have hq2_r : q.2 ∈ (sc₀ n).rectangle j := by
            rw [← certifiedPlan_rectangle_eq n j]
            exact (Finset.mem_filter.mp hq12.2).1 |> fun h => (Finset.mem_inter.mp h).2
          have hq1_act : q.1 ∈ activeVertices n r :=
            activeVertices_anti (by omega) (rectangle_subset_activeVertices n i hq1_r)
          have hq2_act : q.2 ∈ activeVertices n r :=
            activeVertices_anti (by omega) (rectangle_subset_activeVertices n j hq2_r)
          have hi1 := hinv_step q.1 hq1_act hopen.1 (Function.update y z false)
          have hi2 := hinv_step q.2 hq2_act hopen.2 (Function.update y z false)
          have hwt_le : certifiedVertexCap ^ 2 / ((plan.side : ℝ) ^ 2 *
              compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.1 *
              compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.2) ≤
              pairWt q := by
            dsimp only [pairWt]
            have hrew1 : certifiedVertexCap ^ 2 / ((plan.side : ℝ) ^ 2 *
                compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.1 *
                compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.2) =
                (certifiedVertexCap ^ 2 / (plan.side : ℝ) ^ 2) *
                  (1 / compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.1) *
                  (1 / compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.2) := by ring
            have hrew2 : (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2) /
                ((plan.side : ℝ) ^ 2 * compensator (sc₀ n) r st.state q.1 * compensator (sc₀ n) r st.state q.2) =
                (certifiedVertexCap ^ 2 / (plan.side : ℝ) ^ 2) *
                  (compStepRatio⁻¹ / compensator (sc₀ n) r st.state q.1) *
                  (compStepRatio⁻¹ / compensator (sc₀ n) r st.state q.2) := by ring
            rw [hrew1, hrew2]
            have h1pos : 0 ≤ 1 / compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.1 := by
              have hcomp_nn : 0 ≤ compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.1 := by
                unfold compensator
                change 0 ≤ (certifiedSchedule cutoff0 eta0 n).shortSurvival (r + 1) q.1 * _
                rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n, schedule_shortSurvival_eq]
                exact mul_nonneg (shortWeight_pos plan (r + 1) q.1).le
                  (transition_longSurvival_nonneg (sc₀ n) r st.state (fun w => (hlong_p w).le) _ q.1)
              exact div_nonneg zero_le_one hcomp_nn
            have h2pos : 0 ≤ 1 / compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.2 := by
              have hcomp_nn : 0 ≤ compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.2 := by
                unfold compensator
                change 0 ≤ (certifiedSchedule cutoff0 eta0 n).shortSurvival (r + 1) q.2 * _
                rw [← NibbleMedLineGamma.schedule_certifiedPlan_eq n, schedule_shortSurvival_eq]
                exact mul_nonneg (shortWeight_pos plan (r + 1) q.2).le
                  (transition_longSurvival_nonneg (sc₀ n) r st.state (fun w => (hlong_p w).le) _ q.2)
              exact div_nonneg zero_le_one hcomp_nn
            have hbase_nn : 0 ≤ certifiedVertexCap ^ 2 / (plan.side : ℝ) ^ 2 :=
              div_nonneg (sq_nonneg _) (sq_nonneg _)
            have hprod := mul_le_mul hi1 hi2 h2pos
              (div_nonneg (inv_nonneg.mpr compStepRatio_pos.le) (hcomp_pos q.1).le)
            calc
              (certifiedVertexCap ^ 2 / (plan.side : ℝ) ^ 2) *
                  (1 / compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.1) *
                  (1 / compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.2)
                = (certifiedVertexCap ^ 2 / (plan.side : ℝ) ^ 2) *
                    ((1 / compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.1) *
                     (1 / compensator (sc₀ n) (r + 1) (transition (sc₀ n) r st.state (Function.update y z false)) q.2)) := by ring
              _ ≤ (certifiedVertexCap ^ 2 / (plan.side : ℝ) ^ 2) *
                    ((compStepRatio⁻¹ / compensator (sc₀ n) r st.state q.1) *
                     (compStepRatio⁻¹ / compensator (sc₀ n) r st.state q.2)) :=
                  mul_le_mul_of_nonneg_left hprod hbase_nn
              _ = _ := by ring
          exact mul_le_mul_of_nonneg_right hwt_le
            (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
        · rw [ite_eq_right hopen, ite_eq_right hopen]
      have hexp_le : BernoulliDoobExposure.expectation p rev (path jstep).bits
            (fun y => |sc_fn r st.state (Function.update y z true) - sc_fn r st.state (Function.update y z false)|) ≤
          ∑ d ∈ Dlong, ∑ q ∈ roundLinePairs plan v d i j,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
                OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2 then
              pairWt q * (BernoulliDoobExposure.expectation p rev (path jstep).bits
                  (fun y => if vertexAffected n r st.state y z q.1 then (1 : ℝ) else 0) +
                BernoulliDoobExposure.expectation p rev (path jstep).bits
                  (fun y => if vertexAffected n r st.state y z q.2 then (1 : ℝ) else 0))
            else 0 := by
        unfold BernoulliDoobExposure.expectation
        have hstep1 : (∑ y : (sc₀ n).grid → Bool, PrefixBernoulli.kernel p rev (path jstep).bits y *
              |sc_fn r st.state (Function.update y z true) - sc_fn r st.state (Function.update y z false)|) ≤
            ∑ y : (sc₀ n).grid → Bool, PrefixBernoulli.kernel p rev (path jstep).bits y *
              (∑ d ∈ Dlong, ∑ q ∈ roundLinePairs plan v d i j,
                if OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
                    OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2 then
                  pairWt q * ((if vertexAffected n r st.state y z q.1 then (1 : ℝ) else 0) +
                    (if vertexAffected n r st.state y z q.2 then (1 : ℝ) else 0))
                else 0) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hflip_y y)
            (PrefixBernoulli.kernel_nonneg p rev (path jstep).bits y hp0 hp1)
        refine hstep1.trans_eq ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hopen : OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
            OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2
        · rw [ite_eq_left hopen]
          simp only [ite_eq_left hopen, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        · rw [ite_eq_right hopen]
          exact Finset.sum_eq_zero fun y _ => by rw [ite_eq_right hopen, mul_zero]
      refine hexp_le.trans (Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun q _ => ?_)
      by_cases hopen : OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
          OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2
      · rw [ite_eq_left hopen, ite_eq_left hopen]
        have hdom : ∀ w : Point,
            BernoulliDoobExposure.expectation p rev (path jstep).bits
              (fun y => if vertexAffected n r st.state y z w then (1 : ℝ) else 0) ≤ effInfl z w := by
          intro w
          refine (expected_vertexAffected_le p hp0 hp1 rev (path jstep).bits z w).trans ?_
          dsimp only [effInfl]
          have h4 : (if w ≠ z.val then
              ∑ u ∈ rev, if (path jstep).bits u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
             else 0) ≤
            (if w ≠ z.val then
              ∑ u : (sc₀ n).grid, if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0
             else 0) := by
            by_cases hwz : w ≠ z.val
            · rw [ite_eq_left hwz, ite_eq_left hwz]
              calc
                _ = ∑ u ∈ rev, if x u = true ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                      u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then (1 : ℝ) else 0 :=
                    Finset.sum_congr rfl fun u hu => by rw [hpath_bits jstep hjk u hu]
                _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun u => by split_ifs <;> norm_num
            · rw [ite_eq_right hwz, ite_eq_right hwz]
          have h5 : (if w ≠ z.val then
              ∑ u : (sc₀ n).grid, if u ∉ rev ∧ u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
             else 0) ≤
            (if w ≠ z.val then
              ∑ u : (sc₀ n).grid, if u.val ∈ candidates (sc₀ n) r st.state ∧
                  u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0 then p u else 0
             else 0) := by
            by_cases hwz : w ≠ z.val
            · rw [ite_eq_left hwz, ite_eq_left hwz]
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases hu : u.val ∈ candidates (sc₀ n) r st.state ∧ u.val ≠ w ∧ u ≠ z ∧ det w z.val u.val = 0
              · rw [ite_eq_left hu]
                by_cases hnr : u ∉ rev
                · rw [ite_eq_left ⟨hnr, hu⟩]
                · rw [ite_eq_right (fun h => hnr h.1)]; exact hp0 u
              · rw [ite_eq_right hu, ite_eq_right (fun h => hu h.2)]
            · rw [ite_eq_right hwz, ite_eq_right hwz]
          linarith
        exact mul_le_mul_of_nonneg_left (add_le_add (hdom q.1) (hdom q.2)) (hpairWt_nn q)
      · rw [ite_eq_right hopen, ite_eq_right hopen]
    · rw [ite_eq_right hzC]
      have hzero : ∀ y : (sc₀ n).grid → Bool,
          |sc_fn r st.state (Function.update y z true) - sc_fn r st.state (Function.update y z false)| = 0 := by
        intro y
        have h := longPairObservable_flip_le (t := t + 1) (r := r) hcut_n (Nat.succ_le_succ hrt) hth₂ v i j st.state hlong_p y z
        rw [ite_eq_right hzC] at h
        exact le_antisymm h (abs_nonneg _)
      unfold BernoulliDoobExposure.expectation
      exact le_of_eq (Finset.sum_eq_zero fun y _ => by simp only [hzero y, mul_zero])
  -- Sum over jstep ∈ range k = sum over z : (sc₀ n).grid
  have hsum_j : (∑ jstep ∈ Finset.range k,
        p (coordinate order hk (k * r + jstep)) *
          |BernoulliDoobExposure.gap p (revealed order (k * r + jstep)) (path jstep).bits
            (coordinate order hk (k * r + jstep)) (sc_fn r st.state)|) ≤
      ∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state then
        p z * (∑ d ∈ Dlong, ∑ q ∈ roundLinePairs plan v d i j,
          if OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
              OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2 then
            pairWt q * (effInfl z q.1 + effInfl z q.2)
          else 0)
      else 0 := by
    have h1 : (∑ jstep ∈ Finset.range k,
          p (coordinate order hk (k * r + jstep)) *
            |BernoulliDoobExposure.gap p (revealed order (k * r + jstep)) (path jstep).bits
              (coordinate order hk (k * r + jstep)) (sc_fn r st.state)|) ≤
        ∑ jstep ∈ Finset.range k,
          let z := coordinate order hk (k * r + jstep)
          if z.val ∈ candidates (sc₀ n) r st.state then
            p z * (∑ d ∈ Dlong, ∑ q ∈ roundLinePairs plan v d i j,
              if OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
                  OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2 then
                pairWt q * (effInfl z q.1 + effInfl z q.2)
              else 0)
          else 0 := by
      refine Finset.sum_le_sum fun jstep hj => ?_
      have hjk : jstep < k := Finset.mem_range.mp hj
      have hg := hgap_z jstep hjk
      dsimp only at hg ⊢
      by_cases hzC : (coordinate order hk (k * r + jstep)).val ∈ candidates (sc₀ n) r st.state
      · rw [ite_eq_left hzC] at hg ⊢
        exact mul_le_mul_of_nonneg_left hg (hp0 _)
      · rw [ite_eq_right hzC] at hg ⊢
        have h0 := le_antisymm hg (abs_nonneg _)
        rw [h0, mul_zero]
    refine h1.trans_eq ?_
    refine Finset.sum_bij (fun jstep hj => order ⟨jstep, Finset.mem_range.mp hj⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have := order.injective h
      exact congrArg Fin.val this
    · intro z _
      exact ⟨(order.symm z).val, Finset.mem_range.mpr (order.symm z).isLt, by simp⟩
    · intro jstep hj
      have hjk : jstep < k := Finset.mem_range.mp hj
      have hcoord : coordinate order hk (k * r + jstep) = order ⟨jstep, hjk⟩ := by
        unfold coordinate
        congr 1; ext
        exact (Nat.mul_add_mod k r jstep).trans (Nat.mod_eq_of_lt hjk)
      simp only [hcoord]
  -- Swap sum over z with sum over (d, q) and apply hper_w_influence
  set Cinf := (1 + ((shortDirections cutoff0).card : ℝ) * wMaxConst + activeDegConst +
      30 * wMaxConst + activeCodegConst)
  have hCinf_nn : 0 ≤ Cinf := by
    dsimp only [Cinf]
    have ha : 0 ≤ ((shortDirections cutoff0).card : ℝ) * wMaxConst :=
      mul_nonneg (Nat.cast_nonneg _) wMaxConst_pos.le
    linarith [ha, activeDegConst_nonneg, wMaxConst_pos, activeCodegConst_nonneg]
  have hswap_dq : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state then
        p z * (∑ d ∈ Dlong, ∑ q ∈ roundLinePairs plan v d i j,
          if OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
              OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2 then
            pairWt q * (effInfl z q.1 + effInfl z q.2)
          else 0)
      else 0) ≤
      (2 * Cinf * (1 + Real.log (n : ℝ)) * plan.increment r) *
        ∑ d ∈ Dlong, ∑ q ∈ roundLinePairs plan v d i j,
          if OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
              OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2 then
            pairWt q
          else 0 := by
    have heq_sw : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state then
          p z * (∑ d ∈ Dlong, ∑ q ∈ roundLinePairs plan v d i j,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
                OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2 then
              pairWt q * (effInfl z q.1 + effInfl z q.2)
            else 0)
        else 0) =
        ∑ d ∈ Dlong, ∑ q ∈ roundLinePairs plan v d i j,
          if OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
              OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2 then
            pairWt q *
              ((∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state then p z * effInfl z q.1 else 0) +
               (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state then p z * effInfl z q.2 else 0))
          else 0 := by
      have h1 : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state then
            p z * (∑ d ∈ Dlong, ∑ q ∈ roundLinePairs plan v d i j,
              if OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
                  OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2 then
                pairWt q * (effInfl z q.1 + effInfl z q.2)
              else 0)
          else 0) =
          ∑ z : (sc₀ n).grid, ∑ d ∈ Dlong, ∑ q ∈ roundLinePairs plan v d i j,
            if OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
                OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2 then
              if z.val ∈ candidates (sc₀ n) r st.state then
                pairWt q * (p z * effInfl z q.1 + p z * effInfl z q.2)
              else 0
            else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hzC : z.val ∈ candidates (sc₀ n) r st.state
        · rw [ite_eq_left hzC, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hopen : OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
              OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2
          · rw [ite_eq_left hopen, ite_eq_left hopen, ite_eq_left hzC]; ring
          · rw [ite_eq_right hopen, ite_eq_right hopen, mul_zero]
        · rw [ite_eq_right hzC]
          exact (Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun q _ => by
            split_ifs <;> rfl).symm
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hopen : OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
          OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2
      · simp only [ite_eq_left hopen, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hzC : z.val ∈ candidates (sc₀ n) r st.state
        · simp only [ite_eq_left hzC]
        · simp only [ite_eq_right hzC, add_zero, mul_zero]
      · simp only [ite_eq_right hopen, Finset.sum_const_zero]
    rw [heq_sw, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    by_cases hopen : OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
        OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2
    · rw [ite_eq_left hopen, ite_eq_left hopen]
      have hq_mem := Finset.mem_filter.mp hq
      have hq12 := Finset.mem_product.mp hq_mem.1
      have hq1_r : q.1 ∈ (sc₀ n).rectangle i := by
        rw [← certifiedPlan_rectangle_eq n i]
        exact (Finset.mem_inter.mp (Finset.mem_filter.mp hq12.1).1).2
      have hq2_r : q.2 ∈ (sc₀ n).rectangle j := by
        rw [← certifiedPlan_rectangle_eq n j]
        exact (Finset.mem_inter.mp (Finset.mem_filter.mp hq12.2).1).2
      have hq1_act : q.1 ∈ activeVertices n r :=
        activeVertices_anti (by omega) (rectangle_subset_activeVertices n i hq1_r)
      have hq2_act : q.2 ∈ activeVertices n r :=
        activeVertices_anti (by omega) (rectangle_subset_activeVertices n j hq2_r)
      have hi1 := hper_w_influence q.1 hq1_act hopen.1
      have hi2 := hper_w_influence q.2 hq2_act hopen.2
      have hsum_i : (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state then p z * effInfl z q.1 else 0) +
          (∑ z : (sc₀ n).grid, if z.val ∈ candidates (sc₀ n) r st.state then p z * effInfl z q.2 else 0) ≤
          2 * Cinf * (1 + Real.log (n : ℝ)) * plan.increment r := by
        linarith [hi1, hi2]
      exact (mul_le_mul_of_nonneg_left hsum_i (hpairWt_nn q)).trans_eq (mul_comm _ _)
    · rw [ite_eq_right hopen, ite_eq_right hopen, mul_zero]
  -- Compare pairWt sum with longPairObservable n (t + 1) v i j h₂ r st.state
  have hpair_obs : (∑ d ∈ Dlong, ∑ q ∈ roundLinePairs plan v d i j,
        if OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.1 ∧
            OpenFlipWitness.IsOpen (st.state.raw : Set Point) q.2 then
          pairWt q
        else 0) ≤
      (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2 / certifiedHarmonicLower ^ 2) *
        longPairObservable n (t + 1) v i j h₂ r st.state := by
    unfold longPairObservable twoHorizonLongWeight
    have hD_eq : (shortDirections plan.side).filter (fun d => aStar0 n < directionSize d) = Dlong := by
      rw [hplan_side]
    rw [hD_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨_, hopen1, hopen2⟩ := Finset.mem_filter.mp hq
    have h1 := (certified_vertexHarmonic_bounds hcut_n (by omega : r ≤ t + 1) st.state q.1 hopen1).1
    have h2 := (certified_vertexHarmonic_bounds hcut_n (by omega : r ≤ h₂) st.state q.2 hopen2).1
    have hprod : certifiedHarmonicLower ^ 2 ≤
        vertexHarmonic plan st.state.raw r (t + 1) q.1 * vertexHarmonic plan st.state.raw r h₂ q.2 := by
      rw [pow_two]
      exact mul_le_mul h1 h2 certifiedHarmonicLower_pos.le (certifiedHarmonicLower_pos.le.trans h1)
    have hden_eq : pairDenominator plan r st.state q.1 q.2 =
        (plan.side : ℝ) ^ 2 * compensator (sc₀ n) r st.state q.1 * compensator (sc₀ n) r st.state q.2 := by
      unfold pairDenominator compensator
      rw [NibbleMedLineGamma.schedule_certifiedPlan_eq n]
    have hden_nn : 0 ≤ pairDenominator plan r st.state q.1 q.2 := by
      rw [hden_eq]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (hcomp_pos q.1).le) (hcomp_pos q.2).le
    dsimp only [pairWt]
    rw [← hden_eq, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hden_nn
    have hcoeff_nn : 0 ≤ certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2 / certifiedHarmonicLower ^ 2 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    have hEq : (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2 / certifiedHarmonicLower ^ 2) *
        certifiedHarmonicLower ^ 2 = certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2 :=
      div_mul_cancel₀ _ (pow_ne_zero _ certifiedHarmonicLower_pos.ne')
    calc
      certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2
        = (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2 / certifiedHarmonicLower ^ 2) *
            certifiedHarmonicLower ^ 2 := hEq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod hcoeff_nn
  refine (hsum_j.trans hswap_dq).trans ?_
  have hpref_nn : 0 ≤ 2 * Cinf * (1 + Real.log (n : ℝ)) * plan.increment r :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCinf_nn) (by linarith)) hinc_nn
  have h1 := mul_le_mul_of_nonneg_left
    (hpair_obs.trans (mul_le_mul_of_nonneg_left hobs_le
      (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))) hpref_nn
  refine h1.trans ?_
  have hC_le : 2 * (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2 / certifiedHarmonicLower ^ 2) * 34 * Cinf ≤
      qlongVarPerRoundConst := by
    unfold qlongVarPerRoundConst; dsimp only [Cinf]; linarith
  calc
    2 * Cinf * (1 + Real.log (n : ℝ)) * plan.increment r *
        (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2 / certifiedHarmonicLower ^ 2 * (34 * (1 + Real.log (n : ℝ))))
      = (2 * (certifiedVertexCap ^ 2 * compStepRatio⁻¹ ^ 2 / certifiedHarmonicLower ^ 2) * 34 * Cinf) *
          (1 + Real.log (n : ℝ)) ^ 2 * plan.increment r := by ring
    _ ≤ qlongVarPerRoundConst * (1 + Real.log (n : ℝ)) ^ 2 * plan.increment r :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)) hinc_nn

end QlongJumpAndVariationBounds

end NibbleQlongJumpBounds
