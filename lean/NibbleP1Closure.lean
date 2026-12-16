import NibbleP1DirectionSplit

/-! **Step 3 completion: deterministic closure of `Comp.p1` from `(G3short, G3, G1b, Dmed, Dlong, Qlong)`.**

Follows Proposition 4.4 Step 1 and Section 4.6 of `no_three_in_line_complete_proof.md`:
* **Active neighborhood weight (`candidateActiveWeight`)**: split at `stepSize w z ≤ aStar0 n`.
  Short lines (`≤ cutoff0`) contribute `O(cutoff0²)` via `G3short`; medium lines
  (`cutoff0 < a ≤ aStar0 n`) contribute `≤ 2 * g3K * Dmed + g3Floor n * G1b ≤ 2 * g3K * dmedCoef * log n + 30 * B0`;
  long edges (`a > aStar0 n`) land in `activeLongNeighborhood` and are bounded in one shot
  by `Dlong` plus the discrete long neighborhood load `≤ 8 * B0 * (1 + log n)`. Summing
  against `CD = 2 * g3K * dmedCoef + 16 * B0 + 2` gives `≤ dBound n`.
* **Codegree weight (`candidateCodegreeWeight`)**: cover `pairSetAt` by `shortDirections n`
  using `NibbleP1DirectionSplit.pairSetAt_subset_biUnion`, then split at `cutoff0` and `aStar0 n`.
  Short lines contribute `O(cutoff0²)`; medium lines contribute `(g3K * (2/a) + g3Floor n)² ≤ 8 * g3K² / a² + 2 * (g3Floor n)²`,
  whose shell sum is `≤ 32 * g3K² * log n + O(1)`; long pairs lie inside `roundLinePairs`
  filtered by `IsOpen` and are bounded in one shot by `Qlong` at `(t, t, t)` plus
  `discreteLongPairWeight ≤ 4 * (1 + log n)`. Summing against `CQ = 32 * g3K² + 16 + 2`
  gives `≤ qBound n`.

Hence `P1 n t s` follows deterministically from the six earlier components on any reachable
state, reducing `componentMass … Comp.p1` to the sum of those six component masses. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 300000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds
open NibbleGammaEventOne NibbleGammaSystem NibbleMedInputs NibbleClosuresG2Conflict
open NibbleCertifiedLongExposure NibbleCertifiedLineLoad NibbleLongHarmonicObservables
open NibbleConcreteEventOneClosure NibbleConcreteG2Closure NibbleG4FirstFailure
open NibbleFirstFailureUnion NibbleAggregateClosure NibbleAggregatePlanClosure
open NibbleReachableExpectation NibbleAsymptoticRates NibbleReplayHistory
open NibbleG1aEventOne NibbleG1G2OverlapClosure NibbleRound0Codegree NibbleP1DirectionSplit
open PrimitiveLineDivisors PrimitiveLineHitting PrimitiveLineHarmonic GridCodegreeGrouping
open NibbleMedDirectionBudget NibbleCertifiedActiveCountClosure NibbleRectanglePlan
open NibblePlanSubdivision NibbleMedSupermartingale NibbleCertifiedG4MedClosure
open NibbleClockHorizonClosure NibbleMedLineGamma SubPoissonMomentClosures Filter
open scoped BigOperators Classical Topology

namespace NibbleP1Closure

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private noncomputable abbrev R₀ (n : ℕ) : ℕ := certifiedRounds eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections
attribute [local irreducible] certifiedPlan certifiedStages

private theorem sc₀_grid_eq (n : ℕ) : (sc₀ n).grid = RawNibbleTarget.grid n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedSchedule st c η m).grid = RawNibbleTarget.grid m := fun _ _ _ _ => rfl
  dsimp only [sc₀]
  rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
  exact h _ cutoff0 eta0 n

private theorem sc₀_side_eq (n : ℕ) : (sc₀ n).side = n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedSchedule st c η m).side = m := fun _ _ _ _ => rfl
  dsimp only [sc₀]
  rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
  exact h _ cutoff0 eta0 n

private theorem schedule_certifiedPlan_eq (n : ℕ) :
    schedule (certifiedPlan cutoff0 eta0 n) = sc₀ n := by
  unfold sc₀ certifiedPlan certifiedSchedule
  have hrect : ∀ (sts : List NibbleRectanglePlan.RectangleStage) (c : ℕ) (η : ℝ) (m : ℕ),
      rectangleSchedule sts c η m =
        schedule (subdividedPlan (sts.map (latticeStage m)) c η m) :=
    fun _ _ _ _ => rfl
  exact (hrect (stages fullLeaves) cutoff0 eta0 n).symm

private theorem certifiedPlan_grid_eq (n : ℕ) :
    (certifiedPlan cutoff0 eta0 n).grid = RawNibbleTarget.grid n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedPlan st c η m).grid = RawNibbleTarget.grid m := fun _ _ _ _ => rfl
  rw [certifiedPlan]
  exact h _ cutoff0 eta0 n

private theorem certifiedPlan_side_eq (n : ℕ) :
    (certifiedPlan cutoff0 eta0 n).side = n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedPlan st c η m).side = m := fun _ _ _ _ => rfl
  rw [certifiedPlan]
  exact h _ cutoff0 eta0 n

private theorem densityBound0_eq : densityBound0 = (1459 : ℝ) / 500 := rfl

/-! ### Line cardinality & harmonic helpers -/

private theorem lineVertices_rect_card_div_le {n : ℕ} (hn : 1 ≤ n) (rect : Finset Point)
    {w d : Point} (hd_prim : Int.gcd d.1 d.2 = 1) (hd_pos : 0 < directionSize d)
    (hd_le : directionSize d ≤ n) :
    ((lineVertices (RawNibbleTarget.grid n ∩ rect) w d).card : ℝ) / (n : ℝ) ≤
      2 / (directionSize d : ℝ) := by
  let B := lineVertices (RawNibbleTarget.grid n ∩ rect) w d
  have hstep_eq : PrimitiveLineHarmonic.step d = (directionSize d : ℤ) := by
    simp [PrimitiveLineHarmonic.step, directionSize, Nat.cast_max]
  have hstep_pos : 0 < PrimitiveLineHarmonic.step d := by
    rw [hstep_eq]
    exact_mod_cast hd_pos
  have hcard := line_grid_card_mul_step_lt w d n B hd_prim hstep_pos
    (fun x hx => (RawNibbleTarget.mem_grid_iff n x).mp
      (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).1)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  rw [hstep_eq] at hcard
  have hcardR : (B.card : ℝ) * (directionSize d : ℝ) < (n : ℝ) + (directionSize d : ℝ) := by
    exact_mod_cast hcard
  have hdnR : (directionSize d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le
  have hmul : (B.card : ℝ) * (directionSize d : ℝ) ≤ 2 * (n : ℝ) := by linarith only [hcardR, hdnR]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdR_pos : (0 : ℝ) < (directionSize d : ℝ) := by exact_mod_cast hd_pos
  exact (div_le_div_iff₀ hn_pos hdR_pos).mpr (by linarith only [hmul])

private theorem lineSupport_grid_card_div_le {n : ℕ} (hn : 1 ≤ n) {w d : Point}
    (hw : w ∈ RawNibbleTarget.grid n) (hd_prim : Int.gcd d.1 d.2 = 1)
    (hd_pos : 0 < directionSize d) :
    ((lineSupport (RawNibbleTarget.grid n) w d).card : ℝ) / (n : ℝ) ≤
      1 / (directionSize d : ℝ) := by
  let S := lineSupport (RawNibbleTarget.grid n) w d
  have hwNot : w ∉ S := by
    intro hwS
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp hwS).1).1 rfl
  have hstep_eq : PrimitiveLineHarmonic.step d = (directionSize d : ℤ) := by
    simp [PrimitiveLineHarmonic.step, directionSize, Nat.cast_max]
  have hstep_pos : 0 < PrimitiveLineHarmonic.step d := by
    rw [hstep_eq]
    exact_mod_cast hd_pos
  have hcard := line_grid_card_mul_step_lt w d n (insert w S) hd_prim hstep_pos
    (fun z hz => by
      rcases Finset.mem_insert.mp hz with hzw | hzS
      · rw [hzw]
        exact (RawNibbleTarget.mem_grid_iff n w).mp hw
      · exact (RawNibbleTarget.mem_grid_iff n z).mp
          (Finset.mem_erase.mp (Finset.mem_filter.mp hzS).1).2)
    (fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · simp [detFromLine]
      · exact (Finset.mem_filter.mp hzS).2)
  rw [hstep_eq, Finset.card_insert_of_notMem hwNot] at hcard
  have hcard' : ((S.card + 1 : ℕ) : ℤ) * (directionSize d : ℤ) <
      (n : ℤ) + (directionSize d : ℤ) := hcard
  have hmulZ : (S.card : ℤ) * (directionSize d : ℤ) < (n : ℤ) := by
    push_cast at hcard'
    linarith only [hcard']
  have hmulR : (S.card : ℝ) * (directionSize d : ℝ) ≤ (n : ℝ) := by
    have : (S.card : ℝ) * (directionSize d : ℝ) < (n : ℝ) := by exact_mod_cast hmulZ
    exact this.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdR_pos : (0 : ℝ) < (directionSize d : ℝ) := by exact_mod_cast hd_pos
  exact (div_le_div_iff₀ hn_pos hdR_pos).mpr (by linarith only [hmulR])

private theorem sum_Ioc_inv_le_one_add_log {a b : ℕ} (ha : 1 ≤ a) (hb : a ≤ b) :
    (∑ k ∈ Finset.Ioc a b, (1 / (k : ℝ))) ≤ 1 + Real.log (b : ℝ) := by
  have hharm_sum : ∑ k ∈ Finset.Icc 1 b, (1 / (k : ℝ)) = (harmonic b : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hsub : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hk.1)
      simp [hsub]
  have hsub : Finset.Ioc a b ⊆ Finset.Icc 1 b := fun k hk => by
    rw [Finset.mem_Ioc] at hk
    exact Finset.mem_Icc.mpr ⟨by omega, hk.2⟩
  have hle : (∑ k ∈ Finset.Ioc a b, (1 / (k : ℝ))) ≤ ∑ k ∈ Finset.Icc 1 b, (1 / (k : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  rw [hharm_sum] at hle
  exact hle.trans (harmonic_le_one_add_log b)

private theorem shortDirection_data {A : ℕ} {d : Point} (hd : d ∈ shortDirections A) :
    directionSize d ≤ A ∧ Int.gcd d.1 d.2 = 1 ∧ 0 < directionSize d ∧ d ≠ (0, 0) := by
  obtain ⟨hle, hprim, _⟩ := mem_shortDirections_iff.mp hd
  have hd_ne : d ≠ (0, 0) := by
    intro h0
    rw [h0] at hprim
    norm_num at hprim
  have hpos : 0 < directionSize d := by
    by_contra h
    have hz : directionSize d = 0 := by omega
    unfold directionSize at hz
    have hx : d.1.natAbs = 0 := by omega
    have hy : d.2.natAbs = 0 := by omega
    exact hd_ne (Prod.ext (Int.natAbs_eq_zero.mp hx) (Int.natAbs_eq_zero.mp hy))
  exact ⟨hle, hprim, hpos, hd_ne⟩

private theorem lineSupport_inter_eq_lineVertices_inter {grid s_raw : Finset Point}
    {w d : Point} (hw_not : w ∉ s_raw) :
    lineSupport grid w d ∩ s_raw = lineVertices grid w d ∩ s_raw := by
  ext y
  simp only [lineSupport, lineVertices, Finset.mem_inter, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨⟨_, hyG⟩, hyd⟩, hyR⟩
    exact ⟨⟨hyG, hyd⟩, hyR⟩
  · rintro ⟨⟨hyG, hyd⟩, hyR⟩
    refine ⟨⟨⟨fun h => hw_not (h ▸ hyR), hyG⟩, hyd⟩, hyR⟩

/-! ### Deterministic discrete long bounds -/

private theorem discreteLongNeighborhood_le {n t : ℕ} (hn : 1 ≤ n) (haStar : aStar0 n ≤ n)
    {w : Point} (hw : w ∈ RawNibbleTarget.grid n) :
    discreteLongNeighborhood (certifiedPlan cutoff0 eta0 n) (aStar0 n) w t ≤
      8 * B0 * (1 + Real.log (n : ℝ)) := by
  let plan := certifiedPlan cutoff0 eta0 n
  let D := (shortDirections n).filter (fun d => aStar0 n < directionSize d)
  have hgrid : plan.grid = RawNibbleTarget.grid n := certifiedPlan_grid_eq n
  have hside : plan.side = n := certifiedPlan_side_eq n
  have hD_dir : ∀ d ∈ D,
      ∑ i ∈ Finset.range t, plan.increment i * ((roundLinePairs plan w d i t).card : ℝ) /
        (plan.side : ℝ) ^ 2 ≤
        2 * B0 / ((directionSize d : ℝ) ^ 2) := by
    intro d hd
    obtain ⟨hdn, hd_prim, hd_pos, _⟩ := shortDirection_data (Finset.mem_filter.mp hd).1
    have hcard_i : ∀ i ∈ Finset.range t,
        ((roundLinePairs plan w d i t).card : ℝ) ≤
          ((lineVertices (plan.grid ∩ plan.rectangle i) w d).card : ℝ) *
            ((lineSupport (RawNibbleTarget.grid n) w d).card : ℝ) := by
      intro i _
      have hsub : roundLinePairs plan w d i t ⊆
          (lineVertices (plan.grid ∩ plan.rectangle i) w d) ×ˢ
            (lineSupport (RawNibbleTarget.grid n) w d) := by
        intro p hp
        obtain ⟨hpP, _, hpw2, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
        refine Finset.mem_product.mpr ⟨hp1, ?_⟩
        obtain ⟨hp2GR, hp2det⟩ := Finset.mem_filter.mp hp2
        have hp2G : p.2 ∈ RawNibbleTarget.grid n := hgrid ▸ (Finset.mem_inter.mp hp2GR).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpw2, hp2G⟩, hp2det⟩
      calc
        ((roundLinePairs plan w d i t).card : ℝ)
          ≤ (((lineVertices (plan.grid ∩ plan.rectangle i) w d) ×ˢ
              (lineSupport (RawNibbleTarget.grid n) w d)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
        _ = _ := by rw [Finset.card_product, Nat.cast_mul]
    have hsum_le :
        (∑ i ∈ Finset.range t, plan.increment i * ((roundLinePairs plan w d i t).card : ℝ) /
          (plan.side : ℝ) ^ 2) ≤
          load plan w d t * (((lineSupport (RawNibbleTarget.grid n) w d).card : ℝ) / (n : ℝ)) := by
      calc
        _ ≤ ∑ i ∈ Finset.range t, plan.increment i *
              (((lineVertices (plan.grid ∩ plan.rectangle i) w d).card : ℝ) *
                ((lineSupport (RawNibbleTarget.grid n) w d).card : ℝ)) /
              (plan.side : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hcard_i i hi) (certifiedPlan_increment_nonneg n i))
              (sq_nonneg _)
        _ = (∑ i ∈ Finset.range t,
              plan.increment i * ((lineVertices (plan.grid ∩ plan.rectangle i) w d).card : ℝ) /
                plan.side) *
              (((lineSupport (RawNibbleTarget.grid n) w d).card : ℝ) / (n : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hside]
            ring
        _ = _ := rfl
    have hload_le : load plan w d t ≤ 2 * densityBound0 / (directionSize d : ℝ) := by
      rw [densityBound0_eq]
      exact certifiedPlan_line_load_le cutoff0 eta0 n t w d hd_prim hd_pos hdn
    have hload_le' : load plan w d t ≤ 2 * B0 / (directionSize d : ℝ) :=
      hload_le.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left densityBound0_le_B0 zero_le_two) (Nat.cast_nonneg _))
    have hsupp_le : ((lineSupport (RawNibbleTarget.grid n) w d).card : ℝ) / (n : ℝ) ≤
        1 / (directionSize d : ℝ) :=
      lineSupport_grid_card_div_le hn hw hd_prim hd_pos
    refine hsum_le.trans ?_
    calc
      load plan w d t * (((lineSupport (RawNibbleTarget.grid n) w d).card : ℝ) / (n : ℝ))
        ≤ (2 * B0 / (directionSize d : ℝ)) * (1 / (directionSize d : ℝ)) :=
          mul_le_mul hload_le' hsupp_le (by positivity)
            (div_nonneg (mul_nonneg zero_le_two B0_nonneg) (Nat.cast_nonneg _))
      _ = 2 * B0 / (directionSize d : ℝ) ^ 2 := by ring
  unfold discreteLongNeighborhood discreteLongNeighborhoodAt
  have hD_eq : (shortDirections plan.side).filter (fun d => aStar0 n < directionSize d) = D := by
    simp [D, hside]
  rw [hD_eq]
  change (∑ d ∈ D, ∑ i ∈ Finset.range t,
      plan.increment i * ((roundLinePairs plan w d i t).card : ℝ) / (plan.side : ℝ) ^ 2) ≤ _
  calc
    (∑ d ∈ D, ∑ i ∈ Finset.range t,
        plan.increment i * ((roundLinePairs plan w d i t).card : ℝ) / (plan.side : ℝ) ^ 2)
      ≤ ∑ d ∈ D, 2 * B0 / ((directionSize d : ℝ) ^ 2) :=
        Finset.sum_le_sum fun d hd => hD_dir d hd
    _ ≤ ∑ a ∈ Finset.Icc (aStar0 n + 1) n,
          (4 * (a : ℝ)) * (2 * B0 / (a : ℝ) ^ 2) := by
        exact medium_direction_sum_le (aStar0 n) n (fun a => 2 * B0 / (a : ℝ) ^ 2)
          (fun a _ => div_nonneg (mul_nonneg zero_le_two B0_nonneg) (sq_nonneg _))
    _ = ∑ a ∈ Finset.Icc (aStar0 n + 1) n, 8 * B0 * (1 / (a : ℝ)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha0 : (0 : ℝ) < a := by
          exact_mod_cast lt_of_lt_of_le (Nat.zero_lt_succ (aStar0 n)) (Finset.mem_Icc.mp ha).1
        field_simp [ha0.ne']
        ring
    _ = 8 * B0 * ∑ a ∈ Finset.Icc (aStar0 n + 1) n, (1 / (a : ℝ)) := by rw [← Finset.mul_sum]
    _ = 8 * B0 * ∑ a ∈ Finset.Ioc (aStar0 n) n, (1 / (a : ℝ)) := by
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a
        simp [Finset.mem_Icc, Finset.mem_Ioc]
    _ ≤ 8 * B0 * (1 + Real.log (n : ℝ)) := by
        have haStar_pos : 1 ≤ aStar0 n := by
          unfold aStar0
          exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
        exact mul_le_mul_of_nonneg_left (sum_Ioc_inv_le_one_add_log haStar_pos haStar)
          (mul_nonneg (by norm_num) B0_nonneg)

private theorem discreteLongPairWeight_le {n t : ℕ} (hn : 1 ≤ n) (haStar : aStar0 n ≤ n)
    {w : Point} (hw : w ∈ RawNibbleTarget.grid n) :
    discreteLongPairWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) w t t ≤
      4 * (1 + Real.log (n : ℝ)) := by
  let plan := certifiedPlan cutoff0 eta0 n
  let D := (shortDirections n).filter (fun d => aStar0 n < directionSize d)
  have hgrid : plan.grid = RawNibbleTarget.grid n := certifiedPlan_grid_eq n
  have hside : plan.side = n := certifiedPlan_side_eq n
  have hD_dir : ∀ d ∈ D,
      ((roundLinePairs plan w d t t).card : ℝ) / (plan.side : ℝ) ^ 2 ≤
        1 / ((directionSize d : ℝ) ^ 2) := by
    intro d hd
    obtain ⟨_, hd_prim, hd_pos, _⟩ := shortDirection_data (Finset.mem_filter.mp hd).1
    have hsub : roundLinePairs plan w d t t ⊆
        (lineSupport (RawNibbleTarget.grid n) w d) ×ˢ
          (lineSupport (RawNibbleTarget.grid n) w d) := by
      intro p hp
      obtain ⟨hpP, hpw1, hpw2, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
      obtain ⟨hp1GR, hp1det⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hp2GR, hp2det⟩ := Finset.mem_filter.mp hp2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpw1, hgrid ▸ (Finset.mem_inter.mp hp1GR).1⟩, hp1det⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpw2, hgrid ▸ (Finset.mem_inter.mp hp2GR).1⟩, hp2det⟩⟩
    have hcard : ((roundLinePairs plan w d t t).card : ℝ) / (n : ℝ) ^ 2 ≤
        (((lineSupport (RawNibbleTarget.grid n) w d).card : ℝ) / (n : ℝ)) ^ 2 := by
      have hle : ((roundLinePairs plan w d t t).card : ℝ) ≤
          ((lineSupport (RawNibbleTarget.grid n) w d).card : ℝ) ^ 2 := by
        calc
          ((roundLinePairs plan w d t t).card : ℝ)
            ≤ (((lineSupport (RawNibbleTarget.grid n) w d) ×ˢ
                (lineSupport (RawNibbleTarget.grid n) w d)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
          _ = _ := by rw [Finset.card_product, Nat.cast_mul, sq]
      rw [div_pow]
      exact div_le_div_of_nonneg_right hle (sq_nonneg _)
    have hsupp := lineSupport_grid_card_div_le hn hw hd_prim hd_pos
    rw [hside]
    refine hcard.trans ?_
    calc
      (((lineSupport (RawNibbleTarget.grid n) w d).card : ℝ) / (n : ℝ)) ^ 2
        ≤ (1 / (directionSize d : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsupp 2
      _ = 1 / (directionSize d : ℝ) ^ 2 := by ring
  unfold discreteLongPairWeight
  have hD_eq : (shortDirections plan.side).filter (fun d => aStar0 n < directionSize d) = D := by
    simp [D, hside]
  rw [hD_eq]
  change (∑ d ∈ D, ((roundLinePairs plan w d t t).card : ℝ) / (plan.side : ℝ) ^ 2) ≤ _
  calc
    (∑ d ∈ D, ((roundLinePairs plan w d t t).card : ℝ) / (plan.side : ℝ) ^ 2)
      ≤ ∑ d ∈ D, 1 / ((directionSize d : ℝ) ^ 2) :=
        Finset.sum_le_sum fun d hd => hD_dir d hd
    _ ≤ ∑ a ∈ Finset.Icc (aStar0 n + 1) n, (4 * (a : ℝ)) * (1 / (a : ℝ) ^ 2) :=
        medium_direction_sum_le (aStar0 n) n (fun a => 1 / (a : ℝ) ^ 2)
          (fun a _ => by positivity)
    _ = ∑ a ∈ Finset.Icc (aStar0 n + 1) n, 4 * (1 / (a : ℝ)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha0 : (0 : ℝ) < a := by
          exact_mod_cast lt_of_lt_of_le (Nat.zero_lt_succ (aStar0 n)) (Finset.mem_Icc.mp ha).1
        field_simp [ha0.ne']
    _ = 4 * ∑ a ∈ Finset.Icc (aStar0 n + 1) n, (1 / (a : ℝ)) := by rw [← Finset.mul_sum]
    _ = 4 * ∑ a ∈ Finset.Ioc (aStar0 n) n, (1 / (a : ℝ)) := by
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a
        simp [Finset.mem_Icc, Finset.mem_Ioc]
    _ ≤ 4 * (1 + Real.log (n : ℝ)) := by
        have haStar_pos : 1 ≤ aStar0 n := by
          unfold aStar0
          exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
        exact mul_le_mul_of_nonneg_left (sum_Ioc_inv_le_one_add_log haStar_pos haStar)
          (by norm_num)

/-! ### Pair-sum identity for `candidateCodegreeWeight` -/

private theorem candidateCodegreeWeight_eq_sum_pairSetAt (n t : ℕ) (s : State) (w : Point) :
    candidateCodegreeWeight (sc₀ n) t s w =
      ∑ p ∈ pairSetAt n t s w,
        (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s p.1)) *
          (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s p.2)) := by
  unfold candidateCodegreeWeight pairSetAt
  have hinner : ∀ z1 ∈ (candidates (sc₀ n) t s).filter (fun z1 => w ≠ z1),
      (∑ z2 ∈ (candidates (sc₀ n) t s).filter
          (fun z2 => z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0),
        (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z1)) *
          (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z2))) =
      ∑ z2 ∈ candidates (sc₀ n) t s,
        if z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0 then
          (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z1)) *
            (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z2))
        else 0 := fun _ _ => Finset.sum_filter _ _
  have h0 :
      (∑ z1 ∈ (candidates (sc₀ n) t s).filter (fun z1 => w ≠ z1),
        ∑ z2 ∈ (candidates (sc₀ n) t s).filter
            (fun z2 => z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0),
          (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z1)) *
            (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z2))) =
      ∑ z1 ∈ (candidates (sc₀ n) t s).filter (fun z1 => w ≠ z1),
        ∑ z2 ∈ candidates (sc₀ n) t s,
          if z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0 then
            (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z1)) *
              (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z2))
          else 0 := Finset.sum_congr rfl hinner
  rw [h0]
  conv_rhs => rw [Finset.sum_filter]
  exact (Finset.sum_product'
    ((candidates (sc₀ n) t s).filter (fun z1 => w ≠ z1))
    (candidates (sc₀ n) t s)
    (fun z1 z2 => if z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0 then
      (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z1)) *
        (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z2))
    else 0)).symm

/-! ### Small modular helpers for `candidateActiveWeight_le_dBound` -/

private theorem activeWeight_long_le {n t : ℕ} (hn1 : 1 ≤ n) (haStar : aStar0 n ≤ n)
    {s : State} (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hDlong : Dlong n t s) {w : Point} (hw : w ∈ candidates (sc₀ n) t s)
    (hwG : w ∈ RawNibbleTarget.grid n) (hw_act : w ∈ activeVertices n t) :
    (∑ z ∈ ((candidates (sc₀ n) t s).filter
        (fun z => z ≠ w ∧ (witnesses s w z).card = 1)).filter
        (fun z => aStar0 n < stepSize w z),
      1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z)) ≤
      8 * B0 * Real.log (n : ℝ) + 8 * B0 + 1 := by
  let A_lg := ((candidates (sc₀ n) t s).filter
    (fun z => z ≠ w ∧ (witnesses s w z).card = 1)).filter (fun z => aStar0 n < stepSize w z)
  have hlong_sub : A_lg ⊆ activeLongNeighborhood (sc₀ n) t s (aStar0 n) w ((sc₀ n).rectangle t) := by
    intro z hz
    obtain ⟨hz_all, hstep⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzC, hzw, hcard⟩ := Finset.mem_filter.mp hz_all
    obtain ⟨hzG, hzR, hzO⟩ := (mem_candidates_iff (sc₀ n) t s z).mp hzC
    have hz_openR := (mem_openInRectangle (sc₀ n) s ((sc₀ n).rectangle t) z).mpr ⟨hzG, hzR, hzO⟩
    exact Finset.mem_filter.mpr ⟨hz_openR, hzw, hstep, hcard⟩
  have hlong_sum :
      (∑ z ∈ A_lg, 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z)) ≤
        longNeighborhoodWeight (sc₀ n) t s (aStar0 n) w := by
    unfold longNeighborhoodWeight hittingWeight eligible
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro z hz
      exact Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1, hlong_sub hz⟩
    · intro z _ _
      exact div_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort z) (hlong z)))
  have hD1 := hlong_sum.trans (hDlong w hw_act)
  have hD2 := discreteLongNeighborhood_le hn1 haStar hwG (t := t)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have herr_long : (n : ℝ) ^ (-(eta0 / 20)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
  linarith only [hD1, hD2, herr_long]

private theorem activeWeight_short_le {n t : ℕ} (hn1 : 1 ≤ n) (hcut_n : cutoff0 ≤ n)
    {s : State} (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hG3short : G3short n t s) {w : Point} (hwG : w ∈ RawNibbleTarget.grid n)
    (hw_open : OpenFlipWitness.IsOpen (s.raw : Set Point) w) :
    (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => directionSize d ≤ cutoff0),
      ∑ z ∈ (dirSetAt n t s w d).filter (fun z => (witnesses s w z).card = 1),
        1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z)) ≤
      ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) := by
  let D_short := (shortDirections (aStar0 n)).filter (fun d => directionSize d ≤ cutoff0)
  have hDshort_sub : D_short ⊆ shortDirections cutoff0 := by
    intro d hd
    obtain ⟨hd_a, hd_cut⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hprim, hor⟩ := mem_shortDirections_iff.mp hd_a
    exact mem_shortDirections_iff.mpr ⟨hd_cut, hprim, hor⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hfl_short : g3ShortFloor n ≤ 2 * Real.exp UShort := by
    unfold g3ShortFloor g3Floor
    have hpow : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
    exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg zero_le_two (Real.exp_nonneg _))).trans_eq
      (mul_one _)
  have hgrid := sc₀_grid_eq n
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hterm : ∀ d ∈ D_short,
      (∑ z ∈ (dirSetAt n t s w d).filter (fun z => (witnesses s w z).card = 1),
        1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z)) ≤
        2 * g3ShortK + 2 * Real.exp UShort := by
    intro d hd
    have hd_cut := hDshort_sub hd
    obtain ⟨hd_le_cut, hd_prim, hd_pos, hd_ne⟩ := shortDirection_data hd_cut
    have hcard_le1 : (lineVertices (certifiedPlan cutoff0 eta0 n).grid w d ∩ s.raw).card ≤ 1 := by
      rw [hplan_grid]
      exact lineVertices_inter_raw_card_le_one_of_isOpen hd_ne hw_open (by simp [detFromLine])
    have hcap := hittingWeight_le_of_G3short hcut_n hG3short hwG hd_cut hcard_le1
    have hcap' : hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d) ≤
        g3ShortK * ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
            (certifiedPlan cutoff0 eta0 n).rectangle t) w d).card : ℝ) /
            (certifiedPlan cutoff0 eta0 n).side + g3ShortFloor n := by
      rw [hgrid, ← hplan_grid]
      exact hcap
    have hblock := block_weight_le_of_cap hshort hlong hcap'
    have hdiv_le :
        ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
            (certifiedPlan cutoff0 eta0 n).rectangle t) w d).card : ℝ) /
          ((certifiedPlan cutoff0 eta0 n).side : ℝ) ≤ 2 := by
      rw [hplan_grid, hplan_side]
      have h2 := lineVertices_rect_card_div_le hn1 ((certifiedPlan cutoff0 eta0 n).rectangle t)
        (w := w) hd_prim hd_pos (hd_le_cut.trans hcut_n)
      have ha1 : (1 : ℝ) ≤ directionSize d := by exact_mod_cast hd_pos
      exact h2.trans (div_le_self (by norm_num) ha1)
    have h1 := mul_le_mul_of_nonneg_left hdiv_le g3ShortK_nonneg
    rw [mul_div_assoc] at hblock
    linarith only [hblock, h1, hfl_short]
  calc
    (∑ d ∈ D_short, _)
      ≤ ∑ _d ∈ D_short, (2 * g3ShortK + 2 * Real.exp UShort) := Finset.sum_le_sum hterm
    _ = (D_short.card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hDshort_sub)
          (add_nonneg (mul_nonneg zero_le_two g3ShortK_nonneg)
            (mul_nonneg zero_le_two (Real.exp_nonneg _)))

private theorem activeWeight_med_le {n t : ℕ} (hn1 : 1 ≤ n) (haStar_n : aStar0 n ≤ n)
    {s : State} (hs_sub : s.raw ⊆ (sc₀ n).grid) (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hG3 : G3 n t s) (hG1b : G1b n t s) (hDmed : Dmed n t s)
    {w : Point} (hwG : w ∈ RawNibbleTarget.grid n)
    (hw_open : OpenFlipWitness.IsOpen (s.raw : Set Point) w) :
    (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
      ∑ z ∈ (dirSetAt n t s w d).filter (fun z => (witnesses s w z).card = 1),
        1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z)) ≤
      2 * g3K * (dmedCoef * Real.log (n : ℝ)) + 30 * B0 := by
  let D_med := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
  have hgrid := sc₀_grid_eq n
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hw_not : w ∉ s.raw := hw_open.1
  have hterm : ∀ d ∈ D_med,
      (∑ z ∈ (dirSetAt n t s w d).filter (fun z => (witnesses s w z).card = 1),
        1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z)) ≤
        2 * g3K * ((1 / (directionSize d : ℝ)) * hitInd (lineSupport (sc₀ n).grid w d) s) +
          g3Floor n * hitInd (lineSupport (sc₀ n).grid w d) s := by
    intro d hd
    obtain ⟨hd_le_a, hd_prim, hd_pos, hd_ne⟩ := shortDirection_data (Finset.mem_filter.mp hd).1
    by_cases hne : ((dirSetAt n t s w d).filter (fun z => (witnesses s w z).card = 1)).Nonempty
    · obtain ⟨z, hz⟩ := hne
      obtain ⟨hzD, hzwit⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, hzw, hzdet⟩ := mem_dirSetAt.mp hzD
      have hwit_eq := witnesses_eq_lineVertices_raw hs_sub hd_ne hw_not hzw hzdet
      have hcard_line : (lineVertices (sc₀ n).grid w d ∩ s.raw).card = 1 := by
        rw [← hwit_eq]; exact hzwit
      have hne_line : (lineSupport (sc₀ n).grid w d ∩ s.raw).Nonempty := by
        rw [lineSupport_inter_eq_lineVertices_inter hw_not]
        exact Finset.card_pos.mp (by omega)
      have hhit : hitInd (lineSupport (sc₀ n).grid w d) s = 1 := by
        unfold hitInd; rw [ite_eq_left hne_line]
      have hcap := hG3 w hwG d hd (by rw [hplan_grid, ← hgrid]; omega)
      have hcap' : hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d) ≤
          g3K * ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
              (certifiedPlan cutoff0 eta0 n).rectangle t) w d).card : ℝ) /
              (certifiedPlan cutoff0 eta0 n).side + g3Floor n := by
        rw [hgrid, ← hplan_grid]
        exact hcap
      have hblock := block_weight_le_of_cap hshort hlong hcap'
      have hdiv_le :
          ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
              (certifiedPlan cutoff0 eta0 n).rectangle t) w d).card : ℝ) /
            ((certifiedPlan cutoff0 eta0 n).side : ℝ) ≤ 2 / (directionSize d : ℝ) := by
        rw [hplan_grid, hplan_side]
        exact lineVertices_rect_card_div_le hn1 ((certifiedPlan cutoff0 eta0 n).rectangle t)
          (w := w) hd_prim hd_pos (hd_le_a.trans haStar_n)
      have h1 := mul_le_mul_of_nonneg_left hdiv_le g3K_nonneg
      have h2eq : g3K * (2 / (directionSize d : ℝ)) = 2 * g3K * (1 / (directionSize d : ℝ)) := by ring
      rw [mul_div_assoc] at hblock
      rw [hhit, mul_one, mul_one]
      linarith only [hblock, h1, h2eq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      have hhit_nn : 0 ≤ hitInd (lineSupport (sc₀ n).grid w d) s := by
        unfold hitInd; split_ifs <;> norm_num
      have h1 : 0 ≤ 2 * g3K * ((1 / (directionSize d : ℝ)) * hitInd (lineSupport (sc₀ n).grid w d) s) :=
        mul_nonneg (mul_nonneg zero_le_two g3K_nonneg) (mul_nonneg (by positivity) hhit_nn)
      have h2 : 0 ≤ g3Floor n * hitInd (lineSupport (sc₀ n).grid w d) s :=
        mul_nonneg (g3Floor_nonneg n) hhit_nn
      linarith only [h1, h2]
  have hmed_hit_card :
      (∑ d ∈ D_med, hitInd (lineSupport (sc₀ n).grid w d) s) ≤ medCap n := by
    have heq : (∑ d ∈ D_med, hitInd (lineSupport (sc₀ n).grid w d) s) =
        ((D_med.filter (fun d => (lineSupport (sc₀ n).grid w d ∩ s.raw).Nonempty)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold hitInd
      split_ifs <;> simp
    rw [heq]
    have hsub : D_med.filter (fun d => (lineSupport (sc₀ n).grid w d ∩ s.raw).Nonempty) ⊆
        (shortDirections (aStar0 n)).filter (fun d =>
          cutoff0 < directionSize d ∧ (lineSupport (sc₀ n).grid w d ∩ s.raw).Nonempty) := by
      intro d hd
      obtain ⟨hdM, hne⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdS, hcutd⟩ := Finset.mem_filter.mp hdM
      exact Finset.mem_filter.mpr ⟨hdS, hcutd, hne⟩
    have hcard_le : ((D_med.filter (fun d =>
          (lineSupport (sc₀ n).grid w d ∩ s.raw).Nonempty)).card : ℝ) ≤
        (((shortDirections (aStar0 n)).filter (fun d =>
          cutoff0 < directionSize d ∧ (lineSupport (sc₀ n).grid w d ∩ s.raw).Nonempty)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard_le.trans (hG1b w hwG)
  have hfloor_med : g3Floor n * medCap n = 30 * B0 := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    unfold g3Floor medCap
    rw [← mul_assoc, mul_comm ((n : ℝ) ^ (-(eta0 / 4))) (30 * B0), mul_assoc,
      ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  calc
    (∑ d ∈ D_med, _)
      ≤ ∑ d ∈ D_med,
          (2 * g3K * ((1 / (directionSize d : ℝ)) * hitInd (lineSupport (sc₀ n).grid w d) s) +
            g3Floor n * hitInd (lineSupport (sc₀ n).grid w d) s) :=
        Finset.sum_le_sum hterm
    _ = 2 * g3K * (∑ d ∈ D_med,
          (1 / (directionSize d : ℝ)) * hitInd (lineSupport (sc₀ n).grid w d) s) +
          g3Floor n * (∑ d ∈ D_med, hitInd (lineSupport (sc₀ n).grid w d) s) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * g3K * (dmedCoef * Real.log (n : ℝ)) + g3Floor n * medCap n :=
        add_le_add (mul_le_mul_of_nonneg_left (hDmed w hwG) (mul_nonneg zero_le_two g3K_nonneg))
          (mul_le_mul_of_nonneg_left hmed_hit_card (g3Floor_nonneg n))
    _ = 2 * g3K * (dmedCoef * Real.log (n : ℝ)) + 30 * B0 := by rw [hfloor_med]

private theorem candidateActiveWeight_le_dBound :
    ∀ᶠ n in atTop, ∀ t < R₀ n, ∀ s,
      Reachable (sc₀ n) t 0 initial s →
      G3short n t s → G3 n t s → G1b n t s → Dmed n t s → Dlong n t s →
      ∀ w ∈ candidates (sc₀ n) t s, candidateActiveWeight (sc₀ n) t s w ≤ dBound n := by
  let C_const : ℝ :=
    ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) +
      30 * B0 + 8 * B0 + 1
  have hlog_lim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hconst_le_2log : ∀ᶠ n : ℕ in atTop, C_const ≤ 2 * Real.log (n : ℝ) := by
    filter_upwards [tendsto_atTop.mp hlog_lim (C_const / 2)] with n hn
    linarith only [hn]
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, hconst_le_2log] with
    n hn3 hcut hsetup hlog2
  obtain ⟨_, _, _, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have haStar_n : aStar0 n ≤ n := aStar0_le_side hn1
  have hcut_n : cutoff0 ≤ n := hcut.trans haStar_n
  have hgrid := sc₀_grid_eq n
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : Real.log 3 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn3)
    have hgt : (1 : ℝ) < Real.log 3 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
    linarith only [h3, hgt]
  have hB0_log : 8 * B0 ≤ 8 * B0 * Real.log (n : ℝ) :=
    le_mul_of_one_le_right (mul_nonneg (by norm_num) B0_nonneg) hlog_ge1
  intro t _ s hreach hG3short hG3 hG1b hDmed hDlong w hw
  have hs_sub : s.raw ⊆ (sc₀ n).grid :=
    reachable_raw_subset_grid (sc₀ n) t 0 initial s (Finset.empty_subset _) hreach
  have hlong := reachable_longSurvival_nonneg (sc₀ n) t 0 initial s hreach (fun _ => zero_le_one)
  have hw_cand := (mem_candidates_iff (sc₀ n) t s w).mp hw
  have hwG : w ∈ RawNibbleTarget.grid n := hgrid ▸ hw_cand.1
  have hw_act : w ∈ activeVertices n t := rectangle_subset_activeVertices n t hw_cand.2.1
  have hw_open := hw_cand.2.2
  let f : Point → ℝ := fun z => 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z)
  have hf_nn : ∀ z, 0 ≤ f z := fun z =>
    div_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort t z) (hlong z)))
  let A_all := (candidates (sc₀ n) t s).filter (fun z => z ≠ w ∧ (witnesses s w z).card = 1)
  let A_sm := A_all.filter (fun z => stepSize w z ≤ aStar0 n)
  let A_lg := A_all.filter (fun z => aStar0 n < stepSize w z)
  have hsplit_all : candidateActiveWeight (sc₀ n) t s w = (∑ z ∈ A_sm, f z) + (∑ z ∈ A_lg, f z) := by
    unfold candidateActiveWeight
    change (∑ z ∈ A_all, f z) = _
    rw [← Finset.sum_filter_add_sum_filter_not A_all (fun z => stepSize w z ≤ aStar0 n)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext z; simp [A_lg, not_le]
  have hsm_sub : A_sm ⊆ (shortDirections (aStar0 n)).biUnion (fun d => dirSetAt n t s w d) := by
    intro z hz
    obtain ⟨hz_all, hstep⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzC, hzw, _⟩ := Finset.mem_filter.mp hz_all
    obtain ⟨d, hdMem, hdSize, hdDet⟩ := canonical_dir_of_pair w z hzw
    have hd_prim := (mem_shortDirections_iff.mp hdMem).2.1
    have hd_orient := (mem_shortDirections_iff.mp hdMem).2.2
    have hd_aStar : directionSize d ≤ aStar0 n := by
      rw [hdSize, directionSize_normalizedDirection_eq_stepSize]; exact hstep
    exact Finset.mem_biUnion.mpr ⟨d, mem_shortDirections_iff.mpr ⟨hd_aStar, hd_prim, hd_orient⟩,
      mem_dirSetAt.mpr ⟨hzC, hzw, hdDet⟩⟩
  have hsm_le : (∑ z ∈ A_sm, f z) ≤
      (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => directionSize d ≤ cutoff0),
        ∑ z ∈ (dirSetAt n t s w d).filter (fun z => (witnesses s w z).card = 1), f z) +
      (∑ d ∈ (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d),
        ∑ z ∈ (dirSetAt n t s w d).filter (fun z => (witnesses s w z).card = 1), f z) := by
    let g : Point → ℝ := fun z => if (witnesses s w z).card = 1 then f z else 0
    have hg_nn : ∀ z, 0 ≤ g z := fun z => by
      by_cases h : (witnesses s w z).card = 1 <;> simp [g, h, hf_nn z]
    have hA : (∑ z ∈ A_sm, f z) = ∑ z ∈ A_sm, g z := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hcard := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2
      dsimp only [g]; rw [ite_eq_left hcard]
    have hb := (Finset.sum_le_sum_of_subset_of_nonneg hsm_sub fun z _ _ => hg_nn z).trans
      (sum_biUnion_le_of_nonneg _ _ g hg_nn)
    have hrewrite : (∑ d ∈ shortDirections (aStar0 n), ∑ z ∈ dirSetAt n t s w d, g z) =
        ∑ d ∈ shortDirections (aStar0 n),
          ∑ z ∈ (dirSetAt n t s w d).filter (fun z => (witnesses s w z).card = 1), f z := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_filter]
    have h1 := hA.le.trans (hb.trans hrewrite.le)
    rw [← Finset.sum_filter_add_sum_filter_not (shortDirections (aStar0 n))
      (fun d => directionSize d ≤ cutoff0)] at h1
    have hflt : (shortDirections (aStar0 n)).filter (fun d => ¬ directionSize d ≤ cutoff0) =
        (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d) := by
      ext d; simp [not_le]
    rwa [hflt] at h1
  have h_lg := activeWeight_long_le hn1 haStar_n (hshort t) hlong hDlong hw hwG hw_act
  have h_sh := activeWeight_short_le hn1 hcut_n (hshort t) hlong hG3short hwG hw_open
  have h_md := activeWeight_med_le hn1 haStar_n hs_sub (hshort t) hlong hG3 hG1b hDmed hwG hw_open
  calc
    candidateActiveWeight (sc₀ n) t s w
      = (∑ z ∈ A_sm, f z) + (∑ z ∈ A_lg, f z) := hsplit_all
    _ ≤ ((((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort)) +
          (2 * g3K * (dmedCoef * Real.log (n : ℝ)) + 30 * B0)) +
          (8 * B0 * Real.log (n : ℝ) + 8 * B0 + 1) :=
        add_le_add (hsm_le.trans (add_le_add h_sh h_md)) h_lg
    _ ≤ (2 * g3K * dmedCoef + 16 * B0) * Real.log (n : ℝ) + C_const := by
        dsimp only [C_const]
        have h8_nn : 0 ≤ 8 * B0 * Real.log (n : ℝ) :=
          mul_nonneg (mul_nonneg (by norm_num) B0_nonneg) (by linarith only [hlog_ge1])
        have hre : 2 * g3K * (dmedCoef * Real.log (n : ℝ)) =
            (2 * g3K * dmedCoef) * Real.log (n : ℝ) := by ring
        have hre2 : (2 * g3K * dmedCoef + 16 * B0) * Real.log (n : ℝ) =
            (2 * g3K * dmedCoef) * Real.log (n : ℝ) +
              8 * B0 * Real.log (n : ℝ) + 8 * B0 * Real.log (n : ℝ) := by ring
        linarith only [h8_nn, hre, hre2]
    _ ≤ (2 * g3K * dmedCoef + 16 * B0) * Real.log (n : ℝ) + 2 * Real.log (n : ℝ) :=
        add_le_add le_rfl hlog2
    _ = dBound n := by
        unfold dBound CD
        ring

/-! ### Small modular helpers for `candidateCodegreeWeight_le_qBound` -/

private theorem codegreeWeight_block_sq (n t : ℕ) (s : State) (w d : Point)
    (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival t v) (hlong : ∀ v, 0 ≤ s.longSurvival v) :
    (∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d,
      if p.1 ≠ p.2 then
        (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s p.1)) *
          (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s p.2))
      else 0) ≤
      (hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d)) ^ 2 := by
  let f : Point → ℝ := fun z => 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z)
  have hf_nn : ∀ z, 0 ≤ f z := fun z =>
    div_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort z) (hlong z)))
  have hsum1 :
      (∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d,
        if p.1 ≠ p.2 then f p.1 * f p.2 else 0) ≤
        ∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d, f p.1 * f p.2 := by
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hf_nn p.1) (hf_nn p.2)
  have hprod_eq : (∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d, f p.1 * f p.2) =
      (∑ z ∈ dirSetAt n t s w d, f z) ^ 2 := by
    rw [Finset.sum_product, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z1 _ => by rw [Finset.mul_sum]
  have hsub_hw : (∑ z ∈ dirSetAt n t s w d, f z) ≤
      hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d) := by
    unfold hittingWeight eligible
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf_nn _)
    intro z hz
    obtain ⟨hzC, _, hzdet⟩ := mem_dirSetAt.mp hz
    exact Finset.mem_inter.mpr
      ⟨hzC, Finset.mem_filter.mpr ⟨((mem_candidates_iff _ _ _ _).mp hzC).1, hzdet⟩⟩
  have hsum_nn : 0 ≤ ∑ z ∈ dirSetAt n t s w d, f z :=
    Finset.sum_nonneg fun z _ => hf_nn z
  exact hsum1.trans (hprod_eq.le.trans (pow_le_pow_left₀ hsum_nn hsub_hw 2))

private theorem codegreeWeight_short_le {n t : ℕ} (hn1 : 1 ≤ n) (hcut_n : cutoff0 ≤ n)
    {s : State} (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hG3short : G3short n t s) {w : Point} (hwG : w ∈ RawNibbleTarget.grid n)
    (hw_open : OpenFlipWitness.IsOpen (s.raw : Set Point) w) :
    (∑ d ∈ (shortDirections n).filter (fun d => directionSize d ≤ cutoff0),
      (hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d)) ^ 2) ≤
      ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 := by
  let D_short := (shortDirections n).filter (fun d => directionSize d ≤ cutoff0)
  have hDshort_sub : D_short ⊆ shortDirections cutoff0 := by
    intro d hd
    obtain ⟨hdn, hdcut⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hprim, hor⟩ := mem_shortDirections_iff.mp hdn
    exact mem_shortDirections_iff.mpr ⟨hdcut, hprim, hor⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hfl_short : g3ShortFloor n ≤ 2 * Real.exp UShort := by
    unfold g3ShortFloor g3Floor
    have hpow : (n : ℝ) ^ (-(eta0 / 4)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
    exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg zero_le_two (Real.exp_nonneg _))).trans_eq
      (mul_one _)
  have hgrid := sc₀_grid_eq n
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hterm : ∀ d ∈ D_short,
      (hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d)) ^ 2 ≤
        (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 := by
    intro d hd
    have hd_cut := hDshort_sub hd
    obtain ⟨hd_le_cut, hd_prim, hd_pos, hd_ne⟩ := shortDirection_data hd_cut
    have hcard_le1 : (lineVertices (certifiedPlan cutoff0 eta0 n).grid w d ∩ s.raw).card ≤ 1 := by
      rw [hplan_grid]
      exact lineVertices_inter_raw_card_le_one_of_isOpen hd_ne hw_open (by simp [detFromLine])
    have hcap := hittingWeight_le_of_G3short hcut_n hG3short hwG hd_cut hcard_le1
    have h1 : hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d) ≤
        g3ShortK * ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
            (certifiedPlan cutoff0 eta0 n).rectangle t) w d).card : ℝ) /
            ((certifiedPlan cutoff0 eta0 n).side : ℝ) + g3ShortFloor n := by
      rw [hgrid, ← hplan_grid]
      exact hcap
    have hdiv : ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
        (certifiedPlan cutoff0 eta0 n).rectangle t) w d).card : ℝ) /
        ((certifiedPlan cutoff0 eta0 n).side : ℝ) ≤ 2 := by
      rw [hplan_grid, hplan_side]
      have h2 := lineVertices_rect_card_div_le hn1
        ((certifiedPlan cutoff0 eta0 n).rectangle t) (w := w) hd_prim hd_pos
        (hd_le_cut.trans hcut_n)
      have ha1 : (1 : ℝ) ≤ directionSize d := by exact_mod_cast hd_pos
      exact h2.trans (div_le_self (by norm_num) ha1)
    have h2 := mul_le_mul_of_nonneg_left hdiv g3ShortK_nonneg
    rw [mul_div_assoc] at h1
    have hhw : hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d) ≤
        2 * g3ShortK + 2 * Real.exp UShort := by
      linarith only [h1, h2, hfl_short]
    have hhw_nn : 0 ≤ hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d) := by
      unfold hittingWeight
      exact Finset.sum_nonneg fun z _ => div_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort z) (hlong z)))
    exact pow_le_pow_left₀ hhw_nn hhw 2
  calc
    (∑ d ∈ D_short, _) ≤ ∑ _d ∈ D_short, (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 :=
      Finset.sum_le_sum hterm
    _ = (D_short.card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hDshort_sub)
          (sq_nonneg _)

private theorem codegreeWeight_med_le {n t : ℕ} (hn1 : 1 ≤ n)
    (hcut : cutoff0 ≤ aStar0 n) (haStar_n : aStar0 n ≤ n)
    {s : State} (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hG3 : G3 n t s) {w : Point} (hwG : w ∈ RawNibbleTarget.grid n)
    (hw_open : OpenFlipWitness.IsOpen (s.raw : Set Point) w) :
    (∑ d ∈ (shortDirections n).filter (fun d => cutoff0 < directionSize d ∧ directionSize d ≤ aStar0 n),
      (hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d)) ^ 2) ≤
      32 * g3K ^ 2 * (1 + Real.log (n : ℝ)) + 32 := by
  let D_med := (shortDirections n).filter (fun d => cutoff0 < directionSize d ∧ directionSize d ≤ aStar0 n)
  let D_med' := (shortDirections (aStar0 n)).filter (fun d => cutoff0 < directionSize d)
  have hDmed_sub : D_med ⊆ D_med' := by
    intro d hd
    obtain ⟨hdn, hcutd, hle⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hprim, hor⟩ := mem_shortDirections_iff.mp hdn
    exact Finset.mem_filter.mpr ⟨mem_shortDirections_iff.mpr ⟨hle, hprim, hor⟩, hcutd⟩
  have hgrid := sc₀_grid_eq n
  have hplan_grid := certifiedPlan_grid_eq n
  have hplan_side := certifiedPlan_side_eq n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (eta0 / 4) :=
    Real.one_le_rpow hnR (by norm_num [eta0])
  have haStar_ub : (aStar0 n : ℝ) ≤ 2 * (n : ℝ) ^ (eta0 / 4) := by
    have hceil : (aStar0 n : ℝ) < (n : ℝ) ^ (eta0 / 4) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hceil, hpow1]
  have hterm : ∀ d ∈ D_med,
      (hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d)) ^ 2 ≤
        8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2 + 2 * (g3Floor n) ^ 2 := by
    intro d hd
    have hd_med := hDmed_sub hd
    obtain ⟨hd_le_a, hd_prim, hd_pos, hd_ne⟩ :=
      shortDirection_data (Finset.mem_filter.mp hd_med).1
    have hcard_le1 : (lineVertices (certifiedPlan cutoff0 eta0 n).grid w d ∩ s.raw).card ≤ 1 := by
      rw [hplan_grid]
      exact lineVertices_inter_raw_card_le_one_of_isOpen hd_ne hw_open (by simp [detFromLine])
    have hcap := hG3 w hwG d hd_med hcard_le1
    have h1 : hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d) ≤
        g3K * ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
            (certifiedPlan cutoff0 eta0 n).rectangle t) w d).card : ℝ) /
            ((certifiedPlan cutoff0 eta0 n).side : ℝ) + g3Floor n := by
      rw [hgrid, ← hplan_grid]
      exact hcap
    have hdiv : ((lineVertices ((certifiedPlan cutoff0 eta0 n).grid ∩
        (certifiedPlan cutoff0 eta0 n).rectangle t) w d).card : ℝ) /
        ((certifiedPlan cutoff0 eta0 n).side : ℝ) ≤ 2 / (directionSize d : ℝ) := by
      rw [hplan_grid, hplan_side]
      exact lineVertices_rect_card_div_le hn1 ((certifiedPlan cutoff0 eta0 n).rectangle t)
        (w := w) hd_prim hd_pos (hd_le_a.trans haStar_n)
    rw [mul_div_assoc] at h1
    have h2 := mul_le_mul_of_nonneg_left hdiv g3K_nonneg
    have h2eq : g3K * (2 / (directionSize d : ℝ)) = 2 * g3K / (directionSize d : ℝ) := by ring
    have hhw : hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d) ≤
        2 * g3K / (directionSize d : ℝ) + g3Floor n := by
      linarith only [h1, h2, h2eq]
    have hhw_nn : 0 ≤ hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d) := by
      unfold hittingWeight
      exact Finset.sum_nonneg fun z _ => div_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort z) (hlong z)))
    have h2ab : 0 ≤ (2 * g3K / (directionSize d : ℝ) - g3Floor n) ^ 2 := sq_nonneg _
    have hid : (2 * g3K / (directionSize d : ℝ) + g3Floor n) ^ 2 +
        (2 * g3K / (directionSize d : ℝ) - g3Floor n) ^ 2 =
        8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2 + 2 * (g3Floor n) ^ 2 := by ring
    exact (pow_le_pow_left₀ hhw_nn hhw 2).trans (by linarith only [h2ab, hid])
  have hsplit_shells :
      (∑ d ∈ D_med, (hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d)) ^ 2) ≤
        (∑ d ∈ D_med', 8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2) +
          (∑ _d ∈ D_med', 2 * (g3Floor n) ^ 2) := by
    calc
      (∑ d ∈ D_med, _) ≤ ∑ d ∈ D_med,
          (8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2 + 2 * (g3Floor n) ^ 2) :=
        Finset.sum_le_sum hterm
      _ ≤ ∑ d ∈ D_med',
          (8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2 + 2 * (g3Floor n) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hDmed_sub fun _ _ _ => by positivity
      _ = _ := Finset.sum_add_distrib
  have hmain_med :
      (∑ d ∈ D_med', 8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2) ≤
        32 * g3K ^ 2 * (1 + Real.log (n : ℝ)) := by
    calc
      (∑ d ∈ D_med', 8 * g3K ^ 2 / (directionSize d : ℝ) ^ 2)
        ≤ ∑ a ∈ Finset.Icc (cutoff0 + 1) (aStar0 n),
            (4 * (a : ℝ)) * (8 * g3K ^ 2 / (a : ℝ) ^ 2) :=
          medium_direction_sum_le cutoff0 (aStar0 n) (fun a => 8 * g3K ^ 2 / (a : ℝ) ^ 2)
            (fun _ _ => by positivity)
      _ = ∑ a ∈ Finset.Icc (cutoff0 + 1) (aStar0 n), 32 * g3K ^ 2 * (1 / (a : ℝ)) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha0 : (0 : ℝ) < a := by
            exact_mod_cast lt_of_lt_of_le (Nat.zero_lt_succ cutoff0) (Finset.mem_Icc.mp ha).1
          field_simp [ha0.ne']
          ring
      _ = 32 * g3K ^ 2 * ∑ a ∈ Finset.Icc (cutoff0 + 1) (aStar0 n), (1 / (a : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 32 * g3K ^ 2 * (1 + Real.log (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have heq : Finset.Icc (cutoff0 + 1) (aStar0 n) = Finset.Ioc cutoff0 (aStar0 n) := by
            ext a; simp [Finset.mem_Icc, Finset.mem_Ioc]
          rw [heq]
          exact (sum_Ioc_inv_le_one_add_log (by norm_num [cutoff0]) hcut).trans
            (add_le_add le_rfl (Real.log_le_log (by
              exact_mod_cast lt_of_lt_of_le (by norm_num [cutoff0] : 0 < cutoff0) hcut)
              (by exact_mod_cast haStar_n)))
  have hfl_med : (∑ _d ∈ D_med', 2 * (g3Floor n) ^ 2) ≤ 32 := by
    have hshell := medium_direction_sum_le cutoff0 (aStar0 n)
      (fun _ => 2 * (g3Floor n) ^ 2) (fun _ _ => by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at hshell
    have hsum_a :
        (∑ a ∈ Finset.Icc (cutoff0 + 1) (aStar0 n), (4 * (a : ℝ)) * (2 * (g3Floor n) ^ 2)) ≤
          ((aStar0 n : ℝ) * 4 * (aStar0 n : ℝ)) * (2 * (g3Floor n) ^ 2) := by
      calc
        _ ≤ ∑ _a ∈ Finset.Icc (cutoff0 + 1) (aStar0 n),
              (4 * (aStar0 n : ℝ)) * (2 * (g3Floor n) ^ 2) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hle : (a : ℝ) ≤ (aStar0 n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).2
            gcongr
        _ = ((Finset.Icc (cutoff0 + 1) (aStar0 n)).card : ℝ) *
              ((4 * (aStar0 n : ℝ)) * (2 * (g3Floor n) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (aStar0 n : ℝ) * ((4 * (aStar0 n : ℝ)) * (2 * (g3Floor n) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (show (Finset.Icc (cutoff0 + 1) (aStar0 n)).card ≤ aStar0 n by
              rw [Nat.card_Icc]; omega)
        _ = _ := by ring
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hmul : (aStar0 n : ℝ) * g3Floor n ≤ 2 := by
      unfold g3Floor
      calc
        (aStar0 n : ℝ) * (n : ℝ) ^ (-(eta0 / 4))
          ≤ (2 * (n : ℝ) ^ (eta0 / 4)) * (n : ℝ) ^ (-(eta0 / 4)) :=
            mul_le_mul_of_nonneg_right haStar_ub (Real.rpow_nonneg hn_pos.le _)
        _ = 2 * ((n : ℝ) ^ (eta0 / 4) * (n : ℝ) ^ (-(eta0 / 4))) := by ring
        _ = 2 := by rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hsq' : ((aStar0 n : ℝ) * g3Floor n) ^ 2 ≤ 4 := by
      have hpow := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (g3Floor_nonneg n)) hmul 2
      norm_num at hpow ⊢
      exact hpow
    have hprod : ((aStar0 n : ℝ) * 4 * (aStar0 n : ℝ)) * (2 * (g3Floor n) ^ 2) ≤ 32 := by
      calc
        ((aStar0 n : ℝ) * 4 * (aStar0 n : ℝ)) * (2 * (g3Floor n) ^ 2)
          = 8 * ((aStar0 n : ℝ) * g3Floor n) ^ 2 := by ring
        _ ≤ 8 * 4 := mul_le_mul_of_nonneg_left hsq' (by norm_num)
        _ = 32 := by norm_num
    calc
      (∑ _d ∈ D_med', 2 * (g3Floor n) ^ 2)
        = (D_med'.card : ℝ) * (2 * (g3Floor n) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := hshell
      _ ≤ _ := hsum_a
      _ ≤ 32 := hprod
  linarith only [hsplit_shells, hmain_med, hfl_med]

private theorem long_pairs_le_twoHorizonLongWeight (plan : Plan) (A t : ℕ) (s : State)
    (w : Point) (hshort : ∀ v, 0 ≤ (schedule plan).shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v) :
    (∑ d ∈ (shortDirections plan.side).filter (fun d => A < directionSize d),
      ∑ p ∈ lineSupport (candidates (schedule plan) t s) w d ×ˢ
          lineSupport (candidates (schedule plan) t s) w d,
        if p.1 ≠ p.2 then
          (1 / (((schedule plan).side : ℝ) * compensator (schedule plan) t s p.1)) *
            (1 / (((schedule plan).side : ℝ) * compensator (schedule plan) t s p.2))
        else 0) ≤
      twoHorizonLongWeight plan A t t t s w t t := by
  let f : Point → ℝ := fun z =>
    1 / (((schedule plan).side : ℝ) * compensator (schedule plan) t s z)
  have hf_nn : ∀ z, 0 ≤ f z := fun z =>
    div_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort z) (hlong z)))
  rw [twoHorizonLongWeight_first_terminal plan A t t s w t t]
  refine Finset.sum_le_sum fun d _ => ?_
  let S := (roundLinePairs plan w d t t).filter (fun p =>
    OpenFlipWitness.IsOpen (s.raw : Set Point) p.1 ∧
      OpenFlipWitness.IsOpen (s.raw : Set Point) p.2)
  have hsub : (lineSupport (candidates (schedule plan) t s) w d ×ˢ
      lineSupport (candidates (schedule plan) t s) w d).filter (fun p => p.1 ≠ p.2) ⊆ S := by
    intro p hp
    obtain ⟨hpP, hp12⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
    obtain ⟨hp1E, hp1det⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hp1w, hp1C⟩ := Finset.mem_erase.mp hp1E
    obtain ⟨hp2E, hp2det⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hp2w, hp2C⟩ := Finset.mem_erase.mp hp2E
    obtain ⟨hp1G, hp1R, hp1O⟩ := (mem_candidates_iff (schedule plan) t s p.1).mp hp1C
    obtain ⟨hp2G, hp2R, hp2O⟩ := (mem_candidates_iff (schedule plan) t s p.2).mp hp2C
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
      ⟨hp1w, hp2w, hp12⟩⟩, ⟨hp1O, hp2O⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hp1G, hp1R⟩, hp1det⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hp2G, hp2R⟩, hp2det⟩
  have hrewrite :
      (∑ p ∈ lineSupport (candidates (schedule plan) t s) w d ×ˢ
          lineSupport (candidates (schedule plan) t s) w d,
        if p.1 ≠ p.2 then f p.1 * f p.2 else 0) =
        ∑ p ∈ (lineSupport (candidates (schedule plan) t s) w d ×ˢ
            lineSupport (candidates (schedule plan) t s) w d).filter (fun p => p.1 ≠ p.2),
          f p.1 * f p.2 := by
    rw [Finset.sum_filter]
  have hrhs :
      (∑ p ∈ S,
        vertexHarmonic plan s.raw t t p.2 /
          ((plan.side : ℝ) ^ 2 * compensator (schedule plan) t s p.1 *
            compensator (schedule plan) t s p.2)) =
        ∑ p ∈ S, f p.1 * f p.2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpO := (Finset.mem_filter.mp hp).2.2
    rw [vertexHarmonic_terminal plan s.raw t p.2 hpO]
    change 1 / ((plan.side : ℝ) ^ 2 * compensator (schedule plan) t s p.1 *
        compensator (schedule plan) t s p.2) =
      (1 / ((plan.side : ℝ) * compensator (schedule plan) t s p.1)) *
        (1 / ((plan.side : ℝ) * compensator (schedule plan) t s p.2))
    ring
  change (∑ p ∈ lineSupport (candidates (schedule plan) t s) w d ×ˢ
      lineSupport (candidates (schedule plan) t s) w d,
    if p.1 ≠ p.2 then f p.1 * f p.2 else 0) ≤ _
  rw [hrewrite, hrhs]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
    mul_nonneg (hf_nn p.1) (hf_nn p.2)

private theorem codegreeWeight_long_le {n t : ℕ} (hn1 : 1 ≤ n)
    (haStar_n : aStar0 n ≤ n) (htR : t < R₀ n)
    {s : State} (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hQlong : Qlong n t s) {w : Point}
    (hwG : w ∈ RawNibbleTarget.grid n) (hw_act : w ∈ activeVertices n t) :
    (∑ d ∈ (shortDirections n).filter (fun d => aStar0 n < directionSize d),
      ∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d,
        if p.1 ≠ p.2 then
          (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s p.1)) *
            (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s p.2))
        else 0) ≤
      4 * (1 + Real.log (n : ℝ)) + 1 := by
  have hplan_side := certifiedPlan_side_eq n
  have hsc_eq : sc₀ n = schedule (certifiedPlan cutoff0 eta0 n) := (schedule_certifiedPlan_eq n).symm
  have hshort' : ∀ v, 0 ≤ (schedule (certifiedPlan cutoff0 eta0 n)).shortSurvival t v := by
    rw [← hsc_eq]; exact hshort
  have hlong_sum :
      (∑ d ∈ (shortDirections n).filter (fun d => aStar0 n < directionSize d),
        ∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d,
          if p.1 ≠ p.2 then
            (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s p.1)) *
              (1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s p.2))
          else 0) ≤
        twoHorizonLongWeight (certifiedPlan cutoff0 eta0 n) (aStar0 n) t t t s w t t := by
    have hbase := long_pairs_le_twoHorizonLongWeight (certifiedPlan cutoff0 eta0 n)
      (aStar0 n) t s w hshort' hlong
    refine le_trans (le_of_eq ?_) hbase
    unfold dirSetAt
    rw [← hsc_eq]
    nth_rw 1 [hplan_side]
  have hq_diff := (abs_sub_le_iff.mp (hQlong w hw_act t t t le_rfl le_rfl le_rfl htR htR htR)).1
  have hdisc := discreteLongPairWeight_le hn1 haStar_n hwG (t := t)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have herr_qlong : (n : ℝ) ^ (-(eta0 / 18)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num [eta0])
  linarith only [hlong_sum, hq_diff, hdisc, herr_qlong]

private theorem candidateCodegreeWeight_le_qBound :
    ∀ᶠ n in atTop, ∀ t < R₀ n, ∀ s,
      Reachable (sc₀ n) t 0 initial s →
      G3short n t s → G3 n t s → Qlong n t s →
      ∀ w ∈ candidates (sc₀ n) t s, candidateCodegreeWeight (sc₀ n) t s w ≤ qBound n := by
  let C_const : ℝ :=
    ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 +
      32 + 1
  have hlog_lim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hconst_le_2log : ∀ᶠ n : ℕ in atTop, C_const ≤ 2 * (1 + Real.log (n : ℝ)) := by
    filter_upwards [tendsto_atTop.mp hlog_lim (C_const / 2)] with n hn
    linarith only [hn]
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_cutoff0_le_aStar0,
    certifiedSchedule_setup cutoff0 eta0, hconst_le_2log] with
    n hn3 hcut hsetup hlog2
  obtain ⟨_, _, _, hshort⟩ := hsetup
  have hn1 : 1 ≤ n := by omega
  have haStar_n : aStar0 n ≤ n := aStar0_le_side hn1
  have hcut_n : cutoff0 ≤ n := hcut.trans haStar_n
  have hgrid := sc₀_grid_eq n
  have h1log_nn : 0 ≤ 1 + Real.log (n : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn1)
    linarith only [this]
  intro t htR s hreach hG3short hG3 hQlong w hw
  have hlong := reachable_longSurvival_nonneg (sc₀ n) t 0 initial s hreach (fun _ => zero_le_one)
  have hw_cand := (mem_candidates_iff (sc₀ n) t s w).mp hw
  have hwG : w ∈ RawNibbleTarget.grid n := hgrid ▸ hw_cand.1
  have hw_act : w ∈ activeVertices n t := rectangle_subset_activeVertices n t hw_cand.2.1
  have hw_open := hw_cand.2.2
  let f : Point → ℝ := fun z => 1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z)
  have hf_nn : ∀ z, 0 ≤ f z := fun z =>
    div_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort t z) (hlong z)))
  let P_fun : Point × Point → ℝ := fun p => if p.1 ≠ p.2 then f p.1 * f p.2 else 0
  have hP_nn : ∀ p, 0 ≤ P_fun p := fun p => by
    by_cases h : p.1 = p.2
    · simp [P_fun, h]
    · dsimp only [P_fun]; rw [ite_eq_left h]; exact mul_nonneg (hf_nn p.1) (hf_nn p.2)
  have hpair_eq : candidateCodegreeWeight (sc₀ n) t s w = ∑ p ∈ pairSetAt n t s w, P_fun p := by
    rw [candidateCodegreeWeight_eq_sum_pairSetAt]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne : p.1 ≠ p.2 := (mem_pairSetAt.mp hp).2.2.2.1
    dsimp only [P_fun]; rw [ite_eq_left hne]
  have hbi : candidateCodegreeWeight (sc₀ n) t s w ≤
      ∑ d ∈ shortDirections n, ∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d, P_fun p := by
    rw [hpair_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (pairSetAt_subset_biUnion hw)
      fun _ _ _ => hP_nn _).trans (sum_biUnion_le_of_nonneg _ _ P_fun hP_nn)
  let D_sm := (shortDirections n).filter (fun d => directionSize d ≤ aStar0 n)
  let D_lg := (shortDirections n).filter (fun d => aStar0 n < directionSize d)
  let D_short := (shortDirections n).filter (fun d => directionSize d ≤ cutoff0)
  let D_med := (shortDirections n).filter (fun d => cutoff0 < directionSize d ∧ directionSize d ≤ aStar0 n)
  have hsplit_main :
      (∑ d ∈ shortDirections n, ∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d, P_fun p) =
      (∑ d ∈ D_short, ∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d, P_fun p) +
      (∑ d ∈ D_med, ∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d, P_fun p) +
      (∑ d ∈ D_lg, ∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d, P_fun p) := by
    rw [← Finset.sum_filter_add_sum_filter_not (shortDirections n) (fun d => directionSize d ≤ aStar0 n)]
    have hDlg : (shortDirections n).filter (fun d => ¬ directionSize d ≤ aStar0 n) = D_lg := by
      ext d; simp [D_lg, not_le]
    rw [hDlg]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not D_sm (fun d => directionSize d ≤ cutoff0)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d; simp only [D_sm, D_short, Finset.mem_filter]
      exact ⟨fun ⟨⟨h, _⟩, h2⟩ => ⟨h, h2⟩, fun ⟨h, h2⟩ => ⟨⟨h, h2.trans hcut⟩, h2⟩⟩
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d; simp only [D_sm, D_med, Finset.mem_filter, not_le]; tauto
  have h_sh : (∑ d ∈ D_short, ∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d, P_fun p) ≤
      ((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) ^ 2 :=
    (Finset.sum_le_sum fun d _ => codegreeWeight_block_sq n t s w d (hshort t) hlong).trans
      (codegreeWeight_short_le hn1 hcut_n (hshort t) hlong hG3short hwG hw_open)
  have h_md : (∑ d ∈ D_med, ∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d, P_fun p) ≤
      32 * g3K ^ 2 * (1 + Real.log (n : ℝ)) + 32 :=
    (Finset.sum_le_sum fun d _ => codegreeWeight_block_sq n t s w d (hshort t) hlong).trans
      (codegreeWeight_med_le hn1 hcut haStar_n (hshort t) hlong hG3 hwG hw_open)
  have h_lg := codegreeWeight_long_le hn1 haStar_n htR (hshort t) hlong hQlong hwG hw_act
  have h12 : 4 * (1 + Real.log (n : ℝ)) ≤ 16 * (1 + Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_right (by norm_num) h1log_nn
  calc
    candidateCodegreeWeight (sc₀ n) t s w
      ≤ (∑ d ∈ D_short, ∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d, P_fun p) +
        (∑ d ∈ D_med, ∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d, P_fun p) +
        (∑ d ∈ D_lg, ∑ p ∈ dirSetAt n t s w d ×ˢ dirSetAt n t s w d, P_fun p) := by
          rw [← hsplit_main]; exact hbi
    _ ≤ (((shortDirections cutoff0).card : ℝ) * (2 * g3ShortK + 2 * Real.exp UShort) ^ 2) +
          (32 * g3K ^ 2 * (1 + Real.log (n : ℝ)) + 32) +
          (4 * (1 + Real.log (n : ℝ)) + 1) :=
        add_le_add (add_le_add h_sh h_md) h_lg
    _ = (32 * g3K ^ 2) * (1 + Real.log (n : ℝ)) + 4 * (1 + Real.log (n : ℝ)) + C_const := by
        dsimp only [C_const]; ring
    _ ≤ (32 * g3K ^ 2) * (1 + Real.log (n : ℝ)) + 4 * (1 + Real.log (n : ℝ)) +
          2 * (1 + Real.log (n : ℝ)) := add_le_add le_rfl hlog2
    _ ≤ (32 * g3K ^ 2 + 16 + 2) * (1 + Real.log (n : ℝ)) := by
        linarith only [h12]
    _ = qBound n := by unfold qBound CQ; ring

/-! ### Top-level deterministic reduction for `Comp.p1` -/

/-- **Deterministic reduction of `Comp.p1`.** On any reachable state of a
certified round `t < R₀ n`, the six components `(G3short, G3, G1b, Dmed, Dlong, Qlong)`
imply `P1 n t s`. -/
theorem P1_of_components :
    ∀ᶠ n in atTop, ∀ t < R₀ n, ∀ s,
      Reachable (sc₀ n) t 0 initial s →
      G3short n t s → G3 n t s → G1b n t s → Dmed n t s → Dlong n t s → Qlong n t s →
      P1 n t s := by
  filter_upwards [candidateActiveWeight_le_dBound, candidateCodegreeWeight_le_qBound]
    with n hact hcod t ht s hreach hG3s hG3 hG1b hDmed hDlong hQlong
  exact ⟨hact t ht s hreach hG3s hG3 hG1b hDmed hDlong,
    hcod t ht s hreach hG3s hG3 hQlong⟩

private theorem stoppedFailureMass_le_six (sc : Schedule)
    (P Q Q1 Q2 Q3 Q4 Q5 Q6 : ℕ → State → Prop) (t : ℕ)
    (hinc : ∀ r, 0 ≤ sc.increment r) (hshort : ∀ r v, 0 ≤ sc.shortSurvival r v)
    (himpl : ∀ out, Reachable sc (t + 1) 0 initial out →
      GoodPrefix sc P t out →
      Q1 (t + 1) out → Q2 (t + 1) out → Q3 (t + 1) out →
      Q4 (t + 1) out → Q5 (t + 1) out → Q6 (t + 1) out → Q (t + 1) out) :
    stoppedFailureMass sc P Q t ≤
      stoppedFailureMass sc P Q1 t + stoppedFailureMass sc P Q2 t +
      stoppedFailureMass sc P Q3 t + stoppedFailureMass sc P Q4 t +
      stoppedFailureMass sc P Q5 t + stoppedFailureMass sc P Q6 t := by
  let f (R : ℕ → State → Prop) (out : State) : ℝ :=
    if GoodPrefix sc P t out ∧ ¬ R (t + 1) out then 1 else 0
  have hf_nn : ∀ R out, 0 ≤ f R out := fun R out => by dsimp [f]; split_ifs <;> norm_num
  have hpoint : ∀ out : State, Reachable sc (t + 1) 0 initial out →
      f Q out ≤ f Q1 out + f Q2 out + f Q3 out + f Q4 out + f Q5 out + f Q6 out := by
    intro out hreach
    have h1 := hf_nn Q1 out; have h2 := hf_nn Q2 out; have h3 := hf_nn Q3 out
    have h4 := hf_nn Q4 out; have h5 := hf_nn Q5 out; have h6 := hf_nn Q6 out
    by_cases hq : GoodPrefix sc P t out ∧ ¬ Q (t + 1) out
    · dsimp only [f] at h1 h2 h3 h4 h5 h6 ⊢
      rw [ite_eq_left hq]
      by_contra hlt
      push Not at hlt
      have hq1 : Q1 (t + 1) out := by
        by_contra h
        have hv : f Q1 out = 1 := by dsimp only [f]; exact ite_eq_left ⟨hq.1, h⟩
        dsimp only [f] at hv hlt; linarith only [hlt, hv, h1, h2, h3, h4, h5, h6]
      have hq2 : Q2 (t + 1) out := by
        by_contra h
        have hv : f Q2 out = 1 := by dsimp only [f]; exact ite_eq_left ⟨hq.1, h⟩
        dsimp only [f] at hv hlt; linarith only [hlt, hv, h1, h2, h3, h4, h5, h6]
      have hq3 : Q3 (t + 1) out := by
        by_contra h
        have hv : f Q3 out = 1 := by dsimp only [f]; exact ite_eq_left ⟨hq.1, h⟩
        dsimp only [f] at hv hlt; linarith only [hlt, hv, h1, h2, h3, h4, h5, h6]
      have hq4 : Q4 (t + 1) out := by
        by_contra h
        have hv : f Q4 out = 1 := by dsimp only [f]; exact ite_eq_left ⟨hq.1, h⟩
        dsimp only [f] at hv hlt; linarith only [hlt, hv, h1, h2, h3, h4, h5, h6]
      have hq5 : Q5 (t + 1) out := by
        by_contra h
        have hv : f Q5 out = 1 := by dsimp only [f]; exact ite_eq_left ⟨hq.1, h⟩
        dsimp only [f] at hv hlt; linarith only [hlt, hv, h1, h2, h3, h4, h5, h6]
      have hq6 : Q6 (t + 1) out := by
        by_contra h
        have hv : f Q6 out = 1 := by dsimp only [f]; exact ite_eq_left ⟨hq.1, h⟩
        dsimp only [f] at hv hlt; linarith only [hlt, hv, h1, h2, h3, h4, h5, h6]
      exact hq.2 (himpl out hreach hq.1 hq1 hq2 hq3 hq4 hq5 hq6)
    · dsimp only [f]
      rw [ite_eq_right hq]
      linarith only [h1, h2, h3, h4, h5, h6]
  have hexp_le := expectationFrom_le_of_reachable sc _ _ (t + 1) 0 initial
    (fun r _ _ => hinc r) (fun r _ _ => hshort r) (fun _ => zero_le_one) hpoint
  unfold stoppedFailureMass
  change expectationFrom sc (f Q) (t + 1) 0 initial ≤
    expectationFrom sc (f Q1) (t + 1) 0 initial +
    expectationFrom sc (f Q2) (t + 1) 0 initial +
    expectationFrom sc (f Q3) (t + 1) 0 initial +
    expectationFrom sc (f Q4) (t + 1) 0 initial +
    expectationFrom sc (f Q5) (t + 1) 0 initial +
    expectationFrom sc (f Q6) (t + 1) 0 initial
  refine hexp_le.trans_eq ?_
  repeat rw [SubPoissonMomentClosures.expectationFrom_add]

/-- **Component-mass reduction for `Comp.p1`.** At every certified round `t < R₀ n`,
the first-failure mass of `Comp.p1` is bounded by the sum of the first-failure
masses of `{g3short, g3, g1b, dmed, dlong, qlong}` at the same round. -/
theorem p1_componentMass_le :
    ∀ᶠ n in atTop, ∀ t < R₀ n,
      componentMass compSet (compPred n) n t Comp.p1 ≤
        componentMass compSet (compPred n) n t Comp.g3short +
        componentMass compSet (compPred n) n t Comp.g3 +
        componentMass compSet (compPred n) n t Comp.g1b +
        componentMass compSet (compPred n) n t Comp.dmed +
        componentMass compSet (compPred n) n t Comp.dlong +
        componentMass compSet (compPred n) n t Comp.qlong := by
  filter_upwards [P1_of_components, certifiedSchedule_setup cutoff0 eta0]
    with n hP1 hsetup t ht
  obtain ⟨_, _, hinc, hshort⟩ := hsetup
  have hcomp_p1 : componentMass compSet (compPred n) n t Comp.p1 =
      stoppedFailureMass (sc₀ n) (P n) (P1 n) t := by
    unfold componentMass P compPred; rfl
  have hcomp_g3s : componentMass compSet (compPred n) n t Comp.g3short =
      stoppedFailureMass (sc₀ n) (P n) (G3short n) t := by
    unfold componentMass P compPred; rfl
  have hcomp_g3 : componentMass compSet (compPred n) n t Comp.g3 =
      stoppedFailureMass (sc₀ n) (P n) (G3 n) t := by
    unfold componentMass P compPred; rfl
  have hcomp_g1b : componentMass compSet (compPred n) n t Comp.g1b =
      stoppedFailureMass (sc₀ n) (P n) (G1b n) t := by
    unfold componentMass P compPred; rfl
  have hcomp_dmed : componentMass compSet (compPred n) n t Comp.dmed =
      stoppedFailureMass (sc₀ n) (P n) (Dmed n) t := by
    unfold componentMass P compPred; rfl
  have hcomp_dlong : componentMass compSet (compPred n) n t Comp.dlong =
      stoppedFailureMass (sc₀ n) (P n) (Dlong n) t := by
    unfold componentMass P compPred; rfl
  have hcomp_qlong : componentMass compSet (compPred n) n t Comp.qlong =
      stoppedFailureMass (sc₀ n) (P n) (Qlong n) t := by
    unfold componentMass P compPred; rfl
  rw [hcomp_p1, hcomp_g3s, hcomp_g3, hcomp_g1b, hcomp_dmed, hcomp_dlong, hcomp_qlong]
  refine stoppedFailureMass_le_six (sc₀ n) (P n) (P1 n) (G3short n) (G3 n)
    (G1b n) (Dmed n) (Dlong n) (Qlong n) t hinc hshort ?_
  intro out hreach _ hg3s hg3 hg1b hdmed hdlong hqlong
  by_cases hsucc : t + 1 < R₀ n
  · exact hP1 (t + 1) hsucc out hreach hg3s hg3 hg1b hdmed hdlong hqlong
  · have hempty : (sc₀ n).rectangle (t + 1) = ∅ :=
      certifiedSchedule_rectangle_eq_empty_of_rounds_le n (t + 1) (not_lt.mp hsucc)
    constructor <;> intro w hw <;>
      exact absurd (hempty ▸ ((mem_candidates_iff (sc₀ n) (t + 1) out w).mp hw).2.1)
        (Finset.notMem_empty w)

end NibbleP1Closure
