import NibbleCertifiedActiveCountClosure

/-! **Step 3, `Comp.p1` infrastructure.** Direction grouping of the two §4.6
conflict weights at an arbitrary round `(t, s)`, generalising
`NibbleRound0Codegree` (which is hard-coded to round 0).

`candidateActiveWeight` / `candidateCodegreeWeight` are sums over
`candidates (sc₀ n) t s`. Every partner `z ≠ w` of `w` lies on a unique primitive
line through `w`; `NibbleRound0Codegree.canonical_dir_of_pair` supplies one
representative direction `d ∈ shortDirections (directionSize (normalizedDirection w z))`
with `detFromLine w d z = 0` and `directionSize d = directionSize (normalizedDirection w z)`.
Since `directionSize (normalizedDirection w z) < n` for grid points, `d` lifts to
`shortDirections n`. Hence both weights are bounded by sums over `shortDirections n`
of per-direction blocks, and each block is a `hittingWeight` on a `lineSupport`.

The sharp per-block cardinality `|S_d| · directionSize d < n` of
`NibbleRound0Codegree.dirSet_card_mul_directionSize_lt` is re-proved here for
arbitrary `(t, s)`; the proof is literally the same four lines. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open CertificateLeafPartition CertificateRectangleSchedule NibblePlanBounds
open NibbleGammaEventOne NibbleGammaSystem NibbleMedInputs NibbleClosuresG2Conflict
open NibbleConcreteEventOneClosure NibbleConcreteG2Closure NibbleG4FirstFailure
open NibbleFirstFailureUnion NibbleAggregateClosure NibbleAggregatePlanClosure
open NibbleReachableExpectation NibbleAsymptoticRates NibbleReplayHistory
open NibbleG1aEventOne NibbleG1G2OverlapClosure NibbleRound0Codegree
open PrimitiveLineDivisors PrimitiveLineHitting PrimitiveLineHarmonic SubPoissonDominance Filter
open NibbleMedDirectionBudget GridCodegreeGrouping
open NibbleCertifiedActiveCountClosure NibbleRectanglePlan NibblePlanSubdivision
open scoped BigOperators Classical Topology

namespace NibbleP1DirectionSplit

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

attribute [local irreducible] certifiedSchedule
attribute [local irreducible] orderedPieces fullLeaves StaticDensityCertificate.matrix
attribute [local irreducible] stages subdividedStages shortDirections certifiedStages

private theorem sc₀_grid_eq (n : ℕ) : (sc₀ n).grid = RawNibbleTarget.grid n := by
  have h : ∀ (st : List NibblePlanSubdivision.Stage) (c : ℕ) (η : ℝ) (m : ℕ),
      (subdividedSchedule st c η m).grid = RawNibbleTarget.grid m := fun _ _ _ _ => rfl
  dsimp only [sc₀]
  rw [certifiedSchedule, NibbleRectanglePlan.rectangleSchedule]
  exact h _ cutoff0 eta0 n

/-! ### The candidate set on one line -/

/-- The candidates of round `(t, s)` on the line through `w` in direction `d`,
`w` excluded. This is `NibbleRound0Codegree.dirSet` at an arbitrary round. -/
noncomputable def dirSetAt (n t : ℕ) (s : State) (w d : Point) : Finset Point :=
  lineSupport (candidates (sc₀ n) t s) w d

theorem mem_dirSetAt {n t : ℕ} {s : State} {w d z : Point} :
    z ∈ dirSetAt n t s w d ↔
      z ∈ candidates (sc₀ n) t s ∧ z ≠ w ∧ detFromLine w d z = 0 := by
  simp [dirSetAt, lineSupport, lineVertices]
  tauto

theorem dirSetAt_subset_candidates {n t : ℕ} (s : State) (w d : Point) :
    dirSetAt n t s w d ⊆ candidates (sc₀ n) t s :=
  fun _ hz => ((mem_dirSetAt.mp hz).1)

theorem dirSetAt_subset_grid {n t : ℕ} (s : State) (w d : Point) :
    dirSetAt n t s w d ⊆ (sc₀ n).grid :=
  fun _ hz => ((mem_candidates_iff _ _ _ _).mp (mem_dirSetAt.mp hz).1).1

/-- **Sharp per-block cardinality at an arbitrary round.** Same argument as
`NibbleRound0Codegree.dirSet_card_mul_directionSize_lt`: adding `w` back removes
the `+ 1` of `line_grid_card_mul_step_lt`. -/
theorem dirSetAt_card_mul_directionSize_lt {n t : ℕ} {s : State} (w d : Point)
    (hw : w ∈ candidates (sc₀ n) t s)
    (hd : Int.gcd d.1 d.2 = 1) (ha : 0 < directionSize d) :
    (dirSetAt n t s w d).card * directionSize d < n := by
  let S := dirSetAt n t s w d
  have hGrid : ∀ z ∈ (sc₀ n).grid, inGrid n z := fun z hz =>
    (RawNibbleTarget.mem_grid_iff n z).mp (sc₀_grid_eq n ▸ hz)
  have hwNot : w ∉ S := by
    intro hwS
    exact (mem_dirSetAt.mp hwS).2.1 rfl
  have hstep : PrimitiveLineHarmonic.step d = (directionSize d : ℤ) := by
    simp [PrimitiveLineHarmonic.step, directionSize, Nat.cast_max]
  have hcard := PrimitiveLineHitting.line_grid_card_mul_step_lt w d n (insert w S) hd
    (by rw [hstep]; exact_mod_cast ha)
    (fun z hz => by
      rcases Finset.mem_insert.mp hz with hzw | hzS
      · rw [hzw]
        exact hGrid w ((mem_candidates_iff _ _ _ _).mp hw).1
      · exact hGrid z (dirSetAt_subset_grid s w d hzS))
    (fun z hz => by
      rcases Finset.mem_insert.mp hz with hzw | hzS
      · rw [hzw]
        simp [detFromLine]
      · exact (mem_dirSetAt.mp hzS).2.2)
  rw [hstep, Finset.card_insert_of_notMem hwNot] at hcard
  have hcard' : ((S.card + 1 : ℕ) : ℤ) * (directionSize d : ℤ) <
      (n : ℤ) + (directionSize d : ℤ) := hcard
  have hmul : (S.card : ℤ) * (directionSize d : ℤ) < (n : ℤ) := by
    push_cast at hcard'
    linarith
  exact_mod_cast hmul

theorem dirSetAt_card_le_div {n t : ℕ} {s : State} (w d : Point)
    (hw : w ∈ candidates (sc₀ n) t s)
    (hd : Int.gcd d.1 d.2 = 1) (ha : 0 < directionSize d) :
    ((dirSetAt n t s w d).card : ℝ) ≤ (n : ℝ) / (directionSize d : ℝ) := by
  have h := dirSetAt_card_mul_directionSize_lt w d hw hd ha
  have hR : ((dirSetAt n t s w d).card : ℝ) * (directionSize d : ℝ) < (n : ℝ) := by
    exact_mod_cast h
  have haR : (0 : ℝ) < (directionSize d : ℝ) := by exact_mod_cast ha
  exact (le_div_iff₀ haR).mpr hR.le

/-! ### Direction covering at an arbitrary round -/

/-- The ordered pair set of `w` at round `(t, s)`. This is
`NibbleRound0Codegree.pairSet` at an arbitrary round. -/
noncomputable def pairSetAt (n t : ℕ) (s : State) (w : Point) : Finset (Point × Point) :=
  ((candidates (sc₀ n) t s).filter (fun z1 => w ≠ z1) ×ˢ
    (candidates (sc₀ n) t s)).filter
      (fun p => p.1 ≠ p.2 ∧ p.2 ≠ w ∧ det w p.1 p.2 = 0)

theorem mem_pairSetAt {n t : ℕ} {s : State} {w : Point} {p : Point × Point} :
    p ∈ pairSetAt n t s w ↔
      p.1 ∈ candidates (sc₀ n) t s ∧ w ≠ p.1 ∧ p.2 ∈ candidates (sc₀ n) t s ∧
        p.1 ≠ p.2 ∧ p.2 ≠ w ∧ det w p.1 p.2 = 0 := by
  simp only [pairSetAt, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- **Ordered-pair covering.** Every pair of `pairSetAt` lies in
`dirSetAt n t s w d ×ˢ dirSetAt n t s w d` for some `d ∈ shortDirections n`.
Only an upper bound is needed, so the blocks need not be proved disjoint. -/
theorem pairSetAt_subset_biUnion {n t : ℕ} {s : State} {w : Point}
    (hw : w ∈ candidates (sc₀ n) t s) :
    pairSetAt n t s w ⊆
      (shortDirections n).biUnion (fun d => dirSetAt n t s w d ×ˢ dirSetAt n t s w d) := by
  intro p hp
  obtain ⟨hp1c, hwp1, hp2c, hp12, hp2w, hdet⟩ := mem_pairSetAt.mp hp
  have hwG : inGrid n w := (RawNibbleTarget.mem_grid_iff n w).mp
    (by rw [← sc₀_grid_eq n]; exact ((mem_candidates_iff _ _ _ _).mp hw).1)
  have hp1G : inGrid n p.1 := (RawNibbleTarget.mem_grid_iff n p.1).mp
    (by rw [← sc₀_grid_eq n]; exact ((mem_candidates_iff _ _ _ _).mp hp1c).1)
  have hsizeLt : directionSize (normalizedDirection w p.1) < n :=
    directionSize_normalizedDirection_lt hwG hp1G hwp1.symm
  obtain ⟨d, hdMem, hdSize, hdDet⟩ := canonical_dir_of_pair w p.1 hwp1.symm
  have hdGcd : Int.gcd d.1 d.2 = 1 := (mem_shortDirections_iff.mp hdMem).2.1
  have hdOrient : 0 < d.1 ∨ d = (0, 1) := (mem_shortDirections_iff.mp hdMem).2.2
  have hd_n : d ∈ shortDirections n :=
    mem_shortDirections_iff.mpr ⟨hdSize.trans_le hsizeLt.le, hdGcd, hdOrient⟩
  have hd_ne : d ≠ (0, 0) := by
    intro h0
    rw [h0] at hdGcd
    simp at hdGcd
  have hp1d : detFromLine w d p.1 = 0 := hdDet
  have hp2d : detFromLine w d p.2 = 0 :=
    (det_eq_zero_iff_detFromLine_eq_zero hd_ne hwp1.symm hp1d p.2).mp hdet
  refine Finset.mem_biUnion.mpr ⟨d, hd_n, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · exact mem_dirSetAt.mpr ⟨hp1c, hwp1.symm, hp1d⟩
  · exact mem_dirSetAt.mpr ⟨hp2c, hp2w, hp2d⟩

/-! ### Per-block shell sums -/

/-- The shell sum of block cardinalities, the general-round analogue of
`NibbleRound0Codegree.shell_block_sum_le`. -/
theorem shell_block_sum_le {n t : ℕ} {s : State} {w : Point}
    (hw : w ∈ candidates (sc₀ n) t s) (a : ℕ) (ha : 0 < a) :
    (∑ d ∈ (shortDirections n).filter (fun d => directionSize d = a),
      ((dirSetAt n t s w d).card : ℝ)) ≤ 4 * (n : ℝ) := by
  have hcard : (∑ d ∈ (shortDirections n).filter (fun d => directionSize d = a),
      ((dirSetAt n t s w d).card : ℝ)) ≤
      ∑ _d ∈ (shortDirections n).filter (fun d => directionSize d = a),
        (n : ℝ) / (a : ℝ) := by
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hd_s, hd_a⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hd_gcd, _⟩ := mem_shortDirections_iff.mp hd_s
    have hd_pos : 0 < directionSize d := by omega
    have h := dirSetAt_card_le_div w d hw hd_gcd hd_pos
    rwa [hd_a] at h
  refine hcard.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hshell : ((shortDirections n).filter (fun d => directionSize d = a)).card ≤ 4 * a :=
    shortDirections_shell_card_le n a ha
  have hcast : (((shortDirections n).filter (fun d => directionSize d = a)).card : ℝ) ≤
      4 * (a : ℝ) := by exact_mod_cast hshell
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hnn : 0 ≤ (n : ℝ) / (a : ℝ) := div_nonneg (Nat.cast_nonneg n) haR.le
  calc
    (((shortDirections n).filter (fun d => directionSize d = a)).card : ℝ) *
        ((n : ℝ) / (a : ℝ))
      ≤ (4 * (a : ℝ)) * ((n : ℝ) / (a : ℝ)) := mul_le_mul_of_nonneg_right hcast hnn
    _ = 4 * (n : ℝ) := by
        field_simp [haR.ne']

/-! ### The `witnesses` bridge, rebuilt from public parts -/

/-- A candidate `w` is not in `s.raw`, so its witnesses are exactly the raw points
on the line through `w` in direction `d`. This is the public reconstruction of the
private `NibbleCertifiedG4Closure.witnesses_eq_lineSupport_raw`. -/
theorem witnesses_eq_lineVertices_raw {s : State} {grid : Finset Point}
    (hs_sub : s.raw ⊆ grid) {w z d : Point}
    (hd_ne : d ≠ (0, 0)) (hw_not : w ∉ s.raw) (hzw : z ≠ w)
    (hdet : detFromLine w d z = 0) :
    witnesses s w z = lineVertices grid w d ∩ s.raw := by
  classical
  ext y
  simp only [witnesses, lineVertices, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hyR, hyw, hydet⟩
    refine ⟨⟨hs_sub hyR, ?_⟩, hyR⟩
    exact (det_eq_zero_iff_detFromLine_eq_zero hd_ne hzw hdet y).mp hydet
  · rintro ⟨⟨_, hydet⟩, hyR⟩
    refine ⟨hyR, fun e => hw_not (e ▸ hyR), ?_⟩
    exact (det_eq_zero_iff_detFromLine_eq_zero hd_ne hzw hdet y).mpr hydet

/-- The candidate weight on one direction block is bounded by the corresponding
`hittingWeight` on the full grid line. -/
theorem block_weight_le_hittingWeight {n t : ℕ} {s : State} {w d : Point}
    (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v) :
    (∑ z ∈ (dirSetAt n t s w d).filter (fun z => (witnesses s w z).card = 1),
      1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z)) ≤
      hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d) := by
  unfold hittingWeight eligible
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro z hz
    obtain ⟨hzD, _⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzC, hzw, hzdet⟩ := mem_dirSetAt.mp hzD
    refine Finset.mem_inter.mpr ⟨hzC, Finset.mem_filter.mpr ⟨?_, hzdet⟩⟩
    exact ((mem_candidates_iff _ _ _ _).mp hzC).1
  · intro z _ _
    have h1 : (0 : ℝ) ≤ ((sc₀ n).side : ℝ) := Nat.cast_nonneg _
    have hc : 0 ≤ compensator (sc₀ n) t s z :=
      mul_nonneg (hshort z) (hlong z)
    exact div_nonneg zero_le_one (mul_nonneg h1 hc)


/-! ### Non-disjoint `biUnion` sum -/

/-- A sum over a `biUnion` is at most the iterated sum, without any disjointness
hypothesis, for a non-negative integrand. Same statement as the private helper of
`NibbleCertifiedG4Closure`. -/
theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (B : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ I.biUnion B, f x) ≤ ∑ i ∈ I, ∑ x ∈ B i, f x := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    calc
      _ ≤ (∑ x ∈ B i ∪ I.biUnion B, f x) + ∑ x ∈ B i ∩ I.biUnion B, f x :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hf x)
      _ = (∑ x ∈ B i, f x) + ∑ x ∈ I.biUnion B, f x := Finset.sum_union_inter
      _ ≤ _ := add_le_add_right ih _

/-! ### The `Comp.p1` active half -/

/-- The candidate active weight of `w`, regrouped by direction. Only an upper bound
is needed, so the direction blocks need not be disjoint. -/
theorem candidateActiveWeight_le_sum_dirSetAt {n t : ℕ} {s : State} {w : Point}
    (hw : w ∈ candidates (sc₀ n) t s)
    (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v) :
    candidateActiveWeight (sc₀ n) t s w ≤
      ∑ d ∈ shortDirections n,
        ∑ z ∈ (dirSetAt n t s w d).filter (fun z => (witnesses s w z).card = 1),
          1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z) := by
  unfold candidateActiveWeight
  let f : Point → ℝ := fun z =>
    if z ≠ w ∧ (witnesses s w z).card = 1 then
      1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z) else 0
  have hf : ∀ z, 0 ≤ f z := by
    intro z
    dsimp only [f]
    split_ifs
    · exact div_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hshort z) (hlong z)))
    · exact le_rfl
  have hLHS :
      (∑ z ∈ (candidates (sc₀ n) t s).filter (fun z => z ≠ w ∧ (witnesses s w z).card = 1),
        1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z)) =
      ∑ z ∈ candidates (sc₀ n) t s, f z := by
    rw [Finset.sum_filter]
  have hcover : ∀ z ∈ candidates (sc₀ n) t s, z ≠ w →
      ∃ d ∈ shortDirections n, z ∈ dirSetAt n t s w d := by
    intro z hz hzw
    have hwG : inGrid n w := (RawNibbleTarget.mem_grid_iff n w).mp
      (by rw [← sc₀_grid_eq n]; exact ((mem_candidates_iff _ _ _ _).mp hw).1)
    have hzG : inGrid n z := (RawNibbleTarget.mem_grid_iff n z).mp
      (by rw [← sc₀_grid_eq n]; exact ((mem_candidates_iff _ _ _ _).mp hz).1)
    have hsizeLt : directionSize (normalizedDirection w z) < n :=
      directionSize_normalizedDirection_lt hwG hzG hzw
    obtain ⟨d, hdMem, hdSize, hdDet⟩ := canonical_dir_of_pair w z hzw
    have hdGcd : Int.gcd d.1 d.2 = 1 := (mem_shortDirections_iff.mp hdMem).2.1
    have hdOrient : 0 < d.1 ∨ d = (0, 1) := (mem_shortDirections_iff.mp hdMem).2.2
    exact ⟨d, mem_shortDirections_iff.mpr ⟨hdSize.trans_le hsizeLt.le, hdGcd, hdOrient⟩,
      mem_dirSetAt.mpr ⟨hz, hzw, hdDet⟩⟩
  have hsub : (candidates (sc₀ n) t s).filter (fun z => z ≠ w) ⊆
      (shortDirections n).biUnion (fun d => dirSetAt n t s w d) := by
    intro z hz
    obtain ⟨hzC, hzw⟩ := Finset.mem_filter.mp hz
    obtain ⟨d, hd, hzD⟩ := hcover z hzC hzw
    exact Finset.mem_biUnion.mpr ⟨d, hd, hzD⟩
  have hsum_le : (∑ z ∈ candidates (sc₀ n) t s, f z) ≤
      ∑ z ∈ (shortDirections n).biUnion (fun d => dirSetAt n t s w d), f z := by
    have hsplit : (∑ z ∈ candidates (sc₀ n) t s, f z) =
        ∑ z ∈ (candidates (sc₀ n) t s).filter (fun z => z ≠ w), f z := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzw : z = w
      · subst hzw
        simp [f]
      · simp [f, hzw]
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hf z)
  refine hLHS.le.trans (hsum_le.trans ?_)
  refine (sum_biUnion_le_of_nonneg (shortDirections n) (fun d => dirSetAt n t s w d)
    f hf).trans ?_
  refine le_of_eq (Finset.sum_congr rfl fun d _ => ?_)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨_, hzw, _⟩ := mem_dirSetAt.mp hz
  by_cases hz1 : (witnesses s w z).card = 1
  · simp [f, hzw, hz1]
  · simp [f, hzw, hz1]

/-! ### Per-direction block bounds from `(G3)`, `(G3short)` and `(Dlong)` -/

/-- A direction block of the active weight is bounded by the `G3`/`G3short` affine
cap, provided the raw line through `w` is still unsaturated. -/
theorem block_weight_le_of_cap {n t : ℕ} {s : State} {w d : Point} {K F : ℝ}
    (hshort : ∀ v, 0 ≤ (sc₀ n).shortSurvival t v)
    (hlong : ∀ v, 0 ≤ s.longSurvival v)
    (hcap : hittingWeight (sc₀ n) t s (lineVertices (sc₀ n).grid w d) ≤ K + F) :
    (∑ z ∈ (dirSetAt n t s w d).filter (fun z => (witnesses s w z).card = 1),
      1 / (((sc₀ n).side : ℝ) * compensator (sc₀ n) t s z)) ≤ K + F :=
  (block_weight_le_hittingWeight hshort hlong).trans hcap

end NibbleP1DirectionSplit
