import NibbleAggregatePlanClosure
import NibbleCertifiedPlanMass
import NibbleClosuresG2Conflict
import NibbleConcreteG1G2G3G4Defs
import NibbleConcreteInstantiation
import NibbleGammaEventOne
import NibbleMedDirectionBudget
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Round-0 codegree estimate: the deterministic bound behind
`NibbleCertifiedActiveCountClosure.Round0CodegreeBound`.

At round 0 every compensator is `1`, so `candidateCodegreeWeight` of a candidate `w`
is `(1 / n²)` times the number of ordered pairs `(z₁, z₂)` of candidates with
`z₁ ≠ w`, `z₁ ≠ z₂`, `z₂ ≠ w` and `det w z₁ z₂ = 0`. That pair set is covered by the
blocks `S_d ×ˢ S_d` over the sign-unified canonical primitive directions `d` through `w`,
where `S_d` is the set of candidates on the line through `w` in direction `d`, `w`
excluded. `PrimitiveLineHitting.line_grid_card_mul_step_lt` applied to `insert w S_d`
gives `|S_d| · a < n` for `a = directionSize d`, and
`NibbleMedDirectionBudget.shortDirections_shell_card_le` bounds the number of
directions in the shell `a` by `4 a`. Summing `n² / a²` over `4 a` directions and then
over `a ∈ [1, n]` leaves `4 n² · H_n ≤ 4 n² (1 + log n)`.

This module deliberately does not import `NibbleCertifiedActiveCountClosure`, which
imports it. -/

set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

open GridLineSupports RawNibbleProcess RawNibbleLaw NibbleClockWeights NibbleDirectionSupports
open CertificateScheduleSetup NibbleConcreteInstantiation NibbleConcreteG1G2G3G4Defs
open NibbleAggregatePlanClosure NibbleCertifiedPlanMass NibbleClosuresG2Conflict
open NibbleGammaEventOne
open scoped BigOperators Classical

namespace NibbleRound0Codegree

private noncomputable abbrev sc₀ (n : ℕ) : Schedule := certifiedSchedule cutoff0 eta0 n

private theorem comp0 (n : ℕ) (v : Point) :
    compensator (sc₀ n) 0 initial v = 1 :=
  NibbleClockWeights.schedule_compensator_initial
    (NibbleCertifiedLineLoad.certifiedPlan cutoff0 eta0 n) v

private theorem side0 (n : ℕ) : (sc₀ n).side = n := rfl

/-- The round-0 ordered pair set of `w`. -/
noncomputable def pairSet (n : ℕ) (w : Point) : Finset (Point × Point) :=
  ((candidates (sc₀ n) 0 initial).filter (fun z1 => w ≠ z1) ×ˢ
    (candidates (sc₀ n) 0 initial)).filter
      (fun p => p.1 ≠ p.2 ∧ p.2 ≠ w ∧ det w p.1 p.2 = 0)

/-- Round-0 codegree weight equals `(number of ordered pairs) / n²`. -/
theorem codegreeWeight_initial_eq_pair_count (n : ℕ) (w : Point) :
    candidateCodegreeWeight (sc₀ n) 0 initial w =
      ((pairSet n w).card : ℝ) / (n : ℝ) ^ 2 := by
  unfold candidateCodegreeWeight pairSet
  simp_rw [comp0 n]
  have hside : ((sc₀ n).side : ℝ) = n := by exact_mod_cast side0 n
  simp only [mul_one]
  rw [hside]
  have hterm : (1 / (n : ℝ)) * (1 / (n : ℝ)) = 1 / (n : ℝ) ^ 2 := by ring
  have hinner :
      (∑ z1 ∈ (candidates (sc₀ n) 0 initial).filter (fun z1 => w ≠ z1),
        ∑ z2 ∈ (candidates (sc₀ n) 0 initial).filter
          (fun z2 => z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0),
          (1 / (n : ℝ)) * (1 / (n : ℝ))) =
      (∑ z1 ∈ (candidates (sc₀ n) 0 initial).filter (fun z1 => w ≠ z1),
        ∑ z2 ∈ (candidates (sc₀ n) 0 initial).filter
          (fun z2 => z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0), (1 : ℝ)) / (n : ℝ) ^ 2 := by
    calc
      _ = ∑ z1 ∈ (candidates (sc₀ n) 0 initial).filter (fun z1 => w ≠ z1),
            ∑ z2 ∈ (candidates (sc₀ n) 0 initial).filter
              (fun z2 => z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0), (1 : ℝ) / (n : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun z1 _ => ?_
        refine Finset.sum_congr rfl fun z2 _ => hterm
      _ = _ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun z1 _ => ?_
        rw [Finset.sum_div]
  rw [hinner]
  have hdouble :
      (∑ z1 ∈ (candidates (sc₀ n) 0 initial).filter (fun z1 => w ≠ z1),
        ∑ z2 ∈ (candidates (sc₀ n) 0 initial).filter
          (fun z2 => z1 ≠ z2 ∧ z2 ≠ w ∧ det w z1 z2 = 0), (1 : ℝ)) =
      ∑ p ∈ ((candidates (sc₀ n) 0 initial).filter (fun z1 => w ≠ z1) ×ˢ
        (candidates (sc₀ n) 0 initial)).filter
          (fun p => p.1 ≠ p.2 ∧ p.2 ≠ w ∧ det w p.1 p.2 = 0), (1 : ℝ) := by
    symm
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun z1 _ => ?_
    simp only [Finset.sum_filter]
  rw [hdouble, Finset.sum_const, nsmul_eq_mul, mul_one]

section DirectionCount

open PrimitiveLineDivisors PrimitiveLineHarmonic PrimitiveLineHitting GridCodegreeGrouping
open NibbleMedDirectionBudget RawNibbleTarget

/-- The `pointAt` expansion of `det` with `pointAt` in the second argument. The
negative-sign form in `GridCodegreeGrouping` puts `pointAt` in the third argument. -/
theorem det_pointAt (w d z : Point) (k : ℤ) :
    det w (pointAt w d k) z = k * detFromLine w d z := by
  unfold det detFromLine pointAt
  dsimp
  ring

/-- The candidates on the line through `w` in direction `d`, `w` excluded. -/
noncomputable def dirSet (n : ℕ) (w d : Point) : Finset Point :=
  lineSupport (candidates (sc₀ n) 0 initial) w d

theorem mem_grid_of_mem_candidates {n t : ℕ} {s : State} {v : Point}
    (hv : v ∈ candidates (sc₀ n) t s) : v ∈ RawNibbleTarget.grid n := by
  have hgr : (sc₀ n).grid = RawNibbleTarget.grid n := rfl
  exact hgr ▸ ((mem_candidates_iff _ _ _ _).mp hv).1

theorem inGrid_of_mem_candidates {n t : ℕ} {s : State} {v : Point}
    (hv : v ∈ candidates (sc₀ n) t s) : inGrid n v :=
  (RawNibbleTarget.mem_grid_iff n v).mp (mem_grid_of_mem_candidates hv)

/-- Adding `w` back to `S_d` and applying `line_grid_card_mul_step_lt` removes the
`+ 1` and leaves `|S_d| · a < n`. -/
theorem dirSet_card_mul_directionSize_lt (n : ℕ) (w d : Point)
    (hw : w ∈ candidates (sc₀ n) 0 initial)
    (hd : Int.gcd d.1 d.2 = 1) (ha : 0 < directionSize d) :
    (dirSet n w d).card * directionSize d < n := by
  let S := dirSet n w d
  have hGrid : ∀ z ∈ (sc₀ n).grid, inGrid n z := fun z hz =>
    (RawNibbleTarget.mem_grid_iff n z).mp (by
      have hgr : (sc₀ n).grid = RawNibbleTarget.grid n := rfl
      exact hgr ▸ hz)
  have hwNot : w ∉ S := by
    simp [S, dirSet, lineSupport, lineVertices]
  have hstep : step d = (directionSize d : ℤ) := by
    simp [PrimitiveLineHarmonic.step, directionSize, Nat.cast_max]
  have hcard := PrimitiveLineHitting.line_grid_card_mul_step_lt w d n (insert w S) hd
    (by rw [hstep]; exact_mod_cast ha)
    (fun z hz => by
      rcases Finset.mem_insert.mp hz with hzw | hzS
      · rw [hzw]
        exact hGrid w ((mem_candidates_iff _ _ _ _).mp hw).1
      · exact hGrid z ((mem_candidates_iff _ _ _ _).mp
          (Finset.mem_erase.mp (Finset.mem_filter.mp hzS).1).2).1)
    (fun z hz => by
      rcases Finset.mem_insert.mp hz with hzw | hzS
      · rw [hzw]
        simp [detFromLine]
      · exact (Finset.mem_filter.mp hzS).2)
  rw [hstep, Finset.card_insert_of_notMem hwNot] at hcard
  have hcard' : ((S.card + 1 : ℕ) : ℤ) * (directionSize d : ℤ) <
      (n : ℤ) + (directionSize d : ℤ) := hcard
  have hmul : (S.card : ℤ) * (directionSize d : ℤ) < (n : ℤ) := by
    push_cast at hcard'
    linarith
  exact_mod_cast hmul

theorem dirSet_card_le_div (n : ℕ) (w d : Point)
    (hw : w ∈ candidates (sc₀ n) 0 initial)
    (hd : Int.gcd d.1 d.2 = 1) (ha : 0 < directionSize d) :
    ((dirSet n w d).card : ℝ) ≤ (n : ℝ) / (directionSize d : ℝ) := by
  have h := dirSet_card_mul_directionSize_lt n w d hw hd ha
  have hR : ((dirSet n w d).card : ℝ) * (directionSize d : ℝ) < (n : ℝ) := by exact_mod_cast h
  have haR : (0 : ℝ) < (directionSize d : ℝ) := by exact_mod_cast ha
  exact (le_div_iff₀ haR).mpr hR.le

/-- The sign-unified canonical primitive direction of a pair `w ≠ z`. Same
construction as the private `canonical_dir_of_grid_pair` of
`NibbleCertifiedG4Closure`, but without the `stepSize` upper bound. -/
theorem canonical_dir_of_pair (w z : Point) (hne : z ≠ w) :
    ∃ d ∈ shortDirections (directionSize (normalizedDirection w z)),
      directionSize d = directionSize (normalizedDirection w z) ∧
        detFromLine w d z = 0 := by
  let dx : ℤ := z.1 - w.1
  let dy : ℤ := z.2 - w.2
  let g : ℕ := displacementGCD w z
  have hg : 0 < g := by
    by_cases hx : dx = 0
    · have hy : dy ≠ 0 := fun h => hne (Prod.ext (by omega) (by omega))
      exact Int.gcd_pos_of_ne_zero_right dx hy
    · exact Int.gcd_pos_of_ne_zero_left dy hx
  let d0 : Point := (dx / (g : ℤ), dy / (g : ℤ))
  have hd0_gcd : Int.gcd d0.1 d0.2 = 1 := Int.gcd_ediv_gcd_ediv_gcd hg
  have hxDvd : (g : ℤ) ∣ dx := Int.gcd_dvd_left dx dy
  have hyDvd : (g : ℤ) ∣ dy := Int.gcd_dvd_right dx dy
  have hdx_eq : dx = (g : ℤ) * d0.1 := (Int.mul_ediv_cancel' hxDvd).symm
  have hdy_eq : dy = (g : ℤ) * d0.2 := (Int.mul_ediv_cancel' hyDvd).symm
  have hd0_ne : d0 ≠ (0, 0) := by
    intro h0
    rw [h0] at hd0_gcd
    norm_num at hd0_gcd
  let d : Point :=
    if 0 < d0.1 then d0 else if d0.1 < 0 then (-d0.1, -d0.2)
    else if 0 < d0.2 then (0, 1) else (0, 1)
  have hd0_zero : d0.1 = 0 → d0.2 = 1 ∨ d0.2 = -1 := by
    intro h1
    rw [h1, Int.gcd_zero_left] at hd0_gcd
    omega
  have hd_eq_or_neg : d = d0 ∨ d = (-d0.1, -d0.2) := by
    unfold d
    split_ifs with h1 h2 h3
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have h10 : d0.1 = 0 := by omega
      rcases hd0_zero h10 with h21 | h21
      · exact Or.inl (Prod.ext h10.symm h21.symm)
      · exfalso; omega
    · have h10 : d0.1 = 0 := by omega
      rcases hd0_zero h10 with h21 | h21
      · exfalso; omega
      · exact Or.inr (Prod.ext (by omega) (by omega))
  have hd_orient : 0 < d.1 ∨ d = (0, 1) := by
    unfold d
    split_ifs with h1 h2
    · exact Or.inl h1
    · exact Or.inl (by omega)
    · exact Or.inr rfl
    · exact Or.inr rfl
  have hd_gcd : Int.gcd d.1 d.2 = 1 := by
    rcases hd_eq_or_neg with heq | hneg
    · rw [heq]
      exact hd0_gcd
    · rw [hneg]
      simpa [Int.gcd] using hd0_gcd
  have hd_size : directionSize d = directionSize d0 := by
    rcases hd_eq_or_neg with heq | hneg
    · rw [heq]
    · rw [hneg]
      simp [directionSize]
  have hd_det : detFromLine w d z = 0 := by
    have h0 : detFromLine w d0 z = 0 := by
      unfold detFromLine
      change d0.1 * dy - d0.2 * dx = 0
      rw [hdx_eq, hdy_eq]
      ring
    rcases hd_eq_or_neg with heq | hneg
    · rw [heq]
      exact h0
    · rw [hneg]
      unfold detFromLine at h0 ⊢
      dsimp only
      linarith
  have hnd : normalizedDirection w z = d0 := rfl
  refine ⟨d, ?_, ?_, hd_det⟩
  · rw [hnd]
    exact mem_shortDirections_iff.mpr ⟨hd_size.le, hd_gcd, hd_orient⟩
  · rw [hnd]
    exact hd_size

/-- Given `detFromLine base d z = 0`, `det base z y = 0` is equivalent to
`detFromLine base d y = 0`. Standalone form of the `heq` step inside
`NibbleCertifiedG4Closure.witnesses_eq_lineSupport_raw`. -/
theorem det_eq_zero_iff_detFromLine_eq_zero {base d z : Point}
    (hd_ne : d ≠ (0, 0)) (hz_ne : z ≠ base) (hdet : detFromLine base d z = 0)
    (y : Point) : det base z y = 0 ↔ detFromLine base d y = 0 := by
  have h1 : d.1 * (z.2 - base.2) - d.2 * (z.1 - base.1) = 0 := hdet
  have hdx : (z.1 - base.1) * detFromLine base d y = d.1 * det base z y := by
    unfold det detFromLine
    linear_combination (y.1 - base.1) * h1
  have hdy : (z.2 - base.2) * detFromLine base d y = d.2 * det base z y := by
    unfold det detFromLine
    linear_combination (y.2 - base.2) * h1
  have hd_nz : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hd_ne (Prod.ext h.1 h.2)
  have hz_nz : z.1 - base.1 ≠ 0 ∨ z.2 - base.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hz_ne (Prod.ext (by omega) (by omega))
  constructor
  · intro hy
    rw [hy, mul_zero] at hdx hdy
    rcases hz_nz with hzx | hzy
    · exact (mul_eq_zero.mp hdx).resolve_left hzx
    · exact (mul_eq_zero.mp hdy).resolve_left hzy
  · intro hy
    rw [hy, mul_zero] at hdx hdy
    rcases hd_nz with hdx0 | hdy0
    · exact (mul_eq_zero.mp hdx.symm).resolve_left hdx0
    · exact (mul_eq_zero.mp hdy.symm).resolve_left hdy0

/-- A normalized direction between two grid points has size strictly below `n`. -/
theorem directionSize_normalizedDirection_lt {n : ℕ} {w z1 : Point}
    (hw : inGrid n w) (hz1 : inGrid n z1) (hne : z1 ≠ w) :
    directionSize (normalizedDirection w z1) < n := by
  let d := normalizedDirection w z1
  let g := displacementGCD w z1
  obtain ⟨_, _, hPoint, _⟩ := normalized_direction_data hne.symm
  change pointAt w d (g : ℤ) = z1 at hPoint
  have hg : 0 < g := by
    by_cases hx : z1.1 - w.1 = 0
    · have hy : z1.2 - w.2 ≠ 0 := by
        intro h
        exact hne (Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp h))
      exact Int.gcd_pos_of_ne_zero_right _ hy
    · exact Int.gcd_pos_of_ne_zero_left _ hx
  have hxEq : z1.1 - w.1 = (g : ℤ) * d.1 := by
    have := congrArg Prod.fst hPoint
    change w.1 + (g : ℤ) * d.1 = z1.1 at this
    linarith
  have hyEq : z1.2 - w.2 = (g : ℤ) * d.2 := by
    have := congrArg Prod.snd hPoint
    change w.2 + (g : ℤ) * d.2 = z1.2 at this
    linarith
  have hg1 : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg
  have hdist := grid_distance_lt hw hz1
  have hxAbs : |d.1| ≤ distance w z1 := by
    have hAbs : (g : ℤ) * |d.1| = |z1.1 - w.1| := by
      rw [hxEq, abs_mul, abs_of_nonneg (by exact_mod_cast hg.le : (0 : ℤ) ≤ (g : ℤ))]
    have hle : |d.1| ≤ (g : ℤ) * |d.1| := by
      have := mul_le_mul_of_nonneg_right hg1 (abs_nonneg d.1)
      linarith
    calc
      |d.1| ≤ (g : ℤ) * |d.1| := hle
      _ = |z1.1 - w.1| := hAbs
      _ ≤ distance w z1 := le_max_left _ _
  have hyAbs : |d.2| ≤ distance w z1 := by
    have hAbs : (g : ℤ) * |d.2| = |z1.2 - w.2| := by
      rw [hyEq, abs_mul, abs_of_nonneg (by exact_mod_cast hg.le : (0 : ℤ) ≤ (g : ℤ))]
    have hle : |d.2| ≤ (g : ℤ) * |d.2| := by
      have := mul_le_mul_of_nonneg_right hg1 (abs_nonneg d.2)
      linarith
    calc
      |d.2| ≤ (g : ℤ) * |d.2| := hle
      _ = |z1.2 - w.2| := hAbs
      _ ≤ distance w z1 := le_max_right _ _
  have hxlt : d.1.natAbs < n := by
    have h : |d.1| < (n : ℤ) := hxAbs.trans_lt hdist
    have h1 : ((d.1.natAbs : ℕ) : ℤ) < (n : ℤ) := by
      rw [Int.natCast_natAbs]
      exact h
    exact_mod_cast h1
  have hylt : d.2.natAbs < n := by
    have h : |d.2| < (n : ℤ) := hyAbs.trans_lt hdist
    have h1 : ((d.2.natAbs : ℕ) : ℤ) < (n : ℤ) := by
      rw [Int.natCast_natAbs]
      exact h
    exact_mod_cast h1
  unfold directionSize
  exact max_lt hxlt hylt

/-- **Ordered-pair covering.** Every pair of `pairSet` lies in some
`dirSet n w d ×ˢ dirSet n w d` with `d ∈ shortDirections n`. Only an upper bound is
needed, so the blocks need not be proved disjoint. -/
theorem pairSet_subset_biUnion (n : ℕ) (w : Point)
    (hw : w ∈ candidates (sc₀ n) 0 initial) :
    pairSet n w ⊆
      (shortDirections n).biUnion (fun d => dirSet n w d ×ˢ dirSet n w d) := by
  intro p hp
  obtain ⟨hpProd, hpDet⟩ := Finset.mem_filter.mp hp
  obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hpProd
  obtain ⟨hz1In, hwz1⟩ := Finset.mem_filter.mp hz1
  obtain ⟨_, hz2ne, hdet⟩ := hpDet
  have hz2In : p.2 ∈ candidates (sc₀ n) 0 initial := hz2
  obtain ⟨d, hdMem, hdSize, hdOn⟩ := canonical_dir_of_pair w p.1 hwz1.symm
  have hsizeLt : directionSize (normalizedDirection w p.1) < n :=
    directionSize_normalizedDirection_lt (inGrid_of_mem_candidates hw)
      (inGrid_of_mem_candidates hz1In) hwz1.symm
  have hdMemN : d ∈ shortDirections n :=
    mem_shortDirections_iff.mpr
      ⟨hdSize.trans_le hsizeLt.le, (mem_shortDirections_iff.mp hdMem).2.1,
        (mem_shortDirections_iff.mp hdMem).2.2⟩
  have hd_ne : d ≠ (0, 0) := by
    intro h0
    have hg1 : Int.gcd d.1 d.2 = 1 := (mem_shortDirections_iff.mp hdMem).2.1
    rw [h0] at hg1
    norm_num at hg1
  have hd2 : detFromLine w d p.2 = 0 :=
    (det_eq_zero_iff_detFromLine_eq_zero hd_ne hwz1.symm hdOn p.2).mp hdet
  refine Finset.mem_biUnion.mpr ⟨d, hdMemN, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · simp only [dirSet, lineSupport, lineVertices, Finset.mem_filter, Finset.mem_erase]
    exact ⟨⟨hwz1.symm, hz1In⟩, hdOn⟩
  · simp only [dirSet, lineSupport, lineVertices, Finset.mem_filter, Finset.mem_erase]
    exact ⟨⟨hz2ne, hz2In⟩, hd2⟩

/-- One block has size at most `n² / a²`. -/
theorem block_card_le (n : ℕ) (w d : Point) (hw : w ∈ candidates (sc₀ n) 0 initial)
    (hd : Int.gcd d.1 d.2 = 1) (ha : 0 < directionSize d) :
    (((dirSet n w d ×ˢ dirSet n w d).card : ℝ)) ≤
      (n : ℝ) ^ 2 / (directionSize d : ℝ) ^ 2 := by
  have h1 := dirSet_card_le_div n w d hw hd ha
  rw [Finset.card_product, Nat.cast_mul]
  have hsq : ((dirSet n w d).card : ℝ) ^ 2 ≤
      ((n : ℝ) / (directionSize d : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  calc
    ((dirSet n w d).card : ℝ) * ((dirSet n w d).card : ℝ)
      = ((dirSet n w d).card : ℝ) ^ 2 := (sq _).symm
    _ ≤ ((n : ℝ) / (directionSize d : ℝ)) ^ 2 := hsq
    _ = (n : ℝ) ^ 2 / (directionSize d : ℝ) ^ 2 := by ring

/-- The blocks in one direction shell sum to at most `4 n² / a`. -/
theorem shell_block_sum_le (n a : ℕ) (w : Point)
    (hw : w ∈ candidates (sc₀ n) 0 initial) (ha : 0 < a) :
    (∑ d ∈ (shortDirections n).filter (fun d => directionSize d = a),
      ((dirSet n w d ×ˢ dirSet n w d).card : ℝ)) ≤ 4 * (n : ℝ) ^ 2 / (a : ℝ) := by
  let D := (shortDirections n).filter (fun d => directionSize d = a)
  have hterm : ∀ d ∈ D, ((dirSet n w d ×ˢ dirSet n w d).card : ℝ) ≤
      (n : ℝ) ^ 2 / (a : ℝ) ^ 2 := by
    intro d hd
    obtain ⟨hdS, hda⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hprim, _⟩ := mem_shortDirections_iff.mp hdS
    have h := block_card_le n w d hw hprim (by omega)
    rwa [hda] at h
  have hcard : (D.card : ℝ) ≤ 4 * (a : ℝ) := by
    exact_mod_cast (shortDirections_shell_card_le n a ha)
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 / (a : ℝ) ^ 2 := by positivity
  calc
    (∑ d ∈ D, ((dirSet n w d ×ˢ dirSet n w d).card : ℝ))
      ≤ ∑ _d ∈ D, (n : ℝ) ^ 2 / (a : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (D.card : ℝ) * ((n : ℝ) ^ 2 / (a : ℝ) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (a : ℝ)) * ((n : ℝ) ^ 2 / (a : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hcard hnn
    _ = 4 * (n : ℝ) ^ 2 / (a : ℝ) := by
      have haR : (0 : ℝ) < a := by exact_mod_cast ha
      field_simp

/-- **Round-0 ordered-pair bound.** `pairSet.card ≤ 4 n² (1 + log n)`. -/
theorem pairSet_card_le (n : ℕ) (w : Point)
    (hw : w ∈ candidates (sc₀ n) 0 initial) :
    ((pairSet n w).card : ℝ) ≤ 4 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := by
  have hcover := pairSet_subset_biUnion n w hw
  have h1 : (pairSet n w).card ≤
      ((shortDirections n).biUnion (fun d => dirSet n w d ×ˢ dirSet n w d)).card :=
    Finset.card_le_card hcover
  have h2 : ((shortDirections n).biUnion
      (fun d => dirSet n w d ×ˢ dirSet n w d)).card ≤
      ∑ d ∈ shortDirections n, (dirSet n w d ×ˢ dirSet n w d).card :=
    Finset.card_biUnion_le
  have h3 : ((pairSet n w).card : ℝ) ≤
      ∑ d ∈ shortDirections n, ((dirSet n w d ×ˢ dirSet n w d).card : ℝ) := by
    exact_mod_cast h1.trans h2
  let sizeOf : Point → ℕ := directionSize
  have hMaps : ∀ d ∈ shortDirections n, sizeOf d ∈ Finset.Icc 1 n := by
    intro d hd
    obtain ⟨hsize, hprim, _⟩ := mem_shortDirections_iff.mp hd
    refine Finset.mem_Icc.mpr ⟨?_, hsize⟩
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
    exact hpos
  rw [← Finset.sum_fiberwise_of_maps_to hMaps
    (fun d => ((dirSet n w d ×ˢ dirSet n w d).card : ℝ))] at h3
  have hshell : ∀ a ∈ Finset.Icc 1 n,
      (∑ d ∈ (shortDirections n).filter (fun d => sizeOf d = a),
        ((dirSet n w d ×ˢ dirSet n w d).card : ℝ)) ≤ 4 * (n : ℝ) ^ 2 / (a : ℝ) := by
    intro a ha
    have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
    exact shell_block_sum_le n a w hw ha0
  have hsum : (∑ a ∈ Finset.Icc 1 n, 4 * (n : ℝ) ^ 2 / (a : ℝ)) =
      4 * (n : ℝ) ^ 2 * ∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hIcc : ∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ)) = (harmonic n : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_Icc] at ha
      rw [Finset.mem_range]
      omega
    · intro a₁ ha₁ a₂ ha₂ h
      rw [Finset.mem_Icc] at ha₁ ha₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a ha
      rw [Finset.mem_Icc] at ha
      have hsub : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel ha.1)
      simp [hsub]
  have hharm : (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n
  calc
    ((pairSet n w).card : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 n, ∑ d ∈ (shortDirections n).filter (fun d => sizeOf d = a),
          ((dirSet n w d ×ˢ dirSet n w d).card : ℝ) := h3
    _ ≤ ∑ a ∈ Finset.Icc 1 n, 4 * (n : ℝ) ^ 2 / (a : ℝ) := Finset.sum_le_sum hshell
    _ = 4 * (n : ℝ) ^ 2 * ∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ)) := hsum
    _ = 4 * (n : ℝ) ^ 2 * (harmonic n : ℝ) := by rw [hIcc]
    _ ≤ 4 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := by
      have hnn : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left hharm hnn

/-- **The round-0 codegree bound.** For every `n ≥ 1` and every round-0 candidate `w`,
`candidateCodegreeWeight (sc₀ n) 0 initial w ≤ 4 · (1 + log n)`. -/
theorem codegreeWeight_initial_le (n : ℕ) (hn : 1 ≤ n) (w : Point)
    (hw : w ∈ candidates (sc₀ n) 0 initial) :
    candidateCodegreeWeight (sc₀ n) 0 initial w ≤ 4 * (1 + Real.log (n : ℝ)) := by
  rw [codegreeWeight_initial_eq_pair_count n w]
  have h := pairSet_card_le n w hw
  have hnR : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hnR]
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hEq : 4 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) =
      4 * (1 + Real.log (n : ℝ)) * (n : ℝ) ^ 2 := by ring
  linarith [h, hEq]

end DirectionCount

end NibbleRound0Codegree
